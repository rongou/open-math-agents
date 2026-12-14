import OMAStatements.S_mo_499930

namespace OMA.P_mo_499930

open MeasureTheory Filter Topology Set Metric
open scoped MeasureTheory NNReal ENNReal Classical Convolution
open OMA.S_mo_499930

/-! ### Section 0: Coordinate splitting and chart geometry -/

/-- Continuous linear projection onto the first `d` coordinates. -/
noncomputable def projBaseCLM (d : ℕ) : Rn (d + 1) →L[ℝ] Rn d :=
  LinearMap.toContinuousLinearMap
    { toFun := projBase d
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }

/-- Continuous linear projection onto the last coordinate. -/
noncomputable def projLastCLM (d : ℕ) : Rn (d + 1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := projLast d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Continuous linear map assembling `(x, t) ∈ ℝ^d × ℝ` into `ℝ^{d+1}`. -/
noncomputable def mkPointCLM (d : ℕ) : Rn d × ℝ →L[ℝ] Rn (d + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => mkPoint d p.1 p.2
      map_add' := fun p q => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [mkPoint]
        · simp [mkPoint]
      map_smul' := fun c p => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [mkPoint]
        · simp [mkPoint] }

/-- The vertical unit vector `(0, 1) ∈ ℝ^{d+1}`. -/
def eLast (d : ℕ) : Rn (d + 1) := mkPoint d 0 1

@[simp]
lemma projBase_mkPoint (d : ℕ) (x : Rn d) (t : ℝ) : projBase d (mkPoint d x t) = x := by
  ext i
  simp [projBase, mkPoint]

@[simp]
lemma projLast_mkPoint (d : ℕ) (x : Rn d) (t : ℝ) : projLast d (mkPoint d x t) = t := by
  simp [projLast, mkPoint]

@[simp]
lemma mkPoint_projBase_projLast (d : ℕ) (y : Rn (d + 1)) :
    mkPoint d (projBase d y) (projLast d y) = y := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [mkPoint, projLast]
  · simp [mkPoint, projBase]

lemma projBase_add (d : ℕ) (x y : Rn (d + 1)) :
    projBase d (x + y) = projBase d x + projBase d y := (projBaseCLM d).map_add x y

lemma projBase_sub (d : ℕ) (x y : Rn (d + 1)) :
    projBase d (x - y) = projBase d x - projBase d y := (projBaseCLM d).map_sub x y

lemma projBase_smul (d : ℕ) (c : ℝ) (x : Rn (d + 1)) :
    projBase d (c • x) = c • projBase d x := (projBaseCLM d).map_smul c x

lemma projBase_zero (d : ℕ) : projBase d 0 = 0 := (projBaseCLM d).map_zero

lemma projLast_add (d : ℕ) (x y : Rn (d + 1)) :
    projLast d (x + y) = projLast d x + projLast d y := (projLastCLM d).map_add x y

lemma projLast_sub (d : ℕ) (x y : Rn (d + 1)) :
    projLast d (x - y) = projLast d x - projLast d y := (projLastCLM d).map_sub x y

lemma projLast_smul (d : ℕ) (c : ℝ) (x : Rn (d + 1)) :
    projLast d (c • x) = c * projLast d x := (projLastCLM d).map_smul c x

lemma projLast_zero (d : ℕ) : projLast d 0 = 0 := (projLastCLM d).map_zero

lemma mkPoint_add (d : ℕ) (x₁ x₂ : Rn d) (t₁ t₂ : ℝ) :
    mkPoint d (x₁ + x₂) (t₁ + t₂) = mkPoint d x₁ t₁ + mkPoint d x₂ t₂ :=
  (mkPointCLM d).map_add (x₁, t₁) (x₂, t₂)

lemma mkPoint_sub (d : ℕ) (x₁ x₂ : Rn d) (t₁ t₂ : ℝ) :
    mkPoint d (x₁ - x₂) (t₁ - t₂) = mkPoint d x₁ t₁ - mkPoint d x₂ t₂ :=
  (mkPointCLM d).map_sub (x₁, t₁) (x₂, t₂)

lemma mkPoint_smul (d : ℕ) (c : ℝ) (x : Rn d) (t : ℝ) :
    mkPoint d (c • x) (c * t) = c • mkPoint d x t :=
  (mkPointCLM d).map_smul c (x, t)

lemma mkPoint_zero (d : ℕ) : mkPoint d 0 0 = 0 :=
  (mkPointCLM d).map_zero

lemma norm_sq_eq_projBase_add_projLast (d : ℕ) (y : Rn (d + 1)) :
    ‖y‖ ^ 2 = ‖projBase d y‖ ^ 2 + (projLast d y) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [projBase, projLast]

lemma norm_mkPoint_sq (d : ℕ) (x : Rn d) (t : ℝ) :
    ‖mkPoint d x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [norm_sq_eq_projBase_add_projLast, projBase_mkPoint, projLast_mkPoint]

lemma norm_mkPoint (d : ℕ) (x : Rn d) (t : ℝ) :
    ‖mkPoint d x t‖ = Real.sqrt (‖x‖ ^ 2 + t ^ 2) := by
  rw [← norm_mkPoint_sq, Real.sqrt_sq (norm_nonneg _)]

lemma norm_projBase_le (d : ℕ) (y : Rn (d + 1)) : ‖projBase d y‖ ≤ ‖y‖ := by
  have h : ‖projBase d y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [norm_sq_eq_projBase_add_projLast]
    linarith [sq_nonneg (projLast d y)]
  nlinarith [norm_nonneg (projBase d y), norm_nonneg y]

lemma abs_projLast_le (d : ℕ) (y : Rn (d + 1)) : |projLast d y| ≤ ‖y‖ := by
  have h : |projLast d y| ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [sq_abs, norm_sq_eq_projBase_add_projLast]
    linarith [sq_nonneg ‖projBase d y‖]
  nlinarith [abs_nonneg (projLast d y), norm_nonneg y]

lemma norm_eLast (d : ℕ) : ‖eLast d‖ = 1 := by
  simp [eLast, norm_mkPoint]

lemma inner_mkPoint (d : ℕ) (x₁ x₂ : Rn d) (t₁ t₂ : ℝ) :
    inner ℝ (mkPoint d x₁ t₁) (mkPoint d x₂ t₂) = inner ℝ x₁ x₂ + t₁ * t₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_castSucc]
  simp [mkPoint, mul_comm]

lemma continuous_projBase (d : ℕ) : Continuous (projBase d) := (projBaseCLM d).continuous
lemma continuous_projLast (d : ℕ) : Continuous (projLast d) := (projLastCLM d).continuous
lemma continuous_mkPoint (d : ℕ) : Continuous (fun p : Rn d × ℝ => mkPoint d p.1 p.2) :=
  (mkPointCLM d).continuous

/-- Measure-preserving equivalence `Rn (d + 1) ≃ᵐ Rn d × ℝ` via `(projBase, projLast)`. -/
noncomputable def splitMeasurableEquiv (d : ℕ) : Rn (d + 1) ≃ᵐ Rn d × ℝ where
  toFun y := (projBase d y, projLast d y)
  invFun p := mkPoint d p.1 p.2
  left_inv y := mkPoint_projBase_projLast d y
  right_inv p := by ext <;> simp
  measurable_toFun := ((continuous_projBase d).prodMk (continuous_projLast d)).measurable
  measurable_invFun := (continuous_mkPoint d).measurable

lemma volume_preserving_splitMeasurableEquiv (d : ℕ) :
    MeasurePreserving (splitMeasurableEquiv d) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d))
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have h3 : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := Fin d → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have h4 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have h5 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).prodCongr (MeasurableEquiv.refl ℝ))
      (volume.prod volume) (volume.prod volume) :=
    h4.prod (MeasurePreserving.id volume)
  have hcomp := h5.comp (h3.comp (h2.comp h1))
  convert hcomp using 1
  ext y i
  · simp [splitMeasurableEquiv, projBase, MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm,
      Fin.init]
  · simp [splitMeasurableEquiv, projLast, MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm]

lemma isOpen_coordCylinder_set {d : ℕ} (Z : CoordCylinder d) : IsOpen Z.set := by
  have h1 : IsOpen {y : Rn (d + 1) | ‖projBase d (Z.A y)‖ < Z.r} :=
    isOpen_lt ((continuous_projBase d).comp Z.A.continuous).norm continuous_const
  have h2 : IsOpen {y : Rn (d + 1) | |projLast d (Z.A y)| < Z.h} :=
    isOpen_lt ((continuous_projLast d).comp Z.A.continuous).abs continuous_const
  exact h1.inter h2

lemma mem_coordCylinder_iff {d : ℕ} (Z : CoordCylinder d) (y : Rn (d + 1)) :
    y ∈ Z.set ↔ projBase d (Z.A y) ∈ Metric.ball 0 Z.r ∧ |projLast d (Z.A y)| < Z.h := by
  simp [CoordCylinder.set, Metric.mem_ball, dist_zero_right]

lemma mem_coordCylinder_mkPoint {d : ℕ} (Z : CoordCylinder d) (x : Rn d) (t : ℝ) :
    Z.A.symm (mkPoint d x t) ∈ Z.set ↔ x ∈ Metric.ball 0 Z.r ∧ |t| < Z.h := by
  simp [CoordCylinder.set, Metric.mem_ball, dist_zero_right]

lemma chart_mem_closure_iff {d : ℕ} {D : Set (Rn (d + 1))} {Z : CoordCylinder d}
    {φ : Rn d → ℝ} (hD : IsOpen D) (hchart : IsLipschitzChart D Z φ)
    {y : Rn (d + 1)} (hy : y ∈ Z.set) :
    y ∈ closure D ↔ φ (projBase d (Z.A y)) ≤ projLast d (Z.A y) := by
  rcases hchart with ⟨⟨L, hLip⟩, hφh, hmem⟩
  have hcont : ContinuousOn φ (Metric.ball 0 Z.r) := hLip.continuousOn
  constructor
  · intro hycl
    by_contra hlt
    push Not at hlt
    set U : Set (Rn (d + 1)) := {z ∈ Z.set | projLast d (Z.A z) < φ (projBase d (Z.A z))}
    have hUopen : IsOpen U := by
      have hopenZ := isOpen_coordCylinder_set Z
      have hcont_lhs : ContinuousOn (fun z => projLast d (Z.A z)) Z.set :=
        ((continuous_projLast d).comp Z.A.continuous).continuousOn
      have hcont_rhs : ContinuousOn (fun z => φ (projBase d (Z.A z))) Z.set :=
        hcont.comp ((continuous_projBase d).comp Z.A.continuous).continuousOn (fun z hz => by
          simpa [Metric.mem_ball, dist_zero_right] using hz.1)
      have hsub : IsOpen {z : Z.set | projLast d (Z.A z.1) < φ (projBase d (Z.A z.1))} :=
        isOpen_lt (hcont_lhs.comp_continuous continuous_subtype_val (fun z => z.2))
          (hcont_rhs.comp_continuous continuous_subtype_val (fun z => z.2))
      have heq : U = Subtype.val '' {z : Z.set | projLast d (Z.A z.1) < φ (projBase d (Z.A z.1))} := by
        ext z; simp [U, and_comm]
      rw [heq]
      exact hopenZ.isOpenMap_subtype_val _ hsub
    have hyU : y ∈ U := ⟨hy, hlt⟩
    obtain ⟨z, hzU, hzD⟩ := mem_closure_iff.mp hycl U hUopen hyU
    have h1 := (hmem z hzU.1).mp hzD
    linarith [hzU.2]
  · intro hle
    rw [Metric.mem_closure_iff]
    intro ε hε
    set x := projBase d (Z.A y)
    set t := projLast d (Z.A y)
    set δ := min (ε / 2) ((Z.h - t) / 2)
    have hδ : 0 < δ := by
      have ht : t < Z.h := (abs_lt.mp hy.2).2
      exact lt_min (by linarith) (by linarith)
    set z := Z.A.symm (mkPoint d x (t + δ))
    refine ⟨z, ?_, ?_⟩
    · have hzZ : z ∈ Z.set := by
        rw [mem_coordCylinder_mkPoint]
        refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using hy.1, ?_⟩
        rw [abs_lt]
        have ht1 : -Z.h < t := (abs_lt.mp hy.2).1
        have ht2 : t < Z.h := (abs_lt.mp hy.2).2
        have hδ2 : δ ≤ (Z.h - t) / 2 := min_le_right _ _
        constructor <;> linarith
      rw [hmem z hzZ]
      simp only [z, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint, projLast_mkPoint]
      linarith
    · rw [← Z.A.dist_map, AffineIsometryEquiv.apply_symm_apply]
      have hAy : Z.A y = mkPoint d x t := (mkPoint_projBase_projLast d (Z.A y)).symm
      rw [hAy, dist_eq_norm, ← mkPoint_sub, sub_self, show t - (t + δ) = -δ by ring, norm_mkPoint]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        even_two, Even.neg_pow, Real.sqrt_sq hδ.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

lemma chart_mem_frontier_iff {d : ℕ} {D : Set (Rn (d + 1))} {Z : CoordCylinder d}
    {φ : Rn d → ℝ} (hD : IsOpen D) (hchart : IsLipschitzChart D Z φ)
    {y : Rn (d + 1)} (hy : y ∈ Z.set) :
    y ∈ frontier D ↔ φ (projBase d (Z.A y)) = projLast d (Z.A y) := by
  rw [frontier, hD.interior_eq, Set.mem_sdiff, chart_mem_closure_iff hD hchart hy, hchart.2.2 y hy]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨h.le, by linarith⟩

/-- Recenter a coordinate cylinder so that `p` maps to `0`, and shrink `r, h` so that
`|φ' x| < h' / 4` on `B(0, r')` and `Zstar` has radius `r' / 2` and height `h' / 2`. -/
lemma exists_centered_shrunk_chart {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    {p : Rn (d + 1)} (hp : p ∈ frontier D) {Z : CoordCylinder d} {φ : Rn d → ℝ}
    (hpZ : p ∈ Z.set) (hchart : IsLipschitzChart D Z φ) :
    ∃ (Z' Zstar : CoordCylinder d) (φ' : Rn d → ℝ) (L : ℝ≥0),
      Z'.A p = 0 ∧
      Zstar.A = Z'.A ∧
      Zstar.r = Z'.r / 2 ∧
      Zstar.h = Z'.h / 2 ∧
      LipschitzOnWith L φ' (Metric.ball 0 Z'.r) ∧
      (∀ x ∈ Metric.ball 0 Z'.r, |φ' x| < Z'.h / 4) ∧
      IsLipschitzChart D Z' φ' ∧
      φ' 0 = 0 := by
  rcases hchart with ⟨⟨L, hLip⟩, hφh, hmem⟩
  set x₀ := projBase d (Z.A p)
  set t₀ := projLast d (Z.A p)
  have hφ0 : φ x₀ = t₀ := (chart_mem_frontier_iff hD ⟨⟨L, hLip⟩, hφh, hmem⟩ hpZ).mp hp
  have hx₀ : ‖x₀‖ < Z.r := hpZ.1
  have ht₀ : |t₀| < Z.h := hpZ.2
  set h' : ℝ := Z.h - |t₀|
  have hh' : 0 < h' := sub_pos.mpr ht₀
  set r₁ : ℝ := Z.r - ‖x₀‖
  have hr₁ : 0 < r₁ := sub_pos.mpr hx₀
  set r' : ℝ := min r₁ (h' / (4 * ((L : ℝ) + 1)))
  have hr' : 0 < r' := lt_min hr₁ (by positivity)
  set A' : Rn (d + 1) ≃ᵃⁱ[ℝ] Rn (d + 1) := Z.A.trans (AffineIsometryEquiv.vaddConst ℝ (-Z.A p))
  set Z' : CoordCylinder d := ⟨A', r', hr', h', hh'⟩
  set Zstar : CoordCylinder d := ⟨A', r' / 2, by positivity, h' / 2, by positivity⟩
  set φ' : Rn d → ℝ := fun x => φ (x + x₀) - t₀
  have hA'apply : ∀ y, A' y = Z.A y - Z.A p := fun y => by
    simp only [A', AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, sub_eq_add_neg]
  have hA'p : A' p = 0 := by simp [hA'apply]
  have hbase_sub : ∀ x ∈ Metric.ball (0 : Rn d) r', x + x₀ ∈ Metric.ball (0 : Rn d) Z.r := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    calc ‖x + x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_add_le x x₀
      _ < r' + ‖x₀‖ := by linarith
      _ ≤ r₁ + ‖x₀‖ := by linarith [min_le_left r₁ (h' / (4 * ((L : ℝ) + 1)))]
      _ = Z.r := sub_add_cancel _ _
  have hLip' : LipschitzOnWith L φ' (Metric.ball 0 r') := by
    intro x hx y hy
    have h := hLip (hbase_sub x hx) (hbase_sub y hy)
    simpa [φ', edist_eq_enorm_sub, add_sub_add_right_eq_sub] using h
  have hφ'0 : φ' 0 = 0 := by simp [φ', hφ0]
  have hφ'bound : ∀ x ∈ Metric.ball (0 : Rn d) r', |φ' x| < h' / 4 := by
    intro x hx
    have hdist : dist (φ' x) (φ' 0) ≤ L * dist x 0 :=
      hLip'.dist_le_mul x hx 0 (Metric.mem_ball_self hr')
    rw [hφ'0, Real.dist_eq, sub_zero, dist_zero_right] at hdist
    have hxlt : ‖x‖ < h' / (4 * ((L : ℝ) + 1)) := by
      have hx' : ‖x‖ < r' := by simpa [Metric.mem_ball, dist_zero_right] using hx
      exact lt_of_lt_of_le hx' (min_le_right _ _)
    have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    calc |φ' x| ≤ (L : ℝ) * ‖x‖ := hdist
      _ ≤ ((L : ℝ) + 1) * ‖x‖ := by nlinarith [norm_nonneg x]
      _ < ((L : ℝ) + 1) * (h' / (4 * ((L : ℝ) + 1))) := mul_lt_mul_of_pos_left hxlt hLpos
      _ = h' / 4 := by field_simp
  have hZ'sub : Z'.set ⊆ Z.set := by
    intro y hy
    rw [mem_coordCylinder_iff] at hy ⊢
    refine ⟨?_, ?_⟩
    · have hpx : projBase d (Z.A y) = projBase d (A' y) + x₀ := by
        rw [hA'apply, projBase_sub, sub_add_cancel]
      rw [hpx]
      exact hbase_sub _ hy.1
    · have hpt : projLast d (Z.A y) = projLast d (A' y) + t₀ := by
        rw [hA'apply, projLast_sub, sub_add_cancel]
      rw [hpt]
      calc |projLast d (A' y) + t₀| ≤ |projLast d (A' y)| + |t₀| := abs_add_le _ _
        _ < h' + |t₀| := by linarith [hy.2]
        _ = Z.h := sub_add_cancel _ _
  refine ⟨Z', Zstar, φ', L, hA'p, rfl, rfl, rfl, hLip', hφ'bound, ?_, hφ'0⟩
  refine ⟨⟨L, hLip'⟩, fun x hx => lt_trans (hφ'bound x hx) (by linarith), fun y hy => ?_⟩
  rw [hmem y (hZ'sub hy)]
  have hpx : projBase d (A' y) + x₀ = projBase d (Z.A y) := by
    rw [hA'apply, projBase_sub, sub_add_cancel]
  have hpt : projLast d (A' y) = projLast d (Z.A y) - t₀ := by
    rw [hA'apply, projLast_sub]
  dsimp only [φ', Z']
  rw [hpx, hpt]
  constructor <;> intro h <;> linarith

/-! ### Section 1: Smooth cutoff, finite cover, smooth vector field `h`, and cone lemma -/

/-- Smooth cutoff `θ(t)` equal to `0` for `t ≤ a`, `1 / t` for `t ≥ 2a`, and smooth on `ℝ`. -/
noncomputable def smoothInvCutoff (a : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a then 0
  else (expNegInvGlue (t - a) / (expNegInvGlue (t - a) + expNegInvGlue (2 * a - t))) / t

lemma contDiff_smoothInvCutoff {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothInvCutoff a) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  by_cases ht : t₀ < a
  · have hev : smoothInvCutoff a =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds ht] with t ht'
      simp [smoothInvCutoff, ht'.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at ht
    by_cases ht2 : a < t₀
    · have hev : smoothInvCutoff a =ᶠ[𝓝 t₀] fun t =>
          (expNegInvGlue (t - a) / (expNegInvGlue (t - a) + expNegInvGlue (2 * a - t))) / t := by
        filter_upwards [eventually_gt_nhds ht2] with t ht'
        simp [smoothInvCutoff, not_le.mpr ht']
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => expNegInvGlue (t - a)) t₀ :=
        (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp t₀ (contDiffAt_id.sub contDiffAt_const)
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => expNegInvGlue (2 * a - t)) t₀ :=
        (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp t₀ (contDiffAt_const.sub contDiffAt_id)
      have hden : expNegInvGlue (t₀ - a) + expNegInvGlue (2 * a - t₀) ≠ 0 := by
        have hp : 0 < expNegInvGlue (t₀ - a) := expNegInvGlue.pos_of_pos (by linarith)
        have hnn : 0 ≤ expNegInvGlue (2 * a - t₀) := expNegInvGlue.nonneg _
        linarith
      exact (h1.div (h1.add h2) hden).div contDiffAt_id (by linarith)
    · have ht0 : t₀ = a := le_antisymm (le_of_not_gt ht2) ht
      rw [ht0]
      have hev : smoothInvCutoff a =ᶠ[𝓝 a] fun t =>
          (expNegInvGlue (t - a) / (expNegInvGlue (t - a) + expNegInvGlue (2 * a - t))) / t := by
        filter_upwards [eventually_gt_nhds ha] with t ht'
        by_cases hle : t ≤ a
        · simp [smoothInvCutoff, hle, expNegInvGlue.zero_of_nonpos (show t - a ≤ 0 by linarith)]
        · simp [smoothInvCutoff, hle]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => expNegInvGlue (t - a)) a :=
        (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const)
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => expNegInvGlue (2 * a - t)) a :=
        (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp a (contDiffAt_const.sub contDiffAt_id)
      have hden : expNegInvGlue (a - a) + expNegInvGlue (2 * a - a) ≠ 0 := by
        have hp : 0 < expNegInvGlue (2 * a - a) := expNegInvGlue.pos_of_pos (by linarith)
        have hnn : 0 ≤ expNegInvGlue (a - a) := expNegInvGlue.nonneg _
        linarith
      exact (h1.div (h1.add h2) hden).div contDiffAt_id ha.ne'

lemma smoothInvCutoff_nonneg {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 ≤ smoothInvCutoff a t := by
  unfold smoothInvCutoff
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    have h1 : 0 ≤ expNegInvGlue (t - a) := expNegInvGlue.nonneg _
    have h2 : 0 ≤ expNegInvGlue (2 * a - t) := expNegInvGlue.nonneg _
    exact div_nonneg (div_nonneg h1 (add_nonneg h1 h2)) (by linarith)

lemma smoothInvCutoff_eq_inv {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 2 * a ≤ t) :
    smoothInvCutoff a t = t⁻¹ := by
  have h1 : ¬ t ≤ a := by linarith
  have h2 : expNegInvGlue (2 * a - t) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have h3 : 0 < expNegInvGlue (t - a) := expNegInvGlue.pos_of_pos (by linarith)
  simp [smoothInvCutoff, h1, h2, div_self h3.ne', one_div]

/-- Single-step cone lemma inside one Lipschitz chart `(Z, φ)`. -/
lemma chart_cone_step_in {d : ℕ} {D : Set (Rn (d + 1))} {Z : CoordCylinder d}
    {φ : Rn d → ℝ} {L : ℝ≥0} (hD : IsOpen D) (hchart : IsLipschitzChart D Z φ)
    (hLip : LipschitzOnWith L φ (Metric.ball 0 Z.r))
    {y w : Rn (d + 1)} {s : ℝ} (hs : 0 < s)
    (hycl : y ∈ closure D) (hyZ : y ∈ Z.set)
    (hy'Z : y + s • Z.A.linearIsometryEquiv.symm (eLast d) + w ∈ Z.set)
    (hw : ‖w‖ < s / Real.sqrt (1 + (L : ℝ) ^ 2)) :
    y + s • Z.A.linearIsometryEquiv.symm (eLast d) + w ∈ D := by
  set y' := y + s • Z.A.linearIsometryEquiv.symm (eLast d) + w
  rw [hchart.2.2 y' hy'Z]
  have hyle : φ (projBase d (Z.A y)) ≤ projLast d (Z.A y) :=
    (chart_mem_closure_iff hD hchart hyZ).mp hycl
  have hAy' : Z.A y' = Z.A y + s • eLast d + Z.A.linearIsometryEquiv w := by
    have h1 : y' = (s • Z.A.linearIsometryEquiv.symm (eLast d) + w) +ᵥ y := by
      simp [y', vadd_eq_add, add_assoc, add_comm, add_left_comm]
    rw [h1, AffineIsometryEquiv.map_vadd]
    simp [vadd_eq_add, add_assoc, add_comm, add_left_comm]
  have hpx : projBase d (Z.A y') = projBase d (Z.A y) + projBase d (Z.A.linearIsometryEquiv w) := by
    rw [hAy', projBase_add, projBase_add, projBase_smul]
    simp [eLast]
  have hpt : projLast d (Z.A y') = projLast d (Z.A y) + s + projLast d (Z.A.linearIsometryEquiv w) := by
    rw [hAy', projLast_add, projLast_add, projLast_smul]
    simp [eLast]
  rw [hpx, hpt]
  have hφdiff : |φ (projBase d (Z.A y) + projBase d (Z.A.linearIsometryEquiv w)) -
      φ (projBase d (Z.A y))| ≤ (L : ℝ) * ‖projBase d (Z.A.linearIsometryEquiv w)‖ := by
    have h1 : projBase d (Z.A y) + projBase d (Z.A.linearIsometryEquiv w) ∈ Metric.ball 0 Z.r := by
      rw [← hpx]; exact (mem_coordCylinder_iff Z y').mp hy'Z |>.1
    have h2 : projBase d (Z.A y) ∈ Metric.ball 0 Z.r := (mem_coordCylinder_iff Z y).mp hyZ |>.1
    have hd := hLip.dist_le_mul _ h1 _ h2
    simpa [Real.dist_eq, dist_eq_norm] using hd
  set w' := projBase d (Z.A.linearIsometryEquiv w)
  set wt := projLast d (Z.A.linearIsometryEquiv w)
  have hcs : (L : ℝ) * ‖w'‖ + |wt| ≤ Real.sqrt (1 + (L : ℝ) ^ 2) * ‖w‖ := by
    have hnorm : ‖w'‖ ^ 2 + wt ^ 2 = ‖w‖ ^ 2 := by
      rw [← norm_sq_eq_projBase_add_projLast, LinearIsometryEquiv.norm_map]
    have hsq : ((L : ℝ) * ‖w'‖ + |wt|) ^ 2 ≤ (1 + (L : ℝ) ^ 2) * ‖w‖ ^ 2 := by
      rw [← hnorm]
      have h0 : 0 ≤ (‖w'‖ - (L : ℝ) * |wt|) ^ 2 := sq_nonneg _
      have hwt : |wt| ^ 2 = wt ^ 2 := sq_abs wt
      nlinarith
    have hrhs : 0 ≤ Real.sqrt (1 + (L : ℝ) ^ 2) * ‖w‖ := by positivity
    have hlhs : 0 ≤ (L : ℝ) * ‖w'‖ + |wt| := by positivity
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + (L : ℝ) ^ 2 by positivity)]
  have hsqrtpos : 0 < Real.sqrt (1 + (L : ℝ) ^ 2) := by positivity
  have hlt : Real.sqrt (1 + (L : ℝ) ^ 2) * ‖w‖ < s := by
    rwa [lt_div_iff₀ hsqrtpos, mul_comm] at hw
  have h1 := (abs_le.mp hφdiff).2
  have h2 := neg_abs_le wt
  linarith

/-- Symmetric exterior cone step inside one Lipschitz chart `(Z, φ)`. -/
lemma chart_cone_step_out {d : ℕ} {D : Set (Rn (d + 1))} {Z : CoordCylinder d}
    {φ : Rn d → ℝ} {L : ℝ≥0} (hD : IsOpen D) (hchart : IsLipschitzChart D Z φ)
    (hLip : LipschitzOnWith L φ (Metric.ball 0 Z.r))
    {y w : Rn (d + 1)} {s : ℝ} (hs : 0 < s)
    (hyD : y ∉ D) (hyZ : y ∈ Z.set)
    (hy'Z : y - s • Z.A.linearIsometryEquiv.symm (eLast d) + w ∈ Z.set)
    (hw : ‖w‖ < s / Real.sqrt (1 + (L : ℝ) ^ 2)) :
    y - s • Z.A.linearIsometryEquiv.symm (eLast d) + w ∉ closure D := by
  set y' := y - s • Z.A.linearIsometryEquiv.symm (eLast d) + w
  rw [chart_mem_closure_iff hD hchart hy'Z]
  push_neg
  have hyle : projLast d (Z.A y) ≤ φ (projBase d (Z.A y)) := by
    have h := (hchart.2.2 y hyZ).not.mp hyD
    linarith
  have hAy' : Z.A y' = Z.A y - s • eLast d + Z.A.linearIsometryEquiv w := by
    have h1 : y' = (-(s • Z.A.linearIsometryEquiv.symm (eLast d)) + w) +ᵥ y := by
      simp [y', vadd_eq_add, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    rw [h1, AffineIsometryEquiv.map_vadd]
    simp [vadd_eq_add, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  have hpx : projBase d (Z.A y') = projBase d (Z.A y) + projBase d (Z.A.linearIsometryEquiv w) := by
    rw [hAy', projBase_add, projBase_sub, projBase_smul]
    simp [eLast]
  have hpt : projLast d (Z.A y') = projLast d (Z.A y) - s + projLast d (Z.A.linearIsometryEquiv w) := by
    rw [hAy', projLast_add, projLast_sub, projLast_smul]
    simp [eLast]
  rw [hpx, hpt]
  have hφdiff : |φ (projBase d (Z.A y) + projBase d (Z.A.linearIsometryEquiv w)) -
      φ (projBase d (Z.A y))| ≤ (L : ℝ) * ‖projBase d (Z.A.linearIsometryEquiv w)‖ := by
    have h1 : projBase d (Z.A y) + projBase d (Z.A.linearIsometryEquiv w) ∈ Metric.ball 0 Z.r := by
      rw [← hpx]; exact (mem_coordCylinder_iff Z y').mp hy'Z |>.1
    have h2 : projBase d (Z.A y) ∈ Metric.ball 0 Z.r := (mem_coordCylinder_iff Z y).mp hyZ |>.1
    have hd := hLip.dist_le_mul _ h1 _ h2
    simpa [Real.dist_eq, dist_eq_norm] using hd
  set w' := projBase d (Z.A.linearIsometryEquiv w)
  set wt := projLast d (Z.A.linearIsometryEquiv w)
  have hcs : (L : ℝ) * ‖w'‖ + |wt| ≤ Real.sqrt (1 + (L : ℝ) ^ 2) * ‖w‖ := by
    have hnorm : ‖w'‖ ^ 2 + wt ^ 2 = ‖w‖ ^ 2 := by
      rw [← norm_sq_eq_projBase_add_projLast, LinearIsometryEquiv.norm_map]
    have hsq : ((L : ℝ) * ‖w'‖ + |wt|) ^ 2 ≤ (1 + (L : ℝ) ^ 2) * ‖w‖ ^ 2 := by
      rw [← hnorm]
      have h0 : 0 ≤ (‖w'‖ - (L : ℝ) * |wt|) ^ 2 := sq_nonneg _
      have hwt : |wt| ^ 2 = wt ^ 2 := sq_abs wt
      nlinarith
    have hrhs : 0 ≤ Real.sqrt (1 + (L : ℝ) ^ 2) * ‖w‖ := by positivity
    have hlhs : 0 ≤ (L : ℝ) * ‖w'‖ + |wt| := by positivity
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + (L : ℝ) ^ 2 by positivity)]
  have hsqrtpos : 0 < Real.sqrt (1 + (L : ℝ) ^ 2) := by positivity
  have hlt : Real.sqrt (1 + (L : ℝ) ^ 2) * ‖w‖ < s := by
    rwa [lt_div_iff₀ hsqrtpos, mul_comm] at hw
  have h1 := (abs_le.mp hφdiff).1
  have h2 := le_abs_self wt
  linarith

/-- Convex combination cone lemma: moving along `∑ k, λ_k • e_k` stays inside `D` (or outside
`closure D`) with a uniform ball of radius `c * s`. -/
lemma convex_cone_in {d N : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    {Z : Fin N → CoordCylinder d} {φ : Fin N → Rn d → ℝ} {L : ℝ≥0}
    (hchart : ∀ k, IsLipschitzChart D (Z k) (φ k))
    (hLip : ∀ k, LipschitzOnWith L (φ k) (Metric.ball 0 (Z k).r))
    {y w : Rn (d + 1)} {s δ : ℝ} (hs : 0 < s) (hsδ : s < δ)
    (hycl : y ∈ closure D)
    {lam : Fin N → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : ∑ k : Fin N, lam k = 1)
    (hball : ∀ k, 0 < lam k → Metric.ball y (2 * δ) ⊆ (Z k).set)
    (hw : ‖w‖ < s / Real.sqrt (1 + (L : ℝ) ^ 2)) :
    y + s • (∑ k : Fin N, lam k • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w ∈ D := by
  have hc_le_one : (1 : ℝ) / Real.sqrt (1 + (L : ℝ) ^ 2) ≤ 1 := by
    have h1 : 1 ≤ Real.sqrt (1 + (L : ℝ) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    exact div_le_one_of_le₀ h1 (by positivity)
  have hw_lt_s : ‖w‖ < s := by
    calc ‖w‖ < s / Real.sqrt (1 + (L : ℝ) ^ 2) := hw
      _ = s * (1 / Real.sqrt (1 + (L : ℝ) ^ 2)) := by ring
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left hc_le_one hs.le
      _ = s := mul_one s
  -- Inductive walk along indices `0, ..., m - 1`
  have hstep : ∀ (m : ℕ) (hm : m ≤ N),
      let y_m := y + ∑ k : Fin N with k.1 < m,
        lam k • (s • (Z k).A.linearIsometryEquiv.symm (eLast d) + w)
      ‖y_m - y‖ < 2 * δ ∧
      (y_m ∈ closure D) ∧
      ((∃ k : Fin N, k.1 < m ∧ 0 < lam k) → y_m ∈ D) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero, sub_self,
        norm_zero, false_and, exists_false, IsEmpty.forall_iff, and_true]
      exact ⟨by linarith, hycl⟩
    | succ m ih =>
      have hm' : m ≤ N := Nat.le_of_succ_le hm
      obtain ⟨hdist_prev, hcl_prev, hD_prev⟩ := ih hm'
      set k₀ : Fin N := ⟨m, hm⟩
      have hfilt : (Finset.univ.filter (fun k : Fin N => k.1 < m + 1)) =
          insert k₀ (Finset.univ.filter (fun k : Fin N => k.1 < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀, Fin.ext_iff]
        omega
      have hk₀_not : k₀ ∉ Finset.univ.filter (fun k : Fin N => k.1 < m) := by simp [k₀]
      set y_prev := y + ∑ k : Fin N with k.1 < m,
        lam k • (s • (Z k).A.linearIsometryEquiv.symm (eLast d) + w)
      set y_cur := y + ∑ k : Fin N with k.1 < m + 1,
        lam k • (s • (Z k).A.linearIsometryEquiv.symm (eLast d) + w)
      have hy_eq : y_cur = y_prev + (lam k₀ * s) • (Z k₀).A.linearIsometryEquiv.symm (eLast d) +
          lam k₀ • w := by
        simp only [y_cur, y_prev, hfilt, Finset.sum_insert hk₀_not, smul_add, smul_smul]
        abel
      have hdist_cur : ‖y_cur - y‖ < 2 * δ := by
        rw [show y_cur - y = ∑ k : Fin N with k.1 < m + 1,
            lam k • (s • (Z k).A.linearIsometryEquiv.symm (eLast d) + w) by simp [y_cur]]
        calc ‖∑ k : Fin N with k.1 < m + 1,
              lam k • (s • (Z k).A.linearIsometryEquiv.symm (eLast d) + w)‖
            ≤ ∑ k : Fin N with k.1 < m + 1,
              ‖lam k • (s • (Z k).A.linearIsometryEquiv.symm (eLast d) + w)‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin N with k.1 < m + 1, lam k * (s + ‖w‖) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul, Real.norm_of_nonneg (hlam_nn k)]
              refine mul_le_mul_of_nonneg_left ?_ (hlam_nn k)
              calc ‖s • (Z k).A.linearIsometryEquiv.symm (eLast d) + w‖
                  ≤ ‖s • (Z k).A.linearIsometryEquiv.symm (eLast d)‖ + ‖w‖ := norm_add_le _ _
                _ = s + ‖w‖ := by
                    rw [norm_smul, Real.norm_of_nonneg hs.le,
                      LinearIsometryEquiv.norm_map, norm_eLast, mul_one]
          _ = (∑ k : Fin N with k.1 < m + 1, lam k) * (s + ‖w‖) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (s + ‖w‖) := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith [norm_nonneg w])
              calc ∑ k : Fin N with k.1 < m + 1, lam k
                  ≤ ∑ k : Fin N, lam k :=
                    Finset.sum_le_univ_sum_of_nonneg hlam_nn
                _ = 1 := hlam_sum
          _ < 2 * δ := by linarith
      refine ⟨hdist_cur, ?_, ?_⟩
      · by_cases hk0 : 0 < lam k₀
        · have hyprevZ : y_prev ∈ (Z k₀).set := hball k₀ hk0 (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_prev)
          have hycurZ : y_cur ∈ (Z k₀).set := hball k₀ hk0 (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_cur)
          have hmemD : y_cur ∈ D := by
            rw [hy_eq] at hycurZ ⊢
            refine chart_cone_step_in hD (hchart k₀) (hLip k₀) (mul_pos hk0 hs) hcl_prev hyprevZ hycurZ ?_
            rw [norm_smul, Real.norm_of_nonneg hk0.le, mul_div_assoc]
            exact mul_lt_mul_of_pos_left hw hk0
          exact subset_closure hmemD
        · have hk0z : lam k₀ = 0 := le_antisymm (le_of_not_gt hk0) (hlam_nn k₀)
          have : y_cur = y_prev := by simp [hy_eq, hk0z]
          rw [this]; exact hcl_prev
      · rintro ⟨k, hklt, hklam⟩
        by_cases hk0 : 0 < lam k₀
        · have hyprevZ : y_prev ∈ (Z k₀).set := hball k₀ hk0 (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_prev)
          have hycurZ : y_cur ∈ (Z k₀).set := hball k₀ hk0 (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_cur)
          rw [hy_eq] at hycurZ ⊢
          refine chart_cone_step_in hD (hchart k₀) (hLip k₀) (mul_pos hk0 hs) hcl_prev hyprevZ hycurZ ?_
          rw [norm_smul, Real.norm_of_nonneg hk0.le, mul_div_assoc]
          exact mul_lt_mul_of_pos_left hw hk0
        · have hk0z : lam k₀ = 0 := le_antisymm (le_of_not_gt hk0) (hlam_nn k₀)
          have : y_cur = y_prev := by simp [hy_eq, hk0z]
          rw [this]
          refine hD_prev ⟨k, ?_, hklam⟩
          have hne : k.1 ≠ m := fun heq => by
            have : k = k₀ := Fin.ext heq
            rw [this, hk0z] at hklam
            exact lt_irrefl 0 hklam
          omega
  obtain ⟨_, _, hfinal⟩ := hstep N le_rfl
  have hex : ∃ k : Fin N, k.1 < N ∧ 0 < lam k := by
    by_contra hno
    push_neg at hno
    have hzero : ∑ k : Fin N, lam k = 0 := Finset.sum_eq_zero fun k _ =>
      le_antisymm (hno k k.2) (hlam_nn k)
    linarith
  have hsum_eq : y + ∑ k : Fin N with k.1 < N,
      lam k • (s • (Z k).A.linearIsometryEquiv.symm (eLast d) + w) =
      y + s • (∑ k : Fin N, lam k • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w := by
    have hfilt : (Finset.univ.filter (fun k : Fin N => k.1 < N)) = Finset.univ := by
      ext k; simp [k.2]
    rw [hfilt]
    simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ← Finset.sum_smul,
      hlam_sum, one_smul]
    have hcomm : ∀ k : Fin N, lam k * s = s * lam k := fun k => mul_comm _ _
    simp_rw [hcomm]
    abel
  rw [← hsum_eq]
  exact hfinal hex

/-- Symmetric exterior convex cone lemma. -/
lemma convex_cone_out {d N : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    {Z : Fin N → CoordCylinder d} {φ : Fin N → Rn d → ℝ} {L : ℝ≥0}
    (hchart : ∀ k, IsLipschitzChart D (Z k) (φ k))
    (hLip : ∀ k, LipschitzOnWith L (φ k) (Metric.ball 0 (Z k).r))
    {y w : Rn (d + 1)} {s δ : ℝ} (hs : 0 < s) (hsδ : s < δ)
    (hyD : y ∉ D)
    {lam : Fin N → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : ∑ k : Fin N, lam k = 1)
    (hball : ∀ k, 0 < lam k → Metric.ball y (2 * δ) ⊆ (Z k).set)
    (hw : ‖w‖ < s / Real.sqrt (1 + (L : ℝ) ^ 2)) :
    y - s • (∑ k : Fin N, lam k • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w ∉ closure D := by
  have hc_le_one : (1 : ℝ) / Real.sqrt (1 + (L : ℝ) ^ 2) ≤ 1 := by
    have h1 : 1 ≤ Real.sqrt (1 + (L : ℝ) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    exact div_le_one_of_le₀ h1 (by positivity)
  have hw_lt_s : ‖w‖ < s := by
    calc ‖w‖ < s / Real.sqrt (1 + (L : ℝ) ^ 2) := hw
      _ = s * (1 / Real.sqrt (1 + (L : ℝ) ^ 2)) := by ring
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left hc_le_one hs.le
      _ = s := mul_one s
  have hstep : ∀ (m : ℕ) (hm : m ≤ N),
      let y_m := y + ∑ k : Fin N with k.1 < m,
        lam k • (-(s • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w)
      ‖y_m - y‖ < 2 * δ ∧
      (y_m ∉ D) ∧
      ((∃ k : Fin N, k.1 < m ∧ 0 < lam k) → y_m ∉ closure D) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero, sub_self,
        norm_zero, false_and, exists_false, IsEmpty.forall_iff, and_true]
      exact ⟨by linarith, hyD⟩
    | succ m ih =>
      have hm' : m ≤ N := Nat.le_of_succ_le hm
      obtain ⟨hdist_prev, hD_prev, hcl_prev⟩ := ih hm'
      set k₀ : Fin N := ⟨m, hm⟩
      have hfilt : (Finset.univ.filter (fun k : Fin N => k.1 < m + 1)) =
          insert k₀ (Finset.univ.filter (fun k : Fin N => k.1 < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀, Fin.ext_iff]
        omega
      have hk₀_not : k₀ ∉ Finset.univ.filter (fun k : Fin N => k.1 < m) := by simp [k₀]
      set y_prev := y + ∑ k : Fin N with k.1 < m,
        lam k • (-(s • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w)
      set y_cur := y + ∑ k : Fin N with k.1 < m + 1,
        lam k • (-(s • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w)
      have hy_eq : y_cur = y_prev - (lam k₀ * s) • (Z k₀).A.linearIsometryEquiv.symm (eLast d) +
          lam k₀ • w := by
        simp only [y_cur, y_prev, hfilt, Finset.sum_insert hk₀_not, smul_add, smul_neg, smul_smul,
          sub_eq_add_neg]
        abel
      have hdist_cur : ‖y_cur - y‖ < 2 * δ := by
        rw [show y_cur - y = ∑ k : Fin N with k.1 < m + 1,
            lam k • (-(s • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w) by simp [y_cur]]
        calc ‖∑ k : Fin N with k.1 < m + 1,
              lam k • (-(s • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w)‖
            ≤ ∑ k : Fin N with k.1 < m + 1,
              ‖lam k • (-(s • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w)‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin N with k.1 < m + 1, lam k * (s + ‖w‖) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul, Real.norm_of_nonneg (hlam_nn k)]
              refine mul_le_mul_of_nonneg_left ?_ (hlam_nn k)
              calc ‖-(s • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w‖
                  ≤ ‖-(s • (Z k).A.linearIsometryEquiv.symm (eLast d))‖ + ‖w‖ := norm_add_le _ _
                _ = s + ‖w‖ := by
                    rw [norm_neg, norm_smul, Real.norm_of_nonneg hs.le,
                      LinearIsometryEquiv.norm_map, norm_eLast, mul_one]
          _ = (∑ k : Fin N with k.1 < m + 1, lam k) * (s + ‖w‖) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (s + ‖w‖) := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith [norm_nonneg w])
              calc ∑ k : Fin N with k.1 < m + 1, lam k
                  ≤ ∑ k : Fin N, lam k := Finset.sum_le_univ_sum_of_nonneg hlam_nn
                _ = 1 := hlam_sum
          _ < 2 * δ := by linarith
      refine ⟨hdist_cur, ?_, ?_⟩
      · by_cases hk0 : 0 < lam k₀
        · have hyprevZ : y_prev ∈ (Z k₀).set := hball k₀ hk0 (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_prev)
          have hycurZ : y_cur ∈ (Z k₀).set := hball k₀ hk0 (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_cur)
          have hnotcl : y_cur ∉ closure D := by
            rw [hy_eq] at hycurZ ⊢
            refine chart_cone_step_out hD (hchart k₀) (hLip k₀) (mul_pos hk0 hs) hD_prev hyprevZ hycurZ ?_
            rw [norm_smul, Real.norm_of_nonneg hk0.le, mul_div_assoc]
            exact mul_lt_mul_of_pos_left hw hk0
          exact fun hmem => hnotcl (subset_closure hmem)
        · have hk0z : lam k₀ = 0 := le_antisymm (le_of_not_gt hk0) (hlam_nn k₀)
          have : y_cur = y_prev := by simp [hy_eq, hk0z]
          rw [this]; exact hD_prev
      · rintro ⟨k, hklt, hklam⟩
        by_cases hk0 : 0 < lam k₀
        · have hyprevZ : y_prev ∈ (Z k₀).set := hball k₀ hk0 (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_prev)
          have hycurZ : y_cur ∈ (Z k₀).set := hball k₀ hk0 (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_cur)
          rw [hy_eq] at hycurZ ⊢
          refine chart_cone_step_out hD (hchart k₀) (hLip k₀) (mul_pos hk0 hs) hD_prev hyprevZ hycurZ ?_
          rw [norm_smul, Real.norm_of_nonneg hk0.le, mul_div_assoc]
          exact mul_lt_mul_of_pos_left hw hk0
        · have hk0z : lam k₀ = 0 := le_antisymm (le_of_not_gt hk0) (hlam_nn k₀)
          have : y_cur = y_prev := by simp [hy_eq, hk0z]
          rw [this]
          refine hcl_prev ⟨k, ?_, hklam⟩
          have hne : k.1 ≠ m := fun heq => by
            have : k = k₀ := Fin.ext heq
            rw [this, hk0z] at hklam
            exact lt_irrefl 0 hklam
          omega
  obtain ⟨_, _, hfinal⟩ := hstep N le_rfl
  have hex : ∃ k : Fin N, k.1 < N ∧ 0 < lam k := by
    by_contra hno
    push_neg at hno
    have hzero : ∑ k : Fin N, lam k = 0 := Finset.sum_eq_zero fun k _ =>
      le_antisymm (hno k k.2) (hlam_nn k)
    linarith
  have hsum_eq : y + ∑ k : Fin N with k.1 < N,
      lam k • (-(s • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w) =
      y - s • (∑ k : Fin N, lam k • (Z k).A.linearIsometryEquiv.symm (eLast d)) + w := by
    have hfilt : (Finset.univ.filter (fun k : Fin N => k.1 < N)) = Finset.univ := by
      ext k; simp [k.2]
    rw [hfilt]
    simp_rw [smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.smul_sum, smul_smul, ← Finset.sum_smul, hlam_sum, one_smul]
    have hcomm : ∀ k : Fin N, lam k * s = s * lam k := fun k => mul_comm _ _
    simp_rw [hcomm, sub_eq_add_neg]
    abel
  rw [← hsum_eq]
  exact hfinal hex

/-- Bundled geometric data for a finite cover of `frontier D` together with the smooth
transverse vector field `h` constructed from a smooth partition of unity. -/
structure CoverData (d : ℕ) (D : Set (Rn (d + 1))) where
  N : ℕ
  Z : Fin N → CoordCylinder d
  Zstar : Fin N → CoordCylinder d
  φ : Fin N → Rn d → ℝ
  L : ℝ≥0
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  hA : ∀ k, (Zstar k).A = (Z k).A
  hr : ∀ k, (Zstar k).r = (Z k).r / 2
  hh : ∀ k, (Zstar k).h = (Z k).h / 2
  hchart : ∀ k, IsLipschitzChart D (Z k) (φ k)
  hLip : ∀ k, LipschitzOnWith L (φ k) (Metric.ball 0 (Z k).r)
  hφbound : ∀ k, ∀ x ∈ Metric.ball 0 (Z k).r, |φ k x| < (Z k).h / 4
  hcover : frontier D ⊆ ⋃ k : Fin N, (Zstar k).set
  hball_Zstar : ∀ k, ∀ y ∈ (Zstar k).set, Metric.ball y (4 * δ₀) ⊆ (Z k).set
  -- Partition of unity `ψ` and smooth vector field `h`
  ψ : Fin N → Rn (d + 1) → ℝ
  hψ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k)
  hψ_nn : ∀ k y, 0 ≤ ψ k y
  hψ_supp : ∀ k y, 0 < ψ k y → Metric.ball y (4 * δ₀) ⊆ (Zstar k).set
  hψ_sum : ∀ y, (∃ Q ∈ frontier D, dist y Q < δ₀) → ∑ k : Fin N, ψ k y = 1
  hcover_nhds : ∀ y, (∃ Q ∈ frontier D, dist y Q < δ₀) → ∃ k : Fin N, y ∈ (Zstar k).set
  M_h : ℝ≥0
  hvec_lip : LipschitzWith M_h (fun y => ∑ k : Fin N, ψ k y • (Z k).A.linearIsometryEquiv.symm (eLast d))

noncomputable def CoverData.hvec {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (y : Rn (d + 1)) :
    Rn (d + 1) :=
  ∑ k : Fin C.N, C.ψ k y • (C.Z k).A.linearIsometryEquiv.symm (eLast d)

noncomputable def CoverData.cCone {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : ℝ :=
  1 / Real.sqrt (1 + (C.L : ℝ) ^ 2)

lemma CoverData.cCone_pos {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : 0 < C.cCone := by
  unfold CoverData.cCone; positivity

lemma CoverData.cCone_le_one {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : C.cCone ≤ 1 := by
  unfold CoverData.cCone
  have h1 : 1 ≤ Real.sqrt (1 + (C.L : ℝ) ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  exact div_le_one_of_le₀ h1 (by positivity)

lemma CoverData.hvec_smooth {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) :
    ContDiff ℝ (⊤ : ℕ∞) C.hvec :=
  ContDiff.sum fun k _ => (C.hψ_smooth k).smul contDiff_const

lemma CoverData.hvec_dist_le {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (x y : Rn (d + 1)) : ‖C.hvec x - C.hvec y‖ ≤ (C.M_h : ℝ) * ‖x - y‖ := by
  have h := C.hvec_lip.dist_le_mul x y
  simpa [CoverData.hvec, dist_eq_norm] using h

lemma CoverData.norm_hvec_le_one {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    {y : Rn (d + 1)} (hy : ∃ Q ∈ frontier D, dist y Q < C.δ₀) :
    ‖C.hvec y‖ ≤ 1 := by
  calc ‖C.hvec y‖ ≤ ∑ k : Fin C.N, ‖C.ψ k y • (C.Z k).A.linearIsometryEquiv.symm (eLast d)‖ :=
        norm_sum_le _ _
    _ = ∑ k : Fin C.N, C.ψ k y := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (C.hψ_nn k y), LinearIsometryEquiv.norm_map,
          norm_eLast, mul_one]
    _ = 1 := C.hψ_sum y hy

lemma CoverData.cone_in {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    {y w : Rn (d + 1)} {s : ℝ} (hy_near : ∃ Q ∈ frontier D, dist y Q < C.δ₀)
    (hycl : y ∈ closure D) (hs : 0 < s) (hsδ : s < C.δ₀) (hw : ‖w‖ < C.cCone * s) :
    y + s • C.hvec y + w ∈ D := by
  refine convex_cone_in hD C.hchart C.hLip hs hsδ hycl (fun k => C.hψ_nn k y) (C.hψ_sum y hy_near)
    (fun k hk => ?_) ?_
  · exact (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans
      ((C.hψ_supp k y hk).trans (fun z hz => C.hball_Zstar k z hz (Metric.mem_ball_self (by linarith [C.hδ₀]))))
  · simpa [CoverData.cCone, div_eq_mul_inv, mul_comm] using hw

lemma CoverData.cone_out {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    {y w : Rn (d + 1)} {s : ℝ} (hy_near : ∃ Q ∈ frontier D, dist y Q < C.δ₀)
    (hyD : y ∉ D) (hs : 0 < s) (hsδ : s < C.δ₀) (hw : ‖w‖ < C.cCone * s) :
    y - s • C.hvec y + w ∉ closure D := by
  refine convex_cone_out hD C.hchart C.hLip hs hsδ hyD (fun k => C.hψ_nn k y) (C.hψ_sum y hy_near)
    (fun k hk => ?_) ?_
  · exact (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans
      ((C.hψ_supp k y hk).trans (fun z hz => C.hball_Zstar k z hz (Metric.mem_ball_self (by linarith [C.hδ₀]))))
  · simpa [CoverData.cCone, div_eq_mul_inv, mul_comm] using hw

lemma CoverData.cCone_le_norm_hvec {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) {Q : Rn (d + 1)} (hQ : Q ∈ frontier D) :
    C.cCone ≤ ‖C.hvec Q‖ := by
  by_contra hlt
  push Not at hlt
  set s := C.δ₀ / 2
  have hs : 0 < s := half_pos C.hδ₀
  have hsδ : s < C.δ₀ := half_lt_self C.hδ₀
  have hQnear : ∃ Q' ∈ frontier D, dist Q Q' < C.δ₀ := ⟨Q, hQ, by simp [C.hδ₀]⟩
  have hmem : Q + s • C.hvec Q + (-(s • C.hvec Q)) ∈ D := by
    refine C.cone_in hD hQnear hQ.1 hs hsδ ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
    simpa [mul_comm] using mul_lt_mul_of_pos_left hlt hs
  rw [add_neg_cancel_right] at hmem
  exact hQ.2 (hD.interior_eq.symm ▸ hmem)

/-- Every bounded Lipschitz domain with nonempty frontier admits a `CoverData`. -/
lemma exists_coverData {d : ℕ} {D : Set (Rn (d + 1))}
    (hLipD : IsLipschitzDomain D) (hBdd : Bornology.IsBounded D)
    (hne : (frontier D).Nonempty) :
    Nonempty (CoverData d D) := by
  have hD : IsOpen D := hLipD.1
  have hK : IsCompact (frontier D) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier, hBdd.closure.subset frontier_subset_closure⟩
  -- For each `p ∈ frontier D`, pick a centered shrunk chart and a small ball inside `Zstar`
  have hloc : ∀ p : frontier D,
      ∃ (Z Zstar : CoordCylinder d) (φ : Rn d → ℝ) (L : ℝ≥0) (ρ : ℝ),
        0 < ρ ∧
        Z.A p.1 = 0 ∧
        Zstar.A = Z.A ∧
        Zstar.r = Z.r / 2 ∧
        Zstar.h = Z.h / 2 ∧
        LipschitzOnWith L φ (Metric.ball 0 Z.r) ∧
        (∀ x ∈ Metric.ball 0 Z.r, |φ x| < Z.h / 4) ∧
        IsLipschitzChart D Z φ ∧
        Metric.ball p.1 (2 * ρ) ⊆ Zstar.set := by
    intro p
    obtain ⟨Z₀, φ₀, hpZ₀, hchart₀⟩ := hLipD.2 p.1 p.2
    obtain ⟨Z, Zstar, φ, L, hAp, hA, hr, hh, hLip, hφb, hchart, _⟩ :=
      exists_centered_shrunk_chart hD p.2 hpZ₀ hchart₀
    have hpZstar : p.1 ∈ Zstar.set := by
      rw [mem_coordCylinder_iff, hA, hAp, projBase_zero, projLast_zero, abs_zero]
      exact ⟨Metric.mem_ball_self Zstar.hr, Zstar.hh⟩
    obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_coordCylinder_set Zstar) p.1 hpZstar
    refine ⟨Z, Zstar, φ, L, ρ₀ / 2, by positivity, hAp, hA, hr, hh, hLip, hφb, hchart, ?_⟩
    rw [mul_div_cancel₀ ρ₀ (by norm_num)]
    exact hball
  choose Zf Zstarf φf Lf ρf hρf hApf hAf hrf hhf hLipf hφbf hchartf hballf using hloc
  -- Extract a finite subcover of `frontier D` by `ball p.1 (ρf p / 2)`
  have hcov_all : frontier D ⊆ ⋃ p : frontier D, Metric.ball p.1 (ρf p / 2) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hρf ⟨x, hx⟩])⟩
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun p : frontier D => Metric.ball p.1 (ρf p / 2))
    (fun _ => Metric.isOpen_ball) hcov_all
  have ht_ne : t.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (ht_cov hq)
    exact ⟨p, hp⟩
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let pts : Fin t.card → frontier D := fun k => (e k).1
  let Z : Fin t.card → CoordCylinder d := fun k => Zf (pts k)
  let Zstar : Fin t.card → CoordCylinder d := fun k => Zstarf (pts k)
  let φ : Fin t.card → Rn d → ℝ := fun k => φf (pts k)
  let ρ : Fin t.card → ℝ := fun k => ρf (pts k)
  have hNpos : 0 < t.card := Finset.card_pos.mpr ht_ne
  haveI : Nonempty (Fin t.card) := ⟨⟨0, hNpos⟩⟩
  let L : ℝ≥0 := Finset.univ.sup (fun k : Fin t.card => Lf (pts k))
  -- Build smooth bump functions `b k y = expNegInvGlue ((ρ k)^2 - ‖y - pts k‖^2)`
  let b : Fin t.card → Rn (d + 1) → ℝ := fun k y =>
    expNegInvGlue ((ρ k) ^ 2 - ‖y - (pts k).1‖ ^ 2)
  have hb_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (b k) := fun k => by
    have hnormsq : ContDiff ℝ (⊤ : ℕ∞) (fun y : Rn (d + 1) => ‖y - (pts k).1‖ ^ 2) := by
      have heq : (fun y : Rn (d + 1) => ‖y - (pts k).1‖ ^ 2) =
          fun y => inner ℝ (y - (pts k).1) (y - (pts k).1) := by
        ext y; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub hnormsq)
  have hb_nn : ∀ k y, 0 ≤ b k y := fun k y => expNegInvGlue.nonneg _
  have hb_pos_iff : ∀ k y, 0 < b k y ↔ y ∈ Metric.ball (pts k).1 (ρ k) := fun k y => by
    have hρpos := hρf (pts k)
    simp only [b, Metric.mem_ball, dist_eq_norm]
    constructor
    · intro h
      have hpos : 0 < (ρ k) ^ 2 - ‖y - (pts k).1‖ ^ 2 := by
        by_contra hle; push Not at hle
        rw [expNegInvGlue.zero_of_nonpos hle] at h
        exact lt_irrefl 0 h
      nlinarith [norm_nonneg (y - (pts k).1)]
    · intro h
      exact expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg (y - (pts k).1)])
  let S : Rn (d + 1) → ℝ := fun y => ∑ k : Fin t.card, b k y
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S := ContDiff.sum fun k _ => hb_smooth k
  have hS_pos_on : ∀ Q ∈ frontier D, 0 < S Q := by
    intro Q hQ
    obtain ⟨p, hpt, hQp⟩ := Set.mem_iUnion₂.mp (ht_cov hQ)
    let k := e.symm ⟨p, hpt⟩
    have hptsk : pts k = p := by simp [pts, k]
    have hbk : 0 < b k Q := by
      have hρk : ρ k = ρf p := by simp [ρ, hptsk]
      rw [hb_pos_iff, hptsk, hρk]
      exact Metric.ball_subset_ball (by linarith [hρf p]) hQp
    calc (0 : ℝ) < b k Q := hbk
      _ ≤ ∑ j : Fin t.card, b j Q :=
          Finset.single_le_sum (fun j _ => hb_nn j Q) (Finset.mem_univ k)
  obtain ⟨Qmin, hQmin_mem, hQmin⟩ := hK.exists_isMinOn hne hS_smooth.continuous.continuousOn
  set s₀ : ℝ := S Qmin
  have hs₀ : 0 < s₀ := hS_pos_on Qmin hQmin_mem
  let ψ : Fin t.card → Rn (d + 1) → ℝ := fun k y => b k y * smoothInvCutoff (s₀ / 4) (S y)
  have hψ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) := fun k =>
    (hb_smooth k).mul ((contDiff_smoothInvCutoff (by positivity)).comp hS_smooth)
  have hψ_nn : ∀ k y, 0 ≤ ψ k y := fun k y =>
    mul_nonneg (hb_nn k y) (smoothInvCutoff_nonneg (by positivity) (S y))
  -- Uniform radius `δ₁ > 0` so `S y ≥ s₀ / 2` whenever `dist y Q < δ₁` for some `Q ∈ frontier D`
  have hS_unif : ∃ δ₁ > 0, ∀ y, (∃ Q ∈ frontier D, dist y Q < δ₁) → s₀ / 2 ≤ S y := by
    have hopen : IsOpen {y | s₀ / 2 < S y} := isOpen_lt continuous_const hS_smooth.continuous
    have hsub : frontier D ⊆ {y | s₀ / 2 < S y} := fun Q hQ => by
      have hmin : s₀ ≤ S Q := hQmin hQ
      show s₀ / 2 < S Q
      linarith
    have hex : ∀ Q ∈ frontier D, ∃ r > 0, Metric.ball Q (2 * r) ⊆ {y | s₀ / 2 < S y} := by
      intro Q hQ
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hopen Q (hsub hQ)
      exact ⟨r / 2, by positivity, by rw [mul_div_cancel₀ r (by norm_num)]; exact hb⟩
    choose rf hrf hbf using hex
    obtain ⟨u, hu⟩ := hK.elim_finite_subcover (fun Q : frontier D => Metric.ball Q.1 (rf Q.1 Q.2))
      (fun _ => Metric.isOpen_ball) (fun Q hQ => Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, Metric.mem_ball_self (hrf Q hQ)⟩)
    have hu_ne : u.Nonempty := by
      obtain ⟨q, hq⟩ := hne
      obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (hu hq)
      exact ⟨p, hp⟩
    let δ₁ : ℝ := u.inf' hu_ne (fun Q => rf Q.1 Q.2)
    have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff hu_ne).mpr fun Q _ => hrf Q.1 Q.2
    refine ⟨δ₁, hδ₁, fun y ⟨Q, hQ, hyQ⟩ => ?_⟩
    obtain ⟨p, hpu, hQp⟩ := Set.mem_iUnion₂.mp (hu hQ)
    have hδle : δ₁ ≤ rf p.1 p.2 := Finset.inf'_le _ hpu
    have hyp : y ∈ Metric.ball p.1 (2 * rf p.1 p.2) := by
      rw [Metric.mem_ball] at hQp ⊢
      calc dist y p.1 ≤ dist y Q + dist Q p.1 := dist_triangle y Q p.1
        _ < δ₁ + rf p.1 p.2 := add_lt_add hyQ hQp
        _ ≤ 2 * rf p.1 p.2 := by linarith
    exact le_of_lt (hbf p.1 p.2 hyp)
  obtain ⟨δ₁, hδ₁, hS_ge⟩ := hS_unif
  -- Compute uniform positive `δ₀`
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin t.card =>
    min (min ((Z k).r / 2) ((Z k).h / 2)) (ρ k / 2))
  have hrMin : 0 < rMin := by
    rw [Finset.lt_inf'_iff]
    intro k _
    refine lt_min (lt_min (by linarith [(Z k).hr]) (by linarith [(Z k).hh])) (by linarith [hρf (pts k)])
  let δ₀ : ℝ := min δ₁ (rMin / 8)
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (by positivity)
  -- `hvec` is compactly supported and `C^∞`, hence globally Lipschitz!
  let hvec_fn : Rn (d + 1) → Rn (d + 1) :=
    fun y => ∑ k : Fin t.card, ψ k y • (Z k).A.linearIsometryEquiv.symm (eLast d)
  have hhvec_smooth : ContDiff ℝ (⊤ : ℕ∞) hvec_fn :=
    ContDiff.sum fun k _ => (hψ_smooth k).smul contDiff_const
  have hhvec_supp : HasCompactSupport hvec_fn := by
    have hsupp_sub : Function.support hvec_fn ⊆ ⋃ k : Fin t.card, Metric.closedBall (pts k).1 (ρ k) := by
      intro y hy
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      apply hy
      refine Finset.sum_eq_zero fun k _ => ?_
      have hbk0 : b k y = 0 := by
        have hnotb : y ∉ Metric.ball (pts k).1 (ρ k) :=
          fun h => hnot k (Metric.ball_subset_closedBall h)
        by_contra hne0
        exact hnotb ((hb_pos_iff k y).mp (lt_of_le_of_ne (hb_nn k y) (Ne.symm hne0)))
      simp [ψ, hbk0]
    exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun k => isCompact_closedBall _ _) hsupp_sub
  have hderiv_bdd : ∃ M : ℝ≥0, ∀ y, ‖fderiv ℝ hvec_fn y‖ ≤ M := by
    have hcont : Continuous (fun y => ‖fderiv ℝ hvec_fn y‖) :=
      (hhvec_smooth.continuous_fderiv (by simp)).norm
    have hsupp_fderiv : HasCompactSupport (fun y => ‖fderiv ℝ hvec_fn y‖) := by
      refine HasCompactSupport.of_support_subset_isCompact hhvec_supp.isCompact ?_
      intro y hy
      by_contra hnot
      have hev : hvec_fn =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport hvec_fn).isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hf0 : fderiv ℝ hvec_fn y = 0 := by
        rw [hev.fderiv_eq]; simp
      simp [hf0] at hy
    obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hsupp_fderiv
    exact ⟨Real.toNNReal (max M 0), fun y => by
      have h1 : ‖fderiv ℝ hvec_fn y‖ ≤ M := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM y
      calc ‖fderiv ℝ hvec_fn y‖ ≤ max M 0 := le_trans h1 (le_max_left _ _)
        _ = (Real.toNNReal (max M 0) : ℝ) := (Real.coe_toNNReal _ (le_max_right _ _)).symm⟩
  obtain ⟨M_h, hM_h⟩ := hderiv_bdd
  have hvec_lip : LipschitzWith M_h hvec_fn :=
    lipschitzWith_of_nnnorm_fderiv_le (hhvec_smooth.differentiable (by simp))
      (fun y => by exact_mod_cast hM_h y)
  refine ⟨⟨t.card, Z, Zstar, φ, L, δ₀, hδ₀,
    fun k => hAf (pts k), fun k => hrf (pts k), fun k => hhf (pts k),
    fun k => hchartf (pts k),
    fun k => (hLipf (pts k)).weaken (Finset.le_sup (f := fun j : Fin t.card => Lf (pts j)) (Finset.mem_univ k)),
    fun k => hφbf (pts k), ?_, ?_, ψ, hψ_smooth, hψ_nn, ?_, ?_, ?_, M_h, hvec_lip⟩⟩
  · -- frontier D ⊆ ⋃ k, (Zstar k).set
    intro Q hQ
    obtain ⟨p, hpt, hQp⟩ := Set.mem_iUnion₂.mp (ht_cov hQ)
    let k := e.symm ⟨p, hpt⟩
    have hptsk : pts k = p := by simp [pts, k]
    refine Set.mem_iUnion.mpr ⟨k, hballf (pts k) ?_⟩
    rw [hptsk]
    exact Metric.ball_subset_ball (by linarith [hρf p]) hQp
  · -- ∀ k, ∀ y ∈ (Zstar k).set, ball y (4 * δ₀) ⊆ (Z k).set
    intro k y hy z hz
    have hδle : 4 * δ₀ ≤ min ((Z k).r / 2) ((Z k).h / 2) := by
      have h1 : δ₀ ≤ rMin / 8 := min_le_right _ _
      have h2 : rMin ≤ min (min ((Z k).r / 2) ((Z k).h / 2)) (ρ k / 2) :=
        Finset.inf'_le _ (Finset.mem_univ k)
      have h3 : min (min ((Z k).r / 2) ((Z k).h / 2)) (ρ k / 2) ≤ min ((Z k).r / 2) ((Z k).h / 2) :=
        min_le_left _ _
      linarith
    have hdist : ‖(Z k).A z - (Z k).A y‖ < 4 * δ₀ := by
      rw [← dist_eq_norm, (Z k).A.dist_map]
      exact Metric.mem_ball.mp hz
    have hy1 : ‖projBase d ((Z k).A y)‖ < (Z k).r / 2 := by
      have := hy.1; rwa [hAf (pts k), hrf (pts k)] at this
    have hy2 : |projLast d ((Z k).A y)| < (Z k).h / 2 := by
      have := hy.2; rwa [hAf (pts k), hhf (pts k)] at this
    refine ⟨?_, ?_⟩
    · have h1 : ‖projBase d ((Z k).A z) - projBase d ((Z k).A y)‖ < 4 * δ₀ := by
        rw [← projBase_sub]
        exact lt_of_le_of_lt (norm_projBase_le d _) hdist
      calc ‖projBase d ((Z k).A z)‖
          ≤ ‖projBase d ((Z k).A y)‖ + ‖projBase d ((Z k).A z) - projBase d ((Z k).A y)‖ := by
            have := norm_add_le (projBase d ((Z k).A y)) (projBase d ((Z k).A z) - projBase d ((Z k).A y))
            simpa using this
        _ < (Z k).r / 2 + 4 * δ₀ := add_lt_add hy1 h1
        _ ≤ (Z k).r / 2 + (Z k).r / 2 := by linarith [le_trans hδle (min_le_left _ _)]
        _ = (Z k).r := add_halves _
    · have h1 : |projLast d ((Z k).A z) - projLast d ((Z k).A y)| < 4 * δ₀ := by
        rw [← projLast_sub]
        exact lt_of_le_of_lt (abs_projLast_le d _) hdist
      calc |projLast d ((Z k).A z)|
          ≤ |projLast d ((Z k).A y)| + |projLast d ((Z k).A z) - projLast d ((Z k).A y)| := by
            have := abs_add_le (projLast d ((Z k).A y)) (projLast d ((Z k).A z) - projLast d ((Z k).A y))
            simpa using this
        _ < (Z k).h / 2 + 4 * δ₀ := add_lt_add hy2 h1
        _ ≤ (Z k).h / 2 + (Z k).h / 2 := by linarith [le_trans hδle (min_le_right _ _)]
        _ = (Z k).h := add_halves _
  · -- hψ_supp: 0 < ψ k y → ball y (4 * δ₀) ⊆ (Zstar k).set
    intro k y hpos z hz
    have hbk : 0 < b k y := by
      by_contra hle; push Not at hle
      have h0 : b k y = 0 := le_antisymm hle (hb_nn k y)
      simp [ψ, h0] at hpos
    have hyb : dist y (pts k).1 < ρ k := Metric.mem_ball.mp ((hb_pos_iff k y).mp hbk)
    have hδρ : 4 * δ₀ ≤ ρ k := by
      have h1 : δ₀ ≤ rMin / 8 := min_le_right _ _
      have h2 : rMin ≤ min (min ((Z k).r / 2) ((Z k).h / 2)) (ρ k / 2) :=
        Finset.inf'_le _ (Finset.mem_univ k)
      have h3 : min (min ((Z k).r / 2) ((Z k).h / 2)) (ρ k / 2) ≤ ρ k / 2 := min_le_right _ _
      linarith
    refine hballf (pts k) ?_
    rw [Metric.mem_ball]
    calc dist z (pts k).1 ≤ dist z y + dist y (pts k).1 := dist_triangle z y (pts k).1
      _ < 4 * δ₀ + ρ k := add_lt_add (Metric.mem_ball.mp hz) hyb
      _ ≤ 2 * ρ k := by linarith
  · -- hψ_sum
    intro y ⟨Q, hQ, hyQ⟩
    have hSy : s₀ / 2 ≤ S y := hS_ge y ⟨Q, hQ, lt_of_lt_of_le hyQ (min_le_left _ _)⟩
    have hSy_pos : 0 < S y := by linarith
    have hcut : smoothInvCutoff (s₀ / 4) (S y) = (S y)⁻¹ :=
      smoothInvCutoff_eq_inv (by positivity) (by linarith)
    simp only [ψ, hcut, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hSy_pos.ne'
  · -- hcover_nhds
    intro y ⟨Q, hQ, hyQ⟩
    obtain ⟨p, hpt, hQp⟩ := Set.mem_iUnion₂.mp (ht_cov hQ)
    let k := e.symm ⟨p, hpt⟩
    have hptsk : pts k = p := by simp [pts, k]
    have hδρ : δ₀ ≤ ρ k / 2 := by
      have h1 : δ₀ ≤ rMin / 8 := min_le_right _ _
      have h2 : rMin ≤ min (min ((Z k).r / 2) ((Z k).h / 2)) (ρ k / 2) :=
        Finset.inf'_le _ (Finset.mem_univ k)
      have h3 : min (min ((Z k).r / 2) ((Z k).h / 2)) (ρ k / 2) ≤ ρ k / 2 := min_le_right _ _
      linarith
    refine ⟨k, hballf (pts k) ?_⟩
    rw [Metric.mem_ball, hptsk]
    calc dist y p.1 ≤ dist y Q + dist Q p.1 := dist_triangle y Q p.1
      _ < δ₀ + ρf p / 2 := add_lt_add hyQ (Metric.mem_ball.mp hQp)
      _ ≤ 2 * ρf p := by
        have : ρ k = ρf p := by simp [ρ, hptsk]
        linarith [hρf p]

/-! ### Section 2: Radial smooth mollifier `moll`, regularized indicator `mollInd`, and `approxDomain` -/

/-- Unnormalized smooth radial bump function `expNegInvGlue (1 - ‖w‖^2)` on `ℝ^{d+1}`. -/
noncomputable def mollRaw (d : ℕ) (w : Rn (d + 1)) : ℝ :=
  expNegInvGlue (1 - ‖w‖ ^ 2)

lemma contDiff_mollRaw (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mollRaw d) := by
  have hnormsq : ContDiff ℝ (⊤ : ℕ∞) (fun w : Rn (d + 1) => ‖w‖ ^ 2) := by
    have heq : (fun w : Rn (d + 1) => ‖w‖ ^ 2) = fun w => inner ℝ w w := by
      ext w; exact (real_inner_self_eq_norm_sq w).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  exact (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub hnormsq)

lemma mollRaw_nonneg (d : ℕ) (w : Rn (d + 1)) : 0 ≤ mollRaw d w :=
  expNegInvGlue.nonneg _

lemma mollRaw_pos_iff (d : ℕ) (w : Rn (d + 1)) : 0 < mollRaw d w ↔ ‖w‖ < 1 := by
  unfold mollRaw
  constructor
  · intro h
    have hpos : 0 < 1 - ‖w‖ ^ 2 := by
      by_contra hle; push Not at hle
      rw [expNegInvGlue.zero_of_nonpos hle] at h
      exact lt_irrefl 0 h
    nlinarith [norm_nonneg w]
  · intro h
    exact expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg w])

lemma mollRaw_zero_of_one_le (d : ℕ) {w : Rn (d + 1)} (hw : 1 ≤ ‖w‖) : mollRaw d w = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith [norm_nonneg w])

lemma hasCompactSupport_mollRaw (d : ℕ) : HasCompactSupport (mollRaw d) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Rn (d + 1)) 1) ?_
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; push Not at hlt
  exact hw (mollRaw_zero_of_one_le d hlt.le)

lemma integrable_mollRaw (d : ℕ) : Integrable (mollRaw d) volume :=
  (contDiff_mollRaw d).continuous.integrable_of_hasCompactSupport (hasCompactSupport_mollRaw d)

lemma integral_mollRaw_pos (d : ℕ) : 0 < ∫ w : Rn (d + 1), mollRaw d w := by
  have hcont : Continuous (mollRaw d) := (contDiff_mollRaw d).continuous
  have hne : mollRaw d 0 ≠ 0 := by
    have hpos : 0 < mollRaw d 0 := (mollRaw_pos_iff d 0).mpr (by simp)
    exact hpos.ne'
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_mollRaw d) (mollRaw_nonneg d) hne

/-- Normalized smooth radial mollifier `η` supported in the unit ball `B(0, 1)`. -/
noncomputable def moll (d : ℕ) (w : Rn (d + 1)) : ℝ :=
  (∫ z : Rn (d + 1), mollRaw d z)⁻¹ * mollRaw d w

lemma contDiff_moll (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (moll d) :=
  contDiff_const.mul (contDiff_mollRaw d)

lemma moll_nonneg (d : ℕ) (w : Rn (d + 1)) : 0 ≤ moll d w :=
  mul_nonneg (inv_nonneg.mpr (integral_mollRaw_pos d).le) (mollRaw_nonneg d w)

lemma moll_pos_iff (d : ℕ) (w : Rn (d + 1)) : 0 < moll d w ↔ ‖w‖ < 1 := by
  unfold moll
  rw [mul_pos_iff_of_pos_left (inv_pos.mpr (integral_mollRaw_pos d))]
  exact mollRaw_pos_iff d w

lemma moll_zero_of_one_le (d : ℕ) {w : Rn (d + 1)} (hw : 1 ≤ ‖w‖) : moll d w = 0 := by
  simp [moll, mollRaw_zero_of_one_le d hw]

lemma hasCompactSupport_moll (d : ℕ) : HasCompactSupport (moll d) :=
  (hasCompactSupport_mollRaw d).mul_left

lemma integrable_moll (d : ℕ) : Integrable (moll d) volume :=
  (integrable_mollRaw d).const_mul _

lemma integral_moll (d : ℕ) : ∫ w : Rn (d + 1), moll d w = 1 := by
  unfold moll
  rw [integral_const_mul, inv_mul_cancel₀ (integral_mollRaw_pos d).ne']

lemma moll_map_linearIsometryEquiv (d : ℕ) (Q : Rn (d + 1) ≃ₗᵢ[ℝ] Rn (d + 1)) (w : Rn (d + 1)) :
    moll d (Q w) = moll d w := by
  simp [moll, mollRaw, Q.norm_map]

/-- Rescaled mollifier `η_ε(w) = ε^{-(d+1)} η(ε⁻¹ • w)`. -/
noncomputable def mollScaled (d : ℕ) (ε : ℝ) (w : Rn (d + 1)) : ℝ :=
  (ε ^ (d + 1))⁻¹ * moll d (ε⁻¹ • w)

lemma contDiff_mollScaled (d : ℕ) (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollScaled d ε) :=
  contDiff_const.mul ((contDiff_moll d).comp (contDiff_const_smul ε⁻¹))

lemma mollScaled_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (w : Rn (d + 1)) : 0 ≤ mollScaled d ε w :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _)) (moll_nonneg d _)

lemma mollScaled_pos_iff (d : ℕ) {ε : ℝ} (hε : 0 < ε) (w : Rn (d + 1)) :
    0 < mollScaled d ε w ↔ ‖w‖ < ε := by
  unfold mollScaled
  rw [mul_pos_iff_of_pos_left (inv_pos.mpr (pow_pos hε _)), moll_pos_iff,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_lt_iff₀ hε, mul_one]

lemma mollScaled_zero_of_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) {w : Rn (d + 1)} (hw : ε ≤ ‖w‖) :
    mollScaled d ε w = 0 := by
  unfold mollScaled
  have h1 : 1 ≤ ‖ε⁻¹ • w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), le_inv_mul_iff₀ hε, mul_one]
    exact hw
  rw [moll_zero_of_one_le d h1, mul_zero]

lemma hasCompactSupport_mollScaled (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mollScaled d ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Rn (d + 1)) ε) ?_
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; push Not at hlt
  exact hw (mollScaled_zero_of_le d hε hlt.le)

lemma integral_mollScaled (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ w : Rn (d + 1), mollScaled d ε w = 1 := by
  unfold mollScaled
  rw [integral_const_mul, Measure.integral_comp_smul]
  have hdim : Module.finrank ℝ (Rn (d + 1)) = d + 1 := by simp
  rw [hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hε _), smul_eq_mul, integral_moll, mul_one,
    inv_mul_cancel₀ (pow_pos hε _).ne']

/-- Mollified indicator function `u_ε(y) = (1_D * η_ε)(y) = ∫ w, 1_D(y - ε • w) η(w) dw`. -/
noncomputable def mollInd (d : ℕ) (D : Set (Rn (d + 1))) (ε : ℝ) (y : Rn (d + 1)) : ℝ :=
  ∫ w : Rn (d + 1), Set.indicator D (fun _ => (1 : ℝ)) (y - ε • w) * moll d w

lemma mollInd_eq_convolution (d : ℕ) (D : Set (Rn (d + 1))) {ε : ℝ} (hε : 0 < ε) (y : Rn (d + 1)) :
    mollInd d D ε y = (mollScaled d ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Set.indicator D (fun _ => (1 : ℝ))) y := by
  unfold mollInd
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mollScaled]
  have h1 : ∫ t : Rn (d + 1),
      (ε ^ (d + 1))⁻¹ * moll d (ε⁻¹ • t) * Set.indicator D (fun _ => (1 : ℝ)) (y - t) =
      (ε ^ (d + 1))⁻¹ * ∫ t : Rn (d + 1),
        moll d (ε⁻¹ • t) * Set.indicator D (fun _ => (1 : ℝ)) (y - t) := by
    rw [← integral_const_mul]
    congr 1; ext t; ring
  rw [h1]
  have h2 := Measure.integral_comp_smul (μ := (volume : Measure (Rn (d + 1))))
    (f := fun w : Rn (d + 1) => moll d w * Set.indicator D (fun _ => (1 : ℝ)) (y - ε • w)) ε⁻¹
  have hdim : Module.finrank ℝ (Rn (d + 1)) = d + 1 := by simp
  simp only [hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hε _), smul_eq_mul] at h2
  have h3 : (fun t : Rn (d + 1) => moll d (ε⁻¹ • t) * Set.indicator D (fun _ => (1 : ℝ)) (y - t)) =
      fun t => moll d (ε⁻¹ • t) * Set.indicator D (fun _ => (1 : ℝ)) (y - ε • (ε⁻¹ • t)) := by
    ext t; rw [smul_inv_smul₀ hε.ne']
  rw [h3, h2, ← mul_assoc, inv_mul_cancel₀ (pow_pos hε _).ne', one_mul]
  congr 1; ext w; ring

lemma contDiff_mollInd (d : ℕ) {D : Set (Rn (d + 1))} (hD : IsOpen D) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mollInd d D ε) := by
  have heq : mollInd d D ε = (mollScaled d ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Set.indicator D (fun _ => (1 : ℝ))) := funext (mollInd_eq_convolution d D hε)
  rw [heq]
  have hloc : LocallyIntegrable (Set.indicator D (fun _ => (1 : ℝ))) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hD.measurableSet
  exact (hasCompactSupport_mollScaled d hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_mollScaled d ε) hloc

lemma mollInd_nonneg (d : ℕ) (D : Set (Rn (d + 1))) (ε : ℝ) (y : Rn (d + 1)) :
    0 ≤ mollInd d D ε y := by
  refine integral_nonneg fun w => mul_nonneg ?_ (moll_nonneg d w)
  by_cases h : y - ε • w ∈ D <;> simp [h]

lemma integrable_mollInd_integrand (d : ℕ) {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (ε : ℝ) (y : Rn (d + 1)) :
    Integrable (fun w : Rn (d + 1) => Set.indicator D (fun _ => (1 : ℝ)) (y - ε • w) * moll d w)
      volume := by
  have heq : (fun w : Rn (d + 1) => Set.indicator D (fun _ => (1 : ℝ)) (y - ε • w) * moll d w) =
      Set.indicator ((fun w : Rn (d + 1) => y - ε • w) ⁻¹' D) (moll d) := by
    ext w
    by_cases h : y - ε • w ∈ D
    · simp [Set.indicator_of_mem, h]
    · simp [Set.indicator_of_notMem, h]
  rw [heq]
  have hopen : IsOpen ((fun w : Rn (d + 1) => y - ε • w) ⁻¹' D) :=
    hD.preimage (continuous_const.sub (continuous_const_smul ε))
  exact (integrable_moll d).indicator hopen.measurableSet

lemma mollInd_le_one (d : ℕ) {D : Set (Rn (d + 1))} (hD : IsOpen D) (ε : ℝ)
    (y : Rn (d + 1)) : mollInd d D ε y ≤ 1 := by
  rw [← integral_moll d]
  refine integral_mono (integrable_mollInd_integrand d hD ε y) (integrable_moll d) fun w => ?_
  by_cases h : y - ε • w ∈ D <;> simp [h, moll_nonneg d w]

lemma mollInd_eq_one_of_ball_subset (d : ℕ) {D : Set (Rn (d + 1))} {ε : ℝ} (hε : 0 < ε)
    {y : Rn (d + 1)} (hsub : Metric.ball y ε ⊆ D) : mollInd d D ε y = 1 := by
  rw [← integral_moll d]
  unfold mollInd
  congr 1; ext w
  by_cases hw : ‖w‖ < 1
  · have hmem : y - ε • w ∈ D := hsub (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hε.le]
      nlinarith)
    simp [hmem]
  · push Not at hw
    rw [moll_zero_of_one_le d hw, mul_zero]

lemma mollInd_eq_zero_of_ball_disjoint (d : ℕ) {D : Set (Rn (d + 1))} {ε : ℝ} (hε : 0 < ε)
    {y : Rn (d + 1)} (hdisj : Disjoint (Metric.ball y ε) D) : mollInd d D ε y = 0 := by
  unfold mollInd
  have hzero : (fun w : Rn (d + 1) => Set.indicator D (fun _ => (1 : ℝ)) (y - ε • w) * moll d w) =
      fun _ => (0 : ℝ) := by
    ext w
    by_cases hw : ‖w‖ < 1
    · have hnot : y - ε • w ∉ D := Set.disjoint_left.mp hdisj (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hε.le]
        nlinarith)
      simp [hnot]
    · push Not at hw
      simp [moll_zero_of_one_le d hw]
  rw [hzero, integral_zero]

/-- Exterior cone mass `α_L = ∫_{L ‖w'‖ < w_{d+1}} η(w) dw`. -/
noncomputable def coneMass (d : ℕ) (L : ℝ≥0) : ℝ :=
  ∫ w : Rn (d + 1),
    Set.indicator {w : Rn (d + 1) | (L : ℝ) * ‖projBase d w‖ < projLast d w} (moll d) w

lemma isOpen_coneSet (d : ℕ) (L : ℝ≥0) :
    IsOpen {w : Rn (d + 1) | (L : ℝ) * ‖projBase d w‖ < projLast d w} :=
  isOpen_lt (continuous_const.mul (continuous_projBase d).norm) (continuous_projLast d)

lemma coneMass_pos (d : ℕ) (L : ℝ≥0) : 0 < coneMass d L := by
  set U := {w : Rn (d + 1) | (L : ℝ) * ‖projBase d w‖ < projLast d w}
  have hUopen : IsOpen U := isOpen_coneSet d L
  set p₀ : Rn (d + 1) := (1 / 2 : ℝ) • eLast d
  have hp₀U : p₀ ∈ U := by
    simp [U, p₀, projBase_smul, projLast_smul, eLast]
  have hp₀B : ‖p₀‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_eLast]; norm_num
  have hopen : IsOpen (U ∩ Metric.ball 0 1) := hUopen.inter Metric.isOpen_ball
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p₀ ⟨hp₀U, by simpa [Metric.mem_ball] using hp₀B⟩
  have hball_sub : Metric.closedBall p₀ (r / 2) ⊆ U ∩ Metric.ball 0 1 :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨q, hq_mem, hq_min⟩ := (isCompact_closedBall p₀ (r / 2)).exists_isMinOn
    ⟨p₀, Metric.mem_closedBall_self (by positivity)⟩ (contDiff_moll d).continuous.continuousOn
  have hm_pos : 0 < moll d q := (moll_pos_iff d q).mpr (by
    simpa [Metric.mem_ball] using (hball_sub hq_mem).2)
  have hint_ind : Integrable (Set.indicator U (moll d)) volume :=
    (integrable_moll d).indicator hUopen.measurableSet
  have hint_const : Integrable (Set.indicator (Metric.closedBall p₀ (r / 2)) (fun _ => moll d q)) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have hle : ∫ w, Set.indicator (Metric.closedBall p₀ (r / 2)) (fun _ => moll d q) w ≤ coneMass d L := by
    refine integral_mono hint_const hint_ind fun w => ?_
    by_cases hw : w ∈ Metric.closedBall p₀ (r / 2)
    · have hwU : w ∈ U := (hball_sub hw).1
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hwU]
      exact hq_min hw
    · rw [Set.indicator_of_notMem hw]
      by_cases hwU : w ∈ U
      · rw [Set.indicator_of_mem hwU]; exact moll_nonneg d w
      · rw [Set.indicator_of_notMem hwU]
  have hpos_ball : 0 < ∫ w, Set.indicator (Metric.closedBall p₀ (r / 2)) (fun _ => moll d q) w := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    refine mul_pos ?_ hm_pos
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume p₀ (by positivity)).ne'
      measure_closedBall_lt_top.ne
  linarith

lemma coneMass_le_one (d : ℕ) (L : ℝ≥0) : coneMass d L ≤ 1 := by
  rw [← integral_moll d]
  refine integral_mono ((integrable_moll d).indicator (isOpen_coneSet d L).measurableSet)
    (integrable_moll d) fun w => ?_
  by_cases hw : w ∈ {w : Rn (d + 1) | (L : ℝ) * ‖projBase d w‖ < projLast d w}
  · rw [Set.indicator_of_mem hw]
  · rw [Set.indicator_of_notMem hw]; exact moll_nonneg d w

/-- The interior level-set threshold `c_L = 1 - α_L / 2 ∈ (1 - α_L, 1)`. -/
noncomputable def cLevel (d : ℕ) (L : ℝ≥0) : ℝ := 1 - coneMass d L / 2

lemma cLevel_lt_one (d : ℕ) (L : ℝ≥0) : cLevel d L < 1 := by
  unfold cLevel; linarith [coneMass_pos d L]

lemma one_sub_coneMass_lt_cLevel (d : ℕ) (L : ℝ≥0) : 1 - coneMass d L < cLevel d L := by
  unfold cLevel; linarith [coneMass_pos d L]

lemma cLevel_pos (d : ℕ) (L : ℝ≥0) : 0 < cLevel d L := by
  unfold cLevel; linarith [coneMass_le_one d L]

/-- Any preconnected set intersecting both an open set `D` and `Dᶜ` intersects `frontier D`. -/
lemma isPreconnected_inter_frontier_nonempty {X : Type*} [TopologicalSpace X] {s D : Set X}
    (hs : IsPreconnected s) (hD : IsOpen D)
    (h1 : (s ∩ D).Nonempty) (h2 : (s ∩ Dᶜ).Nonempty) :
    (s ∩ frontier D).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : s ⊆ D ∪ (closure D)ᶜ := by
    intro x hx
    by_cases hxcl : x ∈ closure D
    · left
      by_contra hxD
      have hxfr : x ∈ frontier D := ⟨hxcl, by rwa [hD.interior_eq]⟩
      have : x ∈ (∅ : Set X) := h ▸ ⟨hx, hxfr⟩
      exact this
    · exact Or.inr hxcl
  have h2' : (s ∩ (closure D)ᶜ).Nonempty := by
    obtain ⟨x, hxs, hxD⟩ := h2
    refine ⟨x, hxs, fun hxcl => ?_⟩
    have hxfr : x ∈ frontier D := ⟨hxcl, by rwa [hD.interior_eq]⟩
    have : x ∈ (∅ : Set X) := h ▸ ⟨hxs, hxfr⟩
    exact this
  obtain ⟨x, _, hxD, hxnc⟩ := hs D (closure D)ᶜ hD isClosed_closure.isOpen_compl hsub h1 h2'
  exact hxnc (subset_closure hxD)

/-- Any ball disjoint from `frontier D` lies either entirely inside `D` or entirely outside `D`. -/
lemma ball_disjoint_of_notMem_of_disjoint_frontier {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    {y : Rn (d + 1)} {ε : ℝ} (hε : 0 < ε) (hyD : y ∉ D)
    (hfr : ∀ Q ∈ frontier D, ε ≤ dist y Q) : Disjoint (Metric.ball y ε) D := by
  rw [Set.disjoint_left]
  intro z hzB hzD
  obtain ⟨Q, hQB, hQfr⟩ := isPreconnected_inter_frontier_nonempty (convex_ball y ε).isPreconnected
    hD ⟨z, hzB, hzD⟩ ⟨y, Metric.mem_ball_self hε, hyD⟩
  have h1 : dist Q y < ε := Metric.mem_ball.mp hQB
  rw [dist_comm] at h1
  linarith [hfr Q hQfr]

/-- On `Dᶜ`, the mollified indicator `mollInd d D ε` is uniformly bounded above by `1 - coneMass d C.L`. -/
lemma mollInd_le_on_compl {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    {ε : ℝ} (hε : 0 < ε) (hεδ : ε < C.δ₀) {y : Rn (d + 1)} (hyD : y ∉ D) :
    mollInd d D ε y ≤ 1 - coneMass d C.L := by
  by_cases hnear : ∃ Q ∈ frontier D, dist y Q < ε
  · obtain ⟨Q, hQ, hyQ⟩ := hnear
    obtain ⟨k, hyZstar⟩ := C.hcover_nhds y ⟨Q, hQ, lt_trans hyQ hεδ⟩
    have hballZ : Metric.ball y ε ⊆ (C.Z k).set :=
      (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans (C.hball_Zstar k y hyZstar)
    have hyZ : y ∈ (C.Z k).set := hballZ (Metric.mem_ball_self hε)
    have hy_le : projLast d ((C.Z k).A y) ≤ C.φ k (projBase d ((C.Z k).A y)) := by
      have := ((C.hchart k).2.2 y hyZ).not.mp hyD
      linarith
    set Qk : Rn (d + 1) ≃ₗᵢ[ℝ] Rn (d + 1) := (C.Z k).A.linearIsometryEquiv.symm
    have hmp : MeasurePreserving Qk.toHomeomorph.toMeasurableEquiv volume volume :=
      Qk.measurePreserving
    have hrewrite : mollInd d D ε y =
        ∫ w : Rn (d + 1), Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Qk w) * moll d w := by
      unfold mollInd
      rw [← hmp.integral_comp' (g := fun u => Set.indicator D (fun _ => (1 : ℝ)) (y - ε • u) * moll d u)]
      congr 1; ext w
      exact congrArg _ (moll_map_linearIsometryEquiv d Qk w)
    rw [hrewrite]
    set U := {w : Rn (d + 1) | (C.L : ℝ) * ‖projBase d w‖ < projLast d w}
    have hUopen : IsOpen U := isOpen_coneSet d C.L
    have hpoint : ∀ w : Rn (d + 1),
        Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Qk w) * moll d w ≤
          moll d w - Set.indicator U (moll d) w := by
      intro w
      by_cases hw1 : ‖w‖ < 1
      · by_cases hwU : w ∈ U
        · have hzB : y - ε • Qk w ∈ Metric.ball y ε := by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg hε.le, Qk.norm_map]
            nlinarith
          have hzZ : y - ε • Qk w ∈ (C.Z k).set := hballZ hzB
          have hAz : (C.Z k).A (y - ε • Qk w) = (C.Z k).A y - ε • w := by
            have h1 : y - ε • Qk w = (-(ε • Qk w)) +ᵥ y := by simp [vadd_eq_add, sub_eq_add_neg, add_comm]
            rw [h1, AffineIsometryEquiv.map_vadd]
            simp [Qk, vadd_eq_add, sub_eq_add_neg, add_comm]
          have hnotD : y - ε • Qk w ∉ D := by
            rw [(C.hchart k).2.2 _ hzZ, hAz, projBase_sub, projBase_smul, projLast_sub, projLast_smul]
            have hx1 : projBase d ((C.Z k).A y) - ε • projBase d w ∈ Metric.ball 0 (C.Z k).r := by
              have := (mem_coordCylinder_iff (C.Z k) _).mp hzZ |>.1
              rwa [hAz, projBase_sub, projBase_smul] at this
            have hx2 : projBase d ((C.Z k).A y) ∈ Metric.ball 0 (C.Z k).r :=
              (mem_coordCylinder_iff (C.Z k) y).mp hyZ |>.1
            have hlip := (C.hLip k).dist_le_mul _ hx1 _ hx2
            rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg hε.le] at hlip
            have hlip1 := (abs_le.mp hlip).1
            have hwU' : (C.L : ℝ) * ‖projBase d w‖ < projLast d w := hwU
            nlinarith
          rw [Set.indicator_of_notMem hnotD, zero_mul, Set.indicator_of_mem hwU, sub_self]
        · rw [Set.indicator_of_notMem hwU, sub_zero]
          by_cases hmem : y - ε • Qk w ∈ D
          · rw [Set.indicator_of_mem hmem, one_mul]
          · rw [Set.indicator_of_notMem hmem, zero_mul]; exact moll_nonneg d w
      · push Not at hw1
        have hz : moll d w = 0 := moll_zero_of_one_le d hw1
        by_cases hwU : w ∈ U
        · rw [Set.indicator_of_mem hwU, hz, mul_zero, sub_self]
        · rw [Set.indicator_of_notMem hwU, hz, mul_zero, sub_zero]
    have hint1 : Integrable (fun w : Rn (d + 1) =>
        Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Qk w) * moll d w) volume := by
      have heq : (fun w : Rn (d + 1) => Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Qk w) * moll d w) =
          Set.indicator ((fun w : Rn (d + 1) => y - ε • Qk w) ⁻¹' D) (moll d) := by
        ext w
        by_cases h : y - ε • Qk w ∈ D
        · simp [Set.indicator_of_mem, h]
        · simp [Set.indicator_of_notMem, h]
      rw [heq]
      have hopen : IsOpen ((fun w : Rn (d + 1) => y - ε • Qk w) ⁻¹' D) :=
        hD.preimage (continuous_const.sub ((continuous_const_smul ε).comp Qk.continuous))
      exact (integrable_moll d).indicator hopen.measurableSet
    have hint2 : Integrable (fun w : Rn (d + 1) => moll d w - Set.indicator U (moll d) w) volume :=
      (integrable_moll d).sub ((integrable_moll d).indicator hUopen.measurableSet)
    calc ∫ w : Rn (d + 1), Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Qk w) * moll d w
        ≤ ∫ w : Rn (d + 1), (moll d w - Set.indicator U (moll d) w) :=
          integral_mono hint1 hint2 hpoint
      _ = (∫ w : Rn (d + 1), moll d w) -
          ∫ w : Rn (d + 1), Set.indicator U (moll d) w :=
          integral_sub (integrable_moll d) ((integrable_moll d).indicator hUopen.measurableSet)
      _ = 1 - coneMass d C.L := by rw [integral_moll]; rfl
  · push Not at hnear
    have hdisj := ball_disjoint_of_notMem_of_disjoint_frontier hD hε hyD hnear
    rw [mollInd_eq_zero_of_ball_disjoint d hε hdisj]
    linarith [coneMass_le_one d C.L]

/-- The smooth inner approximating open set `Ω_ε = { y | c_L < u_ε(y) }`. -/
def approxDomain {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (ε : ℝ) :
    Set (Rn (d + 1)) :=
  { y | cLevel d C.L < mollInd d D ε y }

lemma isOpen_approxDomain {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    {ε : ℝ} (hε : 0 < ε) : IsOpen (approxDomain C ε) :=
  isOpen_lt continuous_const (contDiff_mollInd d hD hε).continuous

lemma closure_approxDomain_subset {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    {ε : ℝ} (hε : 0 < ε) (hεδ : ε < C.δ₀) : closure (approxDomain C ε) ⊆ D := by
  have hcl : closure (approxDomain C ε) ⊆ { y | cLevel d C.L ≤ mollInd d D ε y } :=
    closure_minimal (fun y (hy : cLevel d C.L < mollInd d D ε y) => le_of_lt hy)
      (isClosed_le continuous_const (contDiff_mollInd d hD hε).continuous)
  intro y hy
  by_contra hyD
  have h1 : cLevel d C.L ≤ mollInd d D ε y := hcl hy
  have h2 : mollInd d D ε y ≤ 1 - coneMass d C.L := mollInd_le_on_compl hD C hε hεδ hyD
  linarith [one_sub_coneMass_lt_cLevel d C.L]

lemma frontier_approxDomain_near_frontier {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) {ε : ℝ} (hε : 0 < ε) (hεδ : ε < C.δ₀)
    {P : Rn (d + 1)} (hP : P ∈ frontier (approxDomain C ε)) :
    mollInd d D ε P = cLevel d C.L ∧ ∃ Q ∈ frontier D, dist P Q < ε := by
  have hcont := (contDiff_mollInd d hD hε).continuous
  have hle : cLevel d C.L ≤ mollInd d D ε P :=
    (closure_minimal (fun y (hy : cLevel d C.L < mollInd d D ε y) => le_of_lt hy)
      (isClosed_le continuous_const hcont)) hP.1
  have hge : mollInd d D ε P ≤ cLevel d C.L := by
    have hnot : P ∉ approxDomain C ε := by
      have := hP.2
      rwa [(isOpen_approxDomain hD C hε).interior_eq] at this
    exact le_of_not_gt hnot
  have heq : mollInd d D ε P = cLevel d C.L := le_antisymm hge hle
  refine ⟨heq, ?_⟩
  by_contra hfar
  push Not at hfar
  have hPD : P ∈ D := closure_approxDomain_subset hD C hε hεδ hP.1
  have hball_sub : Metric.ball P ε ⊆ D := by
    intro z hzB
    by_contra hzD
    obtain ⟨Q, hQB, hQfr⟩ := isPreconnected_inter_frontier_nonempty
      (convex_ball P ε).isPreconnected hD ⟨P, Metric.mem_ball_self hε, hPD⟩ ⟨z, hzB, hzD⟩
    have h1 : dist Q P < ε := Metric.mem_ball.mp hQB
    rw [dist_comm] at h1
    linarith [hfar Q hQfr]
  have h1 : mollInd d D ε P = 1 := mollInd_eq_one_of_ball_subset d hε hball_sub
  linarith [cLevel_lt_one d C.L]

/-! ### Section 3: Chart representation `chartMoll`, derivatives, and smooth graphs `φApprox` -/

/-- One-dimensional cumulative integral `H(w', u) = ∫_{-∞}^u η(w', t) dt`. -/
noncomputable def mollCum (d : ℕ) (w' : Rn d) (u : ℝ) : ℝ :=
  ∫ t in Set.Iio u, moll d (mkPoint d w' t)

lemma moll_mkPoint_zero_of_one_le_norm (d : ℕ) {w' : Rn d} {t : ℝ}
    (h : 1 ≤ ‖w'‖ ∨ 1 ≤ |t|) : moll d (mkPoint d w' t) = 0 := by
  apply moll_zero_of_one_le
  have hsq : 1 ≤ ‖mkPoint d w' t‖ ^ 2 := by
    rw [norm_mkPoint_sq]
    rcases h with h1 | h2
    · nlinarith [sq_nonneg t, norm_nonneg w']
    · have : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      nlinarith [sq_nonneg ‖w'‖]
  nlinarith [norm_nonneg (mkPoint d w' t)]

lemma mollCum_zero_of_one_le_norm (d : ℕ) {w' : Rn d} (hw' : 1 ≤ ‖w'‖) (u : ℝ) :
    mollCum d w' u = 0 := by
  unfold mollCum
  have h0 : (fun t : ℝ => moll d (mkPoint d w' t)) = fun _ => (0 : ℝ) := by
    ext t; exact moll_mkPoint_zero_of_one_le_norm d (Or.inl hw')
  rw [h0, integral_zero]

lemma mollCum_zero_of_le_neg_one (d : ℕ) (w' : Rn d) {u : ℝ} (hu : u ≤ -1) :
    mollCum d w' u = 0 := by
  unfold mollCum
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  apply moll_mkPoint_zero_of_one_le_norm d (Or.inr ?_)
  have ht' : t < u := ht
  rw [abs_of_neg (by linarith)]
  linarith

lemma mollCum_eq_intervalIntegral (d : ℕ) (w' : Rn d) {u : ℝ} (hu : -2 ≤ u) :
    mollCum d w' u = ∫ t in (-2 : ℝ)..u, moll d (mkPoint d w' t) := by
  unfold mollCum
  rw [intervalIntegral.integral_of_le hu, setIntegral_congr_set Iio_ae_eq_Iic]
  have hsplit : Set.Iic u = Set.Iic (-2 : ℝ) ∪ Set.Ioc (-2 : ℝ) u := by
    ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h
      by_cases h2 : t ≤ -2
      · exact Or.inl h2
      · push Not at h2; exact Or.inr ⟨h2, h⟩
    · rintro (h | ⟨_, h⟩)
      · linarith
      · exact h
  have hdisj : Disjoint (Set.Iic (-2 : ℝ)) (Set.Ioc (-2 : ℝ) u) := by
    rw [Set.disjoint_left]; intro t h1 h2
    have h1' : t ≤ -2 := h1
    have h2' : -2 < t := h2.1
    linarith
  have hint_t : Integrable (fun t : ℝ => moll d (mkPoint d w' t)) volume := by
    have hcont : Continuous (fun t : ℝ => moll d (mkPoint d w' t)) :=
      (contDiff_moll d).continuous.comp ((continuous_mkPoint d).comp (continuous_const.prodMk continuous_id))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro t ht
    rw [Set.mem_Icc]
    by_contra hnot
    apply ht
    apply moll_mkPoint_zero_of_one_le_norm d (Or.inr ?_)
    by_cases h1 : t < -1
    · rw [abs_of_neg (by linarith)]; linarith
    · push Not at h1
      have h2 : 1 < t := by
        by_contra hle; push Not at hle; exact hnot ⟨h1, hle⟩
      rw [abs_of_pos (by linarith)]; linarith
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint_t.integrableOn hint_t.integrableOn]
  have hz : ∫ t in Set.Iic (-2 : ℝ), moll d (mkPoint d w' t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    apply moll_mkPoint_zero_of_one_le_norm d (Or.inr ?_)
    have ht' : t ≤ -2 := ht
    rw [abs_of_neg (by linarith)]; linarith
  rw [hz, zero_add]

lemma hasDerivAt_mollCum (d : ℕ) (w' : Rn d) (u : ℝ) :
    HasDerivAt (mollCum d w') (moll d (mkPoint d w' u)) u := by
  by_cases hu : -2 < u
  · have hev : mollCum d w' =ᶠ[𝓝 u] fun v => ∫ t in (-2 : ℝ)..v, moll d (mkPoint d w' t) := by
      filter_upwards [eventually_gt_nhds hu] with v hv
      exact mollCum_eq_intervalIntegral d w' hv.le
    have hcont : Continuous (fun t : ℝ => moll d (mkPoint d w' t)) :=
      (contDiff_moll d).continuous.comp ((continuous_mkPoint d).comp (continuous_const.prodMk continuous_id))
    exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt).congr_of_eventuallyEq hev
  · push Not at hu
    have hev : mollCum d w' =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds (show u < -1 by linarith)] with v hv
      exact mollCum_zero_of_le_neg_one d w' hv.le
    have hz : moll d (mkPoint d w' u) = 0 := by
      apply moll_mkPoint_zero_of_one_le_norm d (Or.inr ?_)
      rw [abs_of_neg (by linarith)]; linarith
    rw [hz]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

/-- Upper bound `M_η = sup_w η(w) > 0`. -/
noncomputable def mollMax (d : ℕ) : ℝ :=
  ⨆ w : Rn (d + 1), moll d w

lemma moll_le_mollMax (d : ℕ) (w : Rn (d + 1)) : moll d w ≤ mollMax d := by
  obtain ⟨M, hM⟩ := (contDiff_moll d).continuous.bounded_above_of_compact_support (hasCompactSupport_moll d)
  refine le_ciSup ⟨M, fun y hy => ?_⟩ w
  rcases hy with ⟨u, rfl⟩
  have h1 := hM u
  rwa [Real.norm_of_nonneg (moll_nonneg d u)] at h1

lemma mollMax_pos (d : ℕ) : 0 < mollMax d :=
  lt_of_lt_of_le ((moll_pos_iff d 0).mpr (by simp)) (moll_le_mollMax d 0)

lemma lipschitzWith_mollCum (d : ℕ) (w' : Rn d) :
    LipschitzWith (Real.toNNReal (mollMax d)) (mollCum d w') := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun u => (hasDerivAt_mollCum d w' u).differentiableAt) fun u => ?_
  rw [(hasDerivAt_mollCum d w' u).deriv]
  change ‖moll d (mkPoint d w' u)‖ ≤ (Real.toNNReal (mollMax d) : ℝ)
  rw [Real.norm_of_nonneg (moll_nonneg d _), Real.coe_toNNReal _ (mollMax_pos d).le]
  exact moll_le_mollMax d _

lemma mollCum_nonneg (d : ℕ) (w' : Rn d) (u : ℝ) : 0 ≤ mollCum d w' u :=
  setIntegral_nonneg measurableSet_Iio fun _ _ => moll_nonneg d _

lemma mollCum_le_two_mul_mollMax (d : ℕ) (w' : Rn d) (u : ℝ) :
    mollCum d w' u ≤ 2 * mollMax d := by
  unfold mollCum
  have hsub : ∫ t in Set.Iio u, moll d (mkPoint d w' t) =
      ∫ t in Set.Iio u ∩ Set.Icc (-1 : ℝ) 1, moll d (mkPoint d w' t) := by
    rw [← integral_indicator measurableSet_Iio,
        ← integral_indicator (measurableSet_Iio.inter measurableSet_Icc)]
    congr 1; ext t
    by_cases ht1 : t ∈ Set.Iio u
    · by_cases ht2 : t ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem ht1,
          Set.indicator_of_mem (show t ∈ Set.Iio u ∩ Set.Icc (-1 : ℝ) 1 from ⟨ht1, ht2⟩)]
      · rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem (fun h => ht2 h.2)]
        apply moll_mkPoint_zero_of_one_le_norm d (Or.inr ?_)
        by_cases h1 : t < -1
        · rw [abs_of_neg (by linarith)]; linarith
        · push Not at h1
          have h2 : 1 < t := by by_contra hle; push Not at hle; exact ht2 ⟨h1, hle⟩
          rw [abs_of_pos (by linarith)]; linarith
    · rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem (fun h => ht1 h.1)]
  rw [hsub]
  have hint_icc : IntegrableOn (fun t : ℝ => moll d (mkPoint d w' t)) (Set.Icc (-1 : ℝ) 1) volume :=
    ((contDiff_moll d).continuous.comp
      ((continuous_mkPoint d).comp (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc
  have hle1 : ∫ t in Set.Iio u ∩ Set.Icc (-1 : ℝ) 1, moll d (mkPoint d w' t) ≤
      ∫ t in Set.Icc (-1 : ℝ) 1, moll d (mkPoint d w' t) :=
    setIntegral_mono_set hint_icc (Filter.Eventually.of_forall fun t => moll_nonneg d _)
      (Filter.Eventually.of_forall Set.inter_subset_right)
  have hle2 : ∫ t in Set.Icc (-1 : ℝ) 1, moll d (mkPoint d w' t) ≤
      ∫ _ in Set.Icc (-1 : ℝ) 1, mollMax d :=
    setIntegral_mono_on hint_icc (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      (fun t _ => moll_le_mollMax d _)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, ENNReal.toReal_ofReal (by norm_num)] at hle2
  linarith

lemma continuous_mollCum (d : ℕ) : Continuous (fun p : Rn d × ℝ => mollCum d p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hcont_w : Continuous (fun w' : Rn d => mollCum d w' p₀.2) := by
    refine continuous_of_dominated
      (bound := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => mollMax d)) ?_ ?_ ?_ ?_
    · intro w'
      exact ((contDiff_moll d).continuous.comp
        ((continuous_mkPoint d).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · intro w'
      filter_upwards with t
      rw [Real.norm_of_nonneg (moll_nonneg d _)]
      by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem ht]; exact moll_le_mollMax d _
      · rw [Set.indicator_of_notMem ht]
        have hz : moll d (mkPoint d w' t) = 0 := by
          apply moll_mkPoint_zero_of_one_le_norm d (Or.inr ?_)
          by_cases h1 : t < -1
          · rw [abs_of_neg (by linarith)]; linarith
          · push Not at h1
            have h2 : 1 < t := by by_contra hle; push Not at hle; exact ht ⟨h1, hle⟩
            rw [abs_of_pos (by linarith)]; linarith
        rw [hz]
    · exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).restrict
    · filter_upwards with t
      exact (contDiff_moll d).continuous.comp
        ((continuous_mkPoint d).comp (continuous_id.prodMk continuous_const))
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont_w.continuousAt (ε / 2) (by positivity)
  have hmpos : 0 < mollMax d + 1 := by linarith [mollMax_pos d]
  set δ := min δ₁ (ε / (2 * (mollMax d + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have hp1 : dist p.1 p₀.1 < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_left _ _))
  have hp2 : dist p.2 p₀.2 < ε / (2 * (mollMax d + 1)) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_right _ _))
  have h1 : dist (mollCum d p.1 p.2) (mollCum d p.1 p₀.2) ≤ mollMax d * dist p.2 p₀.2 := by
    have h := (lipschitzWith_mollCum d p.1).dist_le_mul p.2 p₀.2
    rwa [Real.coe_toNNReal _ (mollMax_pos d).le] at h
  have h2 : dist (mollCum d p.1 p₀.2) (mollCum d p₀.1 p₀.2) < ε / 2 := hball₁ hp1
  have h3 : mollMax d * dist p.2 p₀.2 < ε / 2 := by
    calc mollMax d * dist p.2 p₀.2
        ≤ (mollMax d + 1) * dist p.2 p₀.2 := by nlinarith [dist_nonneg (x := p.2) (y := p₀.2)]
      _ < (mollMax d + 1) * (ε / (2 * (mollMax d + 1))) :=
          mul_lt_mul_of_pos_left hp2 hmpos
      _ = ε / 2 := by field_simp [hmpos.ne']
  calc dist (mollCum d p.1 p.2) (mollCum d p₀.1 p₀.2)
      ≤ dist (mollCum d p.1 p.2) (mollCum d p.1 p₀.2) +
          dist (mollCum d p.1 p₀.2) (mollCum d p₀.1 p₀.2) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Chart-coordinate representation `g_ε(x, s) = u_ε(Z.A⁻¹(x, s))`. -/
noncomputable def chartMoll {d : ℕ} (Z : CoordCylinder d) (D : Set (Rn (d + 1))) (ε : ℝ)
    (x : Rn d) (s : ℝ) : ℝ :=
  mollInd d D ε (Z.A.symm (mkPoint d x s))

lemma contDiff_chartMoll {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (Z : CoordCylinder d)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Rn d × ℝ => chartMoll Z D ε p.1 p.2) := by
  have hAeq : (fun y : Rn (d + 1) => Z.A.symm y) =
      fun y => Z.A.symm.linearIsometryEquiv y + Z.A.symm 0 := by
    funext y
    have h := Z.A.symm.map_vadd (0 : Rn (d + 1)) y
    rw [vadd_eq_add, add_zero] at h
    rw [h, vadd_eq_add]
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun y : Rn (d + 1) => Z.A.symm y) := by
    rw [hAeq]
    exact Z.A.symm.linearIsometryEquiv.toContinuousLinearEquiv.contDiff.add contDiff_const
  exact (contDiff_mollInd d hD hε).comp (hA.comp (mkPointCLM d).contDiff)

/-- Fubini representation of `chartMoll` in terms of `mollCum` when `ball (Z.A⁻¹(x, s)) ε ⊆ Z.set`. -/
lemma chartMoll_eq_integral {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    {Z : CoordCylinder d} {φ : Rn d → ℝ} (hchart : IsLipschitzChart D Z φ)
    {ε : ℝ} (hε : 0 < ε) {x : Rn d} {s : ℝ}
    (hball : Metric.ball (Z.A.symm (mkPoint d x s)) ε ⊆ Z.set) :
    chartMoll Z D ε x s =
      ∫ w' : Rn d, mollCum d w' ((s - φ (x - ε • w')) / ε) := by
  set y := Z.A.symm (mkPoint d x s)
  set Q : Rn (d + 1) ≃ₗᵢ[ℝ] Rn (d + 1) := Z.A.linearIsometryEquiv.symm
  have hmpQ : MeasurePreserving Q.toHomeomorph.toMeasurableEquiv volume volume := Q.measurePreserving
  have hstep1 : chartMoll Z D ε x s =
      ∫ w : Rn (d + 1), Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Q w) * moll d w := by
    unfold chartMoll mollInd
    rw [← hmpQ.integral_comp' (g := fun u => Set.indicator D (fun _ => (1 : ℝ)) (y - ε • u) * moll d u)]
    congr 1; ext w
    exact congrArg _ (moll_map_linearIsometryEquiv d Q w)
  have hintegrand : ∀ w : Rn (d + 1),
      Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Q w) * moll d w =
      Set.indicator {u : Rn (d + 1) | projLast d u < (s - φ (x - ε • projBase d u)) / ε} (moll d) w := by
    intro w
    by_cases hw1 : ‖w‖ < 1
    · have hzB : y - ε • Q w ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hε.le, Q.norm_map]
        nlinarith
      have hzZ : y - ε • Q w ∈ Z.set := hball hzB
      have hAz : Z.A (y - ε • Q w) = mkPoint d x s - ε • w := by
        have h1 : y - ε • Q w = (-(ε • Q w)) +ᵥ y := by simp [vadd_eq_add, sub_eq_add_neg, add_comm]
        rw [h1, AffineIsometryEquiv.map_vadd]
        simp [y, Q, vadd_eq_add, sub_eq_add_neg, add_comm]
      have hmem_iff : y - ε • Q w ∈ D ↔ projLast d w < (s - φ (x - ε • projBase d w)) / ε := by
        rw [hchart.2.2 _ hzZ, hAz, projBase_sub, projBase_smul, projLast_sub, projLast_smul,
          projBase_mkPoint, projLast_mkPoint, lt_div_iff₀ hε]
        constructor <;> intro h <;> linarith
      by_cases hmem : y - ε • Q w ∈ D
      · have hmem' : w ∈ {u : Rn (d + 1) | projLast d u < (s - φ (x - ε • projBase d u)) / ε} :=
          hmem_iff.mp hmem
        rw [Set.indicator_of_mem hmem, one_mul, Set.indicator_of_mem hmem']
      · have hmem' : w ∉ {u : Rn (d + 1) | projLast d u < (s - φ (x - ε • projBase d u)) / ε} :=
          fun h => hmem (hmem_iff.mpr h)
        rw [Set.indicator_of_notMem hmem, zero_mul, Set.indicator_of_notMem hmem']
    · push Not at hw1
      have hz : moll d w = 0 := moll_zero_of_one_le d hw1
      rw [hz, mul_zero]
      by_cases hmem' : w ∈ {u : Rn (d + 1) | projLast d u < (s - φ (x - ε • projBase d u)) / ε}
      · rw [Set.indicator_of_mem hmem', hz]
      · rw [Set.indicator_of_notMem hmem']
  rw [hstep1]
  have hint_prod : Integrable (fun p : Rn d × ℝ =>
      Set.indicator (Set.Iio ((s - φ (x - ε • p.1)) / ε)) (fun t => moll d (mkPoint d p.1 t)) p.2)
      (volume.prod volume) := by
    have hmp := (volume_preserving_splitMeasurableEquiv d).symm
    have hint_orig : Integrable (fun w : Rn (d + 1) =>
        Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Q w) * moll d w) volume := by
      have heq : (fun w : Rn (d + 1) => Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Q w) * moll d w) =
          Set.indicator ((fun w : Rn (d + 1) => y - ε • Q w) ⁻¹' D) (moll d) := by
        ext w; by_cases h : y - ε • Q w ∈ D <;> simp [h]
      rw [heq]
      have hopen : IsOpen ((fun w : Rn (d + 1) => y - ε • Q w) ⁻¹' D) :=
        hD.preimage (continuous_const.sub ((continuous_const_smul ε).comp Q.continuous))
      exact (integrable_moll d).indicator hopen.measurableSet
    have hint_ind : Integrable (fun w : Rn (d + 1) =>
        Set.indicator {u : Rn (d + 1) | projLast d u < (s - φ (x - ε • projBase d u)) / ε} (moll d) w)
        volume := hint_orig.congr (Filter.Eventually.of_forall hintegrand)
    have hcomp := hmp.integrable_comp_of_integrable hint_ind
    refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
    change Set.indicator {u : Rn (d + 1) | projLast d u < (s - φ (x - ε • projBase d u)) / ε}
      (moll d) (mkPoint d p.1 p.2) = _
    by_cases hp : p.2 < (s - φ (x - ε • p.1)) / ε
    · have hp' : mkPoint d p.1 p.2 ∈
          {u : Rn (d + 1) | projLast d u < (s - φ (x - ε • projBase d u)) / ε} := by
        simpa [projBase_mkPoint, projLast_mkPoint] using hp
      dsimp only
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem (show p.2 ∈ Set.Iio _ from hp)]
    · have hp' : mkPoint d p.1 p.2 ∉
          {u : Rn (d + 1) | projLast d u < (s - φ (x - ε • projBase d u)) / ε} := by
        simpa [projBase_mkPoint, projLast_mkPoint] using hp
      dsimp only
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem (show p.2 ∉ Set.Iio _ from hp)]
  have hmp := (volume_preserving_splitMeasurableEquiv d).symm
  rw [← hmp.integral_comp' (g := fun w => Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Q w) * moll d w)]
  have heq_f : (fun p : Rn d × ℝ =>
      Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Q ((splitMeasurableEquiv d).symm p)) *
        moll d ((splitMeasurableEquiv d).symm p)) =
      fun p => Set.indicator (Set.Iio ((s - φ (x - ε • p.1)) / ε))
        (fun t => moll d (mkPoint d p.1 t)) p.2 := by
    ext p
    change Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Q (mkPoint d p.1 p.2)) *
        moll d (mkPoint d p.1 p.2) = _
    rw [hintegrand]
    by_cases hp : p.2 < (s - φ (x - ε • p.1)) / ε
    · have hp' : mkPoint d p.1 p.2 ∈
          {u : Rn (d + 1) | projLast d u < (s - φ (x - ε • projBase d u)) / ε} := by
        simpa [projBase_mkPoint, projLast_mkPoint] using hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem (show p.2 ∈ Set.Iio _ from hp)]
    · have hp' : mkPoint d p.1 p.2 ∉
          {u : Rn (d + 1) | projLast d u < (s - φ (x - ε • projBase d u)) / ε} := by
        simpa [projBase_mkPoint, projLast_mkPoint] using hp
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem (show p.2 ∉ Set.Iio _ from hp)]
  rw [heq_f, integral_prod _ hint_prod]
  congr 1; ext w'
  dsimp only
  exact integral_indicator measurableSet_Iio

/-- Vertical derivative `∂_s (chartMoll Z D ε x s)` as an integral of `moll` over the graph. -/
lemma hasDerivAt_chartMoll_s {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    {Z : CoordCylinder d} {φ : Rn d → ℝ} (hchart : IsLipschitzChart D Z φ)
    {ε : ℝ} (hε : 0 < ε) {x : Rn d} {s₀ : ℝ}
    (hball : ∃ δ > 0, ∀ s ∈ Metric.ball s₀ δ, Metric.ball (Z.A.symm (mkPoint d x s)) ε ⊆ Z.set) :
    HasDerivAt (fun s => chartMoll Z D ε x s)
      (ε⁻¹ * ∫ w' : Rn d, moll d (mkPoint d w' ((s₀ - φ (x - ε • w')) / ε))) s₀ := by
  obtain ⟨δ, hδ, hball_s⟩ := hball
  have hev : (fun s => chartMoll Z D ε x s) =ᶠ[𝓝 s₀]
      fun s => ∫ w' : Rn d, mollCum d w' ((s - φ (x - ε • w')) / ε) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    exact chartMoll_eq_integral hD hchart hε (hball_s s hs)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  let F : ℝ → Rn d → ℝ := fun s w' => mollCum d w' ((s - φ (x - ε • w')) / ε)
  let F' : ℝ → Rn d → ℝ := fun s w' => ε⁻¹ * moll d (mkPoint d w' ((s - φ (x - ε • w')) / ε))
  let bound : Rn d → ℝ := Set.indicator (Metric.closedBall (0 : Rn d) 1) (fun _ => ε⁻¹ * mollMax d)
  have hcont_φ : ContinuousOn (fun w' : Rn d => φ (x - ε • w')) (Metric.ball 0 1) := by
    have hsub : Set.MapsTo (fun w' : Rn d => x - ε • w') (Metric.ball 0 1) (Metric.ball 0 Z.r) := by
      intro w' hw'
      have hwB : Z.A.symm (mkPoint d (x - ε • w') s₀) ∈ Metric.ball (Z.A.symm (mkPoint d x s₀)) ε := by
        rw [Metric.mem_ball, Z.A.symm.dist_map, dist_eq_norm, ← mkPoint_sub, sub_self,
          sub_sub_cancel_left, norm_mkPoint]
        simp only [norm_neg, norm_smul, Real.norm_of_nonneg hε.le, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (mul_nonneg hε.le (norm_nonneg w'))]
        have : ‖w'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        have hmul := mul_lt_mul_of_pos_left this hε
        linarith
      have hmemZ := hball_s s₀ (Metric.mem_ball_self hδ) hwB
      exact (mem_coordCylinder_mkPoint Z _ _).mp hmemZ |>.1
    exact hchart.1.choose_spec.continuousOn.comp
      (continuous_const.sub (continuous_const_smul ε)).continuousOn hsub
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume := by
    filter_upwards with s
    have heqF : F s = Set.indicator (Metric.ball (0 : Rn d) 1) (F s) := by
      ext w'
      by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
      · rw [Set.indicator_of_mem hw']
      · rw [Set.indicator_of_notMem hw']
        have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        exact mollCum_zero_of_one_le_norm d hge _
    rw [heqF]
    have hcontF : ContinuousOn (F s) (Metric.ball 0 1) :=
      (continuous_mollCum d).continuousOn.comp
        (continuousOn_id.prodMk ((continuousOn_const.sub hcont_φ).div_const ε))
        (fun _ _ => Set.mem_univ _)
    exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (hcontF.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
  have hF_int : Integrable (F s₀) volume := by
    have hbound_int : Integrable (Set.indicator (Metric.closedBall (0 : Rn d) 1) (fun _ => 2 * mollMax d)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    refine hbound_int.mono' (hF_meas.self_of_nhds) (Filter.Eventually.of_forall fun w' => ?_)
    by_cases hw' : ‖w'‖ ≤ 1
    · rw [Set.indicator_of_mem (by simpa [Metric.mem_closedBall, dist_zero_right] using hw'),
        Real.norm_of_nonneg (mollCum_nonneg d w' _)]
      exact mollCum_le_two_mul_mollMax d w' _
    · push Not at hw'
      rw [Set.indicator_of_notMem (by simpa [Metric.mem_closedBall, dist_zero_right] using hw'),
        show F s₀ w' = 0 from mollCum_zero_of_one_le_norm d hw'.le _, norm_zero]
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume := by
    have heq : F' s₀ = Set.indicator (Metric.ball (0 : Rn d) 1) (F' s₀) := by
      ext w'
      by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
      · rw [Set.indicator_of_mem hw']
      · rw [Set.indicator_of_notMem hw']
        have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        simp [F', moll_mkPoint_zero_of_one_le_norm d (Or.inl hge)]
    rw [heq]
    have hcontF' : ContinuousOn (F' s₀) (Metric.ball 0 1) :=
      continuousOn_const.mul ((contDiff_moll d).continuous.continuousOn.comp
        ((continuous_mkPoint d).continuousOn.comp
          (continuousOn_id.prodMk ((continuousOn_const.sub hcont_φ).div_const ε))
          (fun _ _ => Set.mem_univ _))
        (fun _ _ => Set.mem_univ _))
    exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (hcontF'.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have hderiv_all : ∀ᵐ w' ∂volume, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun s => F s w') (F' s w') s := by
    filter_upwards with w' s _
    have hlin : HasDerivAt (fun t => (t - φ (x - ε • w')) / ε) ε⁻¹ s := by
      simpa [one_div] using ((hasDerivAt_id s).sub_const (φ (x - ε • w'))).div_const ε
    have hcomp := (hasDerivAt_mollCum d w' ((s - φ (x - ε • w')) / ε)).comp s hlin
    rw [mul_comm] at hcomp
    exact hcomp
  have hbound_all : ∀ᵐ w' ∂volume, ∀ s ∈ Metric.ball s₀ δ, ‖F' s w'‖ ≤ bound w' := by
    filter_upwards with w' s _
    dsimp only [bound]
    by_cases hw' : ‖w'‖ ≤ 1
    · rw [Set.indicator_of_mem (show w' ∈ Metric.closedBall 0 1 by
          simpa [Metric.mem_closedBall, dist_zero_right] using hw'),
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (moll_nonneg d _))]
      exact mul_le_mul_of_nonneg_left (moll_le_mollMax d _) (inv_nonneg.mpr hε.le)
    · push Not at hw'
      rw [Set.indicator_of_notMem (show w' ∉ Metric.closedBall 0 1 by
          simpa [Metric.mem_closedBall, dist_zero_right] using hw')]
      simp [F', moll_mkPoint_zero_of_one_le_norm d (Or.inl hw'.le)]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    hF_meas hF_int hF'_meas hbound_all hbound_int hderiv_all).2
  have hmul : ∫ w' : Rn d, F' s₀ w' =
      ε⁻¹ * ∫ w' : Rn d, moll d (mkPoint d w' ((s₀ - φ (x - ε • w')) / ε)) :=
    integral_const_mul _ _
  rwa [hmul] at hres

/-- Horizontal Fréchet derivative `D_x (chartMoll Z D ε · s)` at `x₀` via Rademacher +
differentiation under the integral sign. -/
lemma hasFDerivAt_chartMoll_x {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    {Z : CoordCylinder d} {φ : Rn d → ℝ} {L : ℝ≥0} (hchart : IsLipschitzChart D Z φ)
    (hLip : LipschitzOnWith L φ (Metric.ball 0 Z.r))
    {ε : ℝ} (hε : 0 < ε) {x₀ : Rn d} {s : ℝ}
    (hball : ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ, Metric.ball (Z.A.symm (mkPoint d x s)) ε ⊆ Z.set) :
    HasFDerivAt (fun x => chartMoll Z D ε x s)
      (-(ε⁻¹) • ∫ w' : Rn d,
        moll d (mkPoint d w' ((s - φ (x₀ - ε • w')) / ε)) • fderiv ℝ φ (x₀ - ε • w')) x₀ := by
  obtain ⟨δ, hδ, hball_x⟩ := hball
  have hev : (fun x => chartMoll Z D ε x s) =ᶠ[𝓝 x₀]
      fun x => ∫ w' : Rn d, mollCum d w' ((s - φ (x - ε • w')) / ε) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    exact chartMoll_eq_integral hD hchart hε (hball_x x hx)
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  let F : Rn d → Rn d → ℝ := fun x w' => mollCum d w' ((s - φ (x - ε • w')) / ε)
  let F' : Rn d → Rn d →L[ℝ] ℝ := fun w' =>
    (-(ε⁻¹ * moll d (mkPoint d w' ((s - φ (x₀ - ε • w')) / ε)))) • fderiv ℝ φ (x₀ - ε • w')
  let bound : Rn d → ℝ := Set.indicator (Metric.closedBall (0 : Rn d) 1)
    (fun _ => mollMax d * (L : ℝ) / ε)
  have hmaps : ∀ x ∈ Metric.ball x₀ δ, ∀ w' ∈ Metric.ball (0 : Rn d) 1,
      x - ε • w' ∈ Metric.ball (0 : Rn d) Z.r := by
    intro x hx w' hw'
    have hwB : Z.A.symm (mkPoint d (x - ε • w') s) ∈ Metric.ball (Z.A.symm (mkPoint d x s)) ε := by
      rw [Metric.mem_ball, Z.A.symm.dist_map, dist_eq_norm, ← mkPoint_sub, sub_self,
        sub_sub_cancel_left, norm_mkPoint]
      simp only [norm_neg, norm_smul, Real.norm_of_nonneg hε.le, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (mul_nonneg hε.le (norm_nonneg w'))]
      have : ‖w'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw'
      nlinarith
    exact (mem_coordCylinder_mkPoint Z _ _).mp (hball_x x hx hwB) |>.1
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume := by
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    have heqF : F x = Set.indicator (Metric.ball (0 : Rn d) 1) (F x) := by
      ext w'
      by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
      · rw [Set.indicator_of_mem hw']
      · rw [Set.indicator_of_notMem hw']
        have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        exact mollCum_zero_of_one_le_norm d hge _
    rw [heqF]
    have hcont_φ : ContinuousOn (fun w' : Rn d => φ (x - ε • w')) (Metric.ball 0 1) :=
      hLip.continuousOn.comp (continuous_const.sub (continuous_const_smul ε)).continuousOn
        (fun w' hw' => hmaps x hx w' hw')
    have hcontF : ContinuousOn (F x) (Metric.ball 0 1) :=
      (continuous_mollCum d).continuousOn.comp
        (continuousOn_id.prodMk ((continuousOn_const.sub hcont_φ).div_const ε))
        (fun _ _ => Set.mem_univ _)
    exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (hcontF.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
  have hF_int : Integrable (F x₀) volume := by
    have hbound_int : Integrable (Set.indicator (Metric.closedBall (0 : Rn d) 1) (fun _ => 2 * mollMax d)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    refine hbound_int.mono' (hF_meas.self_of_nhds) (Filter.Eventually.of_forall fun w' => ?_)
    by_cases hw' : ‖w'‖ ≤ 1
    · rw [Set.indicator_of_mem (by simpa [Metric.mem_closedBall, dist_zero_right] using hw'),
        Real.norm_of_nonneg (mollCum_nonneg d w' _)]
      exact mollCum_le_two_mul_mollMax d w' _
    · push Not at hw'
      rw [Set.indicator_of_notMem (by simpa [Metric.mem_closedBall, dist_zero_right] using hw'),
        show F x₀ w' = 0 from mollCum_zero_of_one_le_norm d hw'.le _, norm_zero]
  have hF'_meas : AEStronglyMeasurable F' volume := by
    have hmeas_fd : Measurable (fun w' : Rn d => fderiv ℝ φ (x₀ - ε • w')) :=
      (measurable_fderiv ℝ (f := φ)).comp (continuous_const.sub (continuous_const_smul ε)).measurable
    have hcont_φ0 : ContinuousOn (fun w' : Rn d => φ (x₀ - ε • w')) (Metric.ball 0 1) :=
      hLip.continuousOn.comp (continuous_const.sub (continuous_const_smul ε)).continuousOn
        (fun w' hw' => hmaps x₀ (Metric.mem_ball_self hδ) w' hw')
    have hmeas_sc : AEStronglyMeasurable (fun w' : Rn d =>
        -(ε⁻¹ * moll d (mkPoint d w' ((s - φ (x₀ - ε • w')) / ε)))) volume := by
      have heq : (fun w' : Rn d => -(ε⁻¹ * moll d (mkPoint d w' ((s - φ (x₀ - ε • w')) / ε)))) =
          Set.indicator (Metric.ball (0 : Rn d) 1)
            (fun w' : Rn d => -(ε⁻¹ * moll d (mkPoint d w' ((s - φ (x₀ - ε • w')) / ε)))) := by
        ext w'
        by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
        · rw [Set.indicator_of_mem hw']
        · rw [Set.indicator_of_notMem hw']
          have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
          simp [moll_mkPoint_zero_of_one_le_norm d (Or.inl hge)]
      rw [heq]
      have hcont_sc : ContinuousOn
          (fun w' : Rn d => -(ε⁻¹ * moll d (mkPoint d w' ((s - φ (x₀ - ε • w')) / ε))))
          (Metric.ball 0 1) :=
        (continuousOn_const.mul ((contDiff_moll d).continuous.continuousOn.comp
          ((continuous_mkPoint d).continuousOn.comp
            (continuousOn_id.prodMk ((continuousOn_const.sub hcont_φ0).div_const ε))
            (fun _ _ => Set.mem_univ _))
          (fun _ _ => Set.mem_univ _))).neg
      exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (hcont_sc.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    exact hmeas_sc.smul hmeas_fd.aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have h_lip : ∀ᵐ w' ∂volume, LipschitzOnWith (Real.nnabs (bound w')) (F · w') (Metric.ball x₀ δ) := by
    filter_upwards with w'
    by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
    · have hw'cl : w' ∈ Metric.closedBall (0 : Rn d) 1 := Metric.ball_subset_closedBall hw'
      have hb_eq : bound w' = mollMax d * (L : ℝ) / ε := Set.indicator_of_mem hw'cl _
      have hb_nn : 0 ≤ mollMax d * (L : ℝ) / ε := by
        have := mollMax_pos d; positivity
      refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ => ?_
      have h1 : dist (F x₁ w') (F x₂ w') ≤ mollMax d * dist ((s - φ (x₁ - ε • w')) / ε) ((s - φ (x₂ - ε • w')) / ε) := by
        have h := (lipschitzWith_mollCum d w').dist_le_mul ((s - φ (x₁ - ε • w')) / ε) ((s - φ (x₂ - ε • w')) / ε)
        rwa [Real.coe_toNNReal _ (mollMax_pos d).le] at h
      have h2 : dist ((s - φ (x₁ - ε • w')) / ε) ((s - φ (x₂ - ε • w')) / ε) =
          dist (φ (x₁ - ε • w')) (φ (x₂ - ε • w')) / ε := by
        rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hε]
        congr 1
        rw [show s - φ (x₁ - ε • w') - (s - φ (x₂ - ε • w')) = -(φ (x₁ - ε • w') - φ (x₂ - ε • w')) by ring,
          abs_neg]
      have h3 : dist (φ (x₁ - ε • w')) (φ (x₂ - ε • w')) ≤ (L : ℝ) * dist x₁ x₂ := by
        have := hLip.dist_le_mul _ (hmaps x₁ hx₁ w' hw') _ (hmaps x₂ hx₂ w' hw')
        simpa [dist_eq_norm, sub_sub_sub_cancel_right] using this
      rw [hb_eq]
      change dist (F x₁ w') (F x₂ w') ≤ |mollMax d * (L : ℝ) / ε| * dist x₁ x₂
      rw [abs_of_nonneg hb_nn]
      calc dist (F x₁ w') (F x₂ w')
          ≤ mollMax d * (dist (φ (x₁ - ε • w')) (φ (x₂ - ε • w')) / ε) := by rw [← h2]; exact h1
        _ ≤ mollMax d * (((L : ℝ) * dist x₁ x₂) / ε) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hε.le) (mollMax_pos d).le
        _ = mollMax d * (L : ℝ) / ε * dist x₁ x₂ := by ring
    · have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
      refine LipschitzOnWith.of_dist_le_mul fun x₁ _ x₂ _ => ?_
      simp [F, mollCum_zero_of_one_le_norm d hge]
      positivity
  -- By Rademacher's theorem, `φ` is differentiable at `x₀ - ε • w'` for a.e. `w' ∈ ball 0 1`
  have hae_diff_z : ∀ᵐ z ∂volume, z ∈ Metric.ball (0 : Rn d) Z.r → DifferentiableAt ℝ φ z := by
    filter_upwards [hLip.ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hzm
    exact hz hzm |>.differentiableAt (Metric.isOpen_ball.mem_nhds hzm)
  have hmp_aff : Measure.QuasiMeasurePreserving (fun w' : Rn d => x₀ - ε • w') volume volume := by
    have h1 : Measure.QuasiMeasurePreserving (fun w' : Rn d => (-ε) • w') volume volume :=
      Measure.quasiMeasurePreserving_smul volume (neg_ne_zero.mpr hε.ne')
    have h2 : Measure.QuasiMeasurePreserving (fun z : Rn d => x₀ + z) volume volume :=
      (MeasureTheory.measurePreserving_add_left volume x₀).quasiMeasurePreserving
    have heq : (fun w' : Rn d => x₀ - ε • w') = (fun z => x₀ + z) ∘ (fun w' => (-ε) • w') := by
      ext w'; simp [sub_eq_add_neg]
    rw [heq]
    exact h2.comp h1
  have h_diff : ∀ᵐ w' ∂volume, HasFDerivAt (F · w') (F' w') x₀ := by
    filter_upwards [hmp_aff.ae hae_diff_z] with w' hw'
    by_cases hball1 : w' ∈ Metric.ball (0 : Rn d) 1
    · have hφd : DifferentiableAt ℝ φ (x₀ - ε • w') :=
        hw' (hmaps x₀ (Metric.mem_ball_self hδ) w' hball1)
      have hsub_d : HasFDerivAt (fun x : Rn d => x - ε • w') (ContinuousLinearMap.id ℝ (Rn d)) x₀ :=
        (hasFDerivAt_id x₀).sub_const (ε • w')
      have hφ_comp : HasFDerivAt (fun x : Rn d => φ (x - ε • w')) (fderiv ℝ φ (x₀ - ε • w')) x₀ := by
        have hc := hφd.hasFDerivAt.comp x₀ hsub_d
        rwa [ContinuousLinearMap.comp_id] at hc
      have harg : HasFDerivAt (fun x : Rn d => (s - φ (x - ε • w')) / ε)
          (-(ε⁻¹) • fderiv ℝ φ (x₀ - ε • w')) x₀ := by
        have h1 := ((hasFDerivAt_const s x₀).sub hφ_comp).const_smul ε⁻¹
        have hfun : (ε⁻¹ • ((fun _ : Rn d => s) - fun x => φ (x - ε • w'))) =
            fun x => (s - φ (x - ε • w')) / ε := by
          funext x; simp [div_eq_inv_mul]
        have hder : ε⁻¹ • ((0 : Rn d →L[ℝ] ℝ) - fderiv ℝ φ (x₀ - ε • w')) =
            (-(ε⁻¹)) • fderiv ℝ φ (x₀ - ε • w') := by
          ext v; simp
        rwa [hfun, hder] at h1
      have htot := (hasDerivAt_mollCum d w' ((s - φ (x₀ - ε • w')) / ε)).comp_hasFDerivAt x₀ harg
      have heq' : moll d (mkPoint d w' ((s - φ (x₀ - ε • w')) / ε)) •
          (-(ε⁻¹) • fderiv ℝ φ (x₀ - ε • w')) = F' w' := by
        dsimp only [F']; ext v; simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]; ring
      rwa [heq'] at htot
    · have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hball1
      have hF0 : (fun x : Rn d => F x w') = fun _ => (0 : ℝ) := by
        ext x; exact mollCum_zero_of_one_le_norm d hge _
      have hF'0 : F' w' = 0 := by
        simp [F', moll_mkPoint_zero_of_one_le_norm d (Or.inl hge)]
      rw [hF0, hF'0]
      exact hasFDerivAt_const (0 : ℝ) x₀
  have hres := (hasFDerivAt_integral_of_dominated_loc_of_lip (Metric.ball_mem_nhds x₀ hδ)
    hF_meas hF_int hF'_meas h_lip hbound_int h_diff).2
  have hpull : ∫ w' : Rn d, F' w' =
      (-(ε⁻¹)) • ∫ w' : Rn d,
        moll d (mkPoint d w' ((s - φ (x₀ - ε • w')) / ε)) • fderiv ℝ φ (x₀ - ε • w') := by
    rw [← integral_smul]
    congr 1; ext w'
    dsimp only [F']
    rw [smul_smul, neg_mul]
  rwa [hpull] at hres

/-! ### Section 3c: Uniform lower bound on `∂_s g_ε`, smooth implicit graphs `φApprox`, and gradient convergence -/

/-- Radius `r₀ ∈ (0, 1)` so that `∫_{B(0, r₀)ᶜ} η(w) dw < coneMass d L / 4`. -/
lemma exists_moll_tail_radius (d : ℕ) (L : ℝ≥0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
      ∫ w : Rn (d + 1), Set.indicator (Metric.ball (0 : Rn (d + 1)) r₀)ᶜ (moll d) w <
        coneMass d L / 4 := by
  have htend : Tendsto (fun n : ℕ =>
      ∫ w : Rn (d + 1), Set.indicator (Metric.ball (0 : Rn (d + 1)) (1 - 1 / ((n : ℝ) + 2)))ᶜ (moll d) w)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Rn (d + 1), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (moll d) ?_ (integrable_moll d) ?_ ?_
    · intro n
      exact ((integrable_moll d).indicator Metric.isOpen_ball.isClosed_compl.measurableSet).aestronglyMeasurable
    · intro n
      filter_upwards with w
      by_cases hw : w ∈ (Metric.ball (0 : Rn (d + 1)) (1 - 1 / ((n : ℝ) + 2)))ᶜ
      · rw [Set.indicator_of_mem hw, Real.norm_of_nonneg (moll_nonneg d w)]
      · rw [Set.indicator_of_notMem hw, norm_zero]; exact moll_nonneg d w
    · filter_upwards with w
      by_cases hw : ‖w‖ < 1
      · refine tendsto_const_nhds.congr' ?_
        have hgap : 0 < 1 - ‖w‖ := sub_pos.mpr hw
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hgap
        filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
        have hlt : 1 / ((n : ℝ) + 2) < 1 - ‖w‖ := by
          have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast (show N + 1 ≤ n + 2 by omega)
          calc 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity) h1
            _ < 1 - ‖w‖ := hN
        have hmem : w ∈ Metric.ball (0 : Rn (d + 1)) (1 - 1 / ((n : ℝ) + 2)) := by
          rw [Metric.mem_ball, dist_zero_right]; linarith
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      · push Not at hw
        have hz : moll d w = 0 := moll_zero_of_one_le d hw
        refine tendsto_const_nhds.congr fun n => ?_
        by_cases hm : w ∈ (Metric.ball (0 : Rn (d + 1)) (1 - 1 / ((n : ℝ) + 2)))ᶜ
        · rw [Set.indicator_of_mem hm, hz]
        · rw [Set.indicator_of_notMem hm]
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 (coneMass d L / 4) (by linarith [coneMass_pos d L]) |>.exists
  refine ⟨1 - 1 / ((N : ℝ) + 2), ?_, ?_, hN⟩
  · have h1 : (1 : ℝ) / ((N : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  · have : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
    linarith

/-- Uniform positive lower bound `c₀ > 0` on the unscaled vertical derivative integral
`∫ w', moll d (mkPoint d w' ((s - φ (x - ε • w')) / ε))` whenever `chartMoll Z D ε x s = cLevel d L`. -/
lemma exists_chartMoll_ds_lower_bound (d : ℕ) (L : ℝ≥0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {D : Set (Rn (d + 1))} (_hD : IsOpen D) {Z : CoordCylinder d} {φ : Rn d → ℝ}
        (_hchart : IsLipschitzChart D Z φ) (_hLip : LipschitzOnWith L φ (Metric.ball 0 Z.r))
        {ε : ℝ} (_hε : 0 < ε) {x : Rn d} {s : ℝ},
        Metric.ball (Z.A.symm (mkPoint d x s)) ε ⊆ Z.set →
        φ x < s →
        chartMoll Z D ε x s = cLevel d L →
        c₀ ≤ ∫ w' : Rn d, moll d (mkPoint d w' ((s - φ (x - ε • w')) / ε)) := by
  obtain ⟨r₀, hr₀0, hr₀1, htail⟩ := exists_moll_tail_radius d L
  set δ : ℝ := (1 - r₀) / (2 * (1 + (L : ℝ)))
  have hδ : 0 < δ := by positivity
  set r₁ : ℝ := (1 + r₀) / 2
  have hr₁ : r₁ < 1 := by dsimp only [r₁]; linarith
  have hr₁0 : 0 ≤ r₁ := by dsimp only [r₁]; linarith
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := (isCompact_closedBall (0 : Rn (d + 1)) r₁).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hr₁0⟩ (contDiff_moll d).continuous.continuousOn
  set m₀ : ℝ := moll d q₀
  have hm₀ : 0 < m₀ := (moll_pos_iff d q₀).mpr (lt_of_le_of_lt
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hq₀_mem) hr₁)
  set c₀ : ℝ := m₀ * volume.real (Metric.ball (0 : Rn d) δ)
  have hc₀ : 0 < c₀ := mul_pos hm₀
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Rn d) hδ).ne' measure_ball_lt_top.ne)
  refine ⟨c₀, hc₀, ?_⟩
  intro D hD Z φ hchart hLip ε hε x s hball hsgt hval
  -- Define `f w' = (s - φ (x - ε • w')) / ε`
  let f : Rn d → ℝ := fun w' => (s - φ (x - ε • w')) / ε
  have hf0 : 0 < f 0 := by
    simp only [f, smul_zero, sub_zero]
    exact div_pos (sub_pos.mpr hsgt) hε
  have hmaps : ∀ w' ∈ Metric.ball (0 : Rn d) 1, x - ε • w' ∈ Metric.ball (0 : Rn d) Z.r := by
    intro w' hw'
    have hwB : Z.A.symm (mkPoint d (x - ε • w') s) ∈ Metric.ball (Z.A.symm (mkPoint d x s)) ε := by
      rw [Metric.mem_ball, Z.A.symm.dist_map, dist_eq_norm, ← mkPoint_sub, sub_self,
        sub_sub_cancel_left, norm_mkPoint]
      simp only [norm_neg, norm_smul, Real.norm_of_nonneg hε.le, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (mul_nonneg hε.le (norm_nonneg w'))]
      have : ‖w'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw'
      nlinarith
    exact (mem_coordCylinder_mkPoint Z _ _).mp (hball hwB) |>.1
  have hf_lip : LipschitzOnWith L f (Metric.ball 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ => ?_
    have h1 := hLip.dist_le_mul _ (hmaps u₁ hu₁) _ (hmaps u₂ hu₂)
    rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub,
      norm_smul, Real.norm_of_nonneg hε.le] at h1
    change |(s - φ (x - ε • u₁)) / ε - (s - φ (x - ε • u₂)) / ε| ≤ (L : ℝ) * dist u₁ u₂
    rw [← sub_div, abs_div, abs_of_pos hε,
      show s - φ (x - ε • u₁) - (s - φ (x - ε • u₂)) = -(φ (x - ε • u₁) - φ (x - ε • u₂)) by ring,
      abs_neg, div_le_iff₀ hε, dist_eq_norm]
    have hcomm : ‖u₂ - u₁‖ = ‖u₁ - u₂‖ := norm_sub_rev u₂ u₁
    rw [hcomm] at h1
    linarith
  -- Step 1: Find `w₀ ∈ ball 0 r₀` with `f (projBase d w₀) ≤ projLast d w₀`
  have hex_w₀ : ∃ w₀ ∈ Metric.ball (0 : Rn (d + 1)) r₀, f (projBase d w₀) ≤ projLast d w₀ := by
    by_contra hno
    push Not at hno
    -- Then on `ball 0 r₀`, `y - ε • Q w ∈ D`, so `1 - chartMoll ≤ ∫_{(ball 0 r₀)ᶜ} moll < coneMass / 4`!
    set y := Z.A.symm (mkPoint d x s)
    set Q : Rn (d + 1) ≃ₗᵢ[ℝ] Rn (d + 1) := Z.A.linearIsometryEquiv.symm
    have hmpQ : MeasurePreserving Q.toHomeomorph.toMeasurableEquiv volume volume := Q.measurePreserving
    have hstep1 : chartMoll Z D ε x s =
        ∫ w : Rn (d + 1), Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Q w) * moll d w := by
      unfold chartMoll mollInd
      rw [← hmpQ.integral_comp' (g := fun u => Set.indicator D (fun _ => (1 : ℝ)) (y - ε • u) * moll d u)]
      congr 1; ext w
      exact congrArg _ (moll_map_linearIsometryEquiv d Q w)
    have hge : ∫ w : Rn (d + 1), Set.indicator (Metric.ball (0 : Rn (d + 1)) r₀) (moll d) w ≤
        chartMoll Z D ε x s := by
      rw [hstep1]
      have hint1 : Integrable (Set.indicator (Metric.ball (0 : Rn (d + 1)) r₀) (moll d)) volume :=
        (integrable_moll d).indicator Metric.isOpen_ball.measurableSet
      have hint2 : Integrable (fun w : Rn (d + 1) =>
          Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Q w) * moll d w) volume := by
        have heq : (fun w : Rn (d + 1) => Set.indicator D (fun _ => (1 : ℝ)) (y - ε • Q w) * moll d w) =
            Set.indicator ((fun w : Rn (d + 1) => y - ε • Q w) ⁻¹' D) (moll d) := by
          ext w; by_cases h : y - ε • Q w ∈ D <;> simp [h]
        rw [heq]
        have hopen : IsOpen ((fun w : Rn (d + 1) => y - ε • Q w) ⁻¹' D) :=
          hD.preimage (continuous_const.sub ((continuous_const_smul ε).comp Q.continuous))
        exact (integrable_moll d).indicator hopen.measurableSet
      refine integral_mono hint1 hint2 fun w => ?_
      by_cases hw : w ∈ Metric.ball (0 : Rn (d + 1)) r₀
      · have hw1 : ‖w‖ < 1 := lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hw) hr₀1
        have hzB : y - ε • Q w ∈ Metric.ball y ε := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hε.le, Q.norm_map]
          nlinarith
        have hzZ : y - ε • Q w ∈ Z.set := hball hzB
        have hAz : Z.A (y - ε • Q w) = mkPoint d x s - ε • w := by
          have h1 : y - ε • Q w = (-(ε • Q w)) +ᵥ y := by simp [vadd_eq_add, sub_eq_add_neg, add_comm]
          rw [h1, AffineIsometryEquiv.map_vadd]
          simp [y, Q, vadd_eq_add, sub_eq_add_neg, add_comm]
        have hmemD : y - ε • Q w ∈ D := by
          rw [hchart.2.2 _ hzZ, hAz, projBase_sub, projBase_smul, projLast_sub, projLast_smul,
            projBase_mkPoint, projLast_mkPoint]
          have hlt := hno w hw
          simp only [f, lt_div_iff₀ hε] at hlt
          linarith
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem hmemD, one_mul]
      · rw [Set.indicator_of_notMem hw]
        by_cases hmemD : y - ε • Q w ∈ D
        · rw [Set.indicator_of_mem hmemD, one_mul]; exact moll_nonneg d w
        · rw [Set.indicator_of_notMem hmemD, zero_mul]
    have hsum : (∫ w : Rn (d + 1), Set.indicator (Metric.ball (0 : Rn (d + 1)) r₀) (moll d) w) +
        (∫ w : Rn (d + 1), Set.indicator (Metric.ball (0 : Rn (d + 1)) r₀)ᶜ (moll d) w) = 1 := by
      rw [← integral_add ((integrable_moll d).indicator Metric.isOpen_ball.measurableSet)
          ((integrable_moll d).indicator Metric.isOpen_ball.isClosed_compl.measurableSet)]
      have heq : (fun w => Set.indicator (Metric.ball (0 : Rn (d + 1)) r₀) (moll d) w +
          Set.indicator (Metric.ball (0 : Rn (d + 1)) r₀)ᶜ (moll d) w) = moll d := by
        ext w; by_cases hw : w ∈ Metric.ball (0 : Rn (d + 1)) r₀ <;> simp [hw]
      rw [heq, integral_moll]
    rw [hval, cLevel] at hge
    have hcm := coneMass_pos d L
    linarith
  obtain ⟨w₀, hw₀B, hw₀le⟩ := hex_w₀
  have hw₀norm : ‖w₀‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hw₀B
  -- Step 2: Find `w₁' : Rn d` with `‖mkPoint d w₁' (f w₁')‖ < r₀`
  have hex_w₁ : ∃ w₁' : Rn d, ‖mkPoint d w₁' (f w₁')‖ < r₀ := by
    by_cases hnn : 0 ≤ f (projBase d w₀)
    · refine ⟨projBase d w₀, ?_⟩
      have hsq : ‖mkPoint d (projBase d w₀) (f (projBase d w₀))‖ ^ 2 < r₀ ^ 2 := by
        rw [norm_mkPoint_sq]
        have h1 : (f (projBase d w₀)) ^ 2 ≤ (projLast d w₀) ^ 2 := by nlinarith
        have h2 : ‖projBase d w₀‖ ^ 2 + (projLast d w₀) ^ 2 = ‖w₀‖ ^ 2 :=
          (norm_sq_eq_projBase_add_projLast d w₀).symm
        nlinarith [norm_nonneg w₀]
      nlinarith [norm_nonneg (mkPoint d (projBase d w₀) (f (projBase d w₀)))]
    · push Not at hnn
      -- By IVT on `t ↦ f (t • projBase d w₀)` on `[0, 1]`, find `t ∈ [0, 1]` with `f (t • w₀') = 0`
      let g : ℝ → ℝ := fun t => f (t • projBase d w₀)
      have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
        have hmaps_t : Set.MapsTo (fun t : ℝ => t • projBase d w₀) (Set.Icc 0 1) (Metric.ball 0 1) := by
          intro t ht
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          calc t * ‖projBase d w₀‖ ≤ 1 * ‖w₀‖ :=
                mul_le_mul ht.2 (norm_projBase_le d w₀) (norm_nonneg _) zero_le_one
            _ = ‖w₀‖ := one_mul _
            _ < 1 := lt_trans hw₀norm hr₀1
        exact hf_lip.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hmaps_t
      have h0mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by
        refine ⟨?_, ?_⟩
        · simp only [g, one_smul]; exact hnn.le
        · simp only [g, zero_smul]; exact hf0.le
      obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc' zero_le_one hg_cont h0mem
      refine ⟨t • projBase d w₀, ?_⟩
      rw [show f (t • projBase d w₀) = 0 from hgt, norm_mkPoint]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        norm_smul, Real.norm_of_nonneg ht_mem.1]
      rw [Real.sqrt_sq (mul_nonneg ht_mem.1 (norm_nonneg _))]
      calc t * ‖projBase d w₀‖ ≤ 1 * ‖w₀‖ :=
            mul_le_mul ht_mem.2 (norm_projBase_le d w₀) (norm_nonneg _) zero_le_one
        _ = ‖w₀‖ := one_mul _
        _ < r₀ := hw₀norm
  obtain ⟨w₁', hw₁'⟩ := hex_w₁
  -- Step 3: For every `w' ∈ ball w₁' δ`, `‖mkPoint d w' (f w')‖ ≤ r₁`, so `moll ≥ m₀`!
  have hball_sub_1 : Metric.ball w₁' δ ⊆ Metric.ball (0 : Rn d) 1 := by
    intro w' hw'
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖w₁'‖ < r₀ := lt_of_le_of_lt (by simpa using norm_projBase_le d (mkPoint d w₁' (f w₁'))) hw₁'
    have h2 : ‖w' - w₁'‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw'
    have hδle : δ ≤ (1 - r₀) / 2 := by
      have : (1 : ℝ) ≤ 1 + (L : ℝ) := by linarith [show (0 : ℝ) ≤ (L : ℝ) from L.2]
      dsimp only [δ]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    calc ‖w'‖ ≤ ‖w₁'‖ + ‖w' - w₁'‖ := by simpa using norm_add_le w₁' (w' - w₁')
      _ < r₀ + δ := add_lt_add h1 h2
      _ ≤ r₀ + (1 - r₀) / 2 := by linarith
      _ < 1 := by linarith
  have hw₁_ball1 : w₁' ∈ Metric.ball (0 : Rn d) 1 := hball_sub_1 (Metric.mem_ball_self hδ)
  have hge_on_ball : ∀ w' ∈ Metric.ball w₁' δ, m₀ ≤ moll d (mkPoint d w' (f w')) := by
    intro w' hw'
    have hw'_ball1 : w' ∈ Metric.ball (0 : Rn d) 1 := hball_sub_1 hw'
    have hfdiff : |f w' - f w₁'| ≤ (L : ℝ) * ‖w' - w₁'‖ := by
      have h := hf_lip.dist_le_mul w' hw'_ball1 w₁' hw₁_ball1
      simpa [Real.dist_eq, dist_eq_norm] using h
    have hdiff : ‖mkPoint d w' (f w') - mkPoint d w₁' (f w₁')‖ < (1 - r₀) / 2 := by
      rw [← mkPoint_sub]
      have hnorm : ‖mkPoint d (w' - w₁') (f w' - f w₁')‖ ≤ ‖w' - w₁'‖ + |f w' - f w₁'| := by
        rw [norm_mkPoint]
        have hsq : ‖w' - w₁'‖ ^ 2 + (f w' - f w₁') ^ 2 ≤ (‖w' - w₁'‖ + |f w' - f w₁'|) ^ 2 := by
          have : (f w' - f w₁') ^ 2 = |f w' - f w₁'| ^ 2 := (sq_abs _).symm
          nlinarith [norm_nonneg (w' - w₁'), abs_nonneg (f w' - f w₁')]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      have hltδ : ‖w' - w₁'‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw'
      calc ‖mkPoint d (w' - w₁') (f w' - f w₁')‖
          ≤ ‖w' - w₁'‖ + (L : ℝ) * ‖w' - w₁'‖ := by linarith
        _ = (1 + (L : ℝ)) * ‖w' - w₁'‖ := by ring
        _ < (1 + (L : ℝ)) * δ := mul_lt_mul_of_pos_left hltδ (by positivity)
        _ = (1 - r₀) / 2 := by dsimp only [δ]; field_simp
    have hmem_cl : mkPoint d w' (f w') ∈ Metric.closedBall (0 : Rn (d + 1)) r₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖mkPoint d w' (f w')‖ ≤ ‖mkPoint d w₁' (f w₁')‖ +
          ‖mkPoint d w' (f w') - mkPoint d w₁' (f w₁')‖ := by
        simpa using norm_add_le (mkPoint d w₁' (f w₁')) (mkPoint d w' (f w') - mkPoint d w₁' (f w₁'))
      dsimp only [r₁]
      linarith
    exact hq₀_min hmem_cl
  -- Integrate over `ball w₁' δ`
  have hint_rhs : Integrable (fun w' : Rn d => moll d (mkPoint d w' (f w'))) volume := by
    have heq : (fun w' : Rn d => moll d (mkPoint d w' (f w'))) =
        Set.indicator (Metric.ball (0 : Rn d) 1) (fun w' => moll d (mkPoint d w' (f w'))) := by
      ext w'
      by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
      · rw [Set.indicator_of_mem hw']
      · rw [Set.indicator_of_notMem hw']
        have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        exact moll_mkPoint_zero_of_one_le_norm d (Or.inl hge)
    have hmeas : AEStronglyMeasurable (fun w' : Rn d => moll d (mkPoint d w' (f w'))) volume := by
      rw [heq]
      have hcont : ContinuousOn (fun w' : Rn d => moll d (mkPoint d w' (f w'))) (Metric.ball 0 1) :=
        (contDiff_moll d).continuous.continuousOn.comp
          ((continuous_mkPoint d).continuousOn.comp (continuousOn_id.prodMk hf_lip.continuousOn)
            (fun _ _ => Set.mem_univ _))
          (fun _ _ => Set.mem_univ _)
      exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (hcont.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    have hbdd : Integrable (Set.indicator (Metric.closedBall (0 : Rn d) 1) (fun _ => mollMax d)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    refine hbdd.mono' hmeas (Filter.Eventually.of_forall fun w' => ?_)
    by_cases hw' : w' ∈ Metric.closedBall (0 : Rn d) 1
    · rw [Set.indicator_of_mem hw', Real.norm_of_nonneg (moll_nonneg d _)]
      exact moll_le_mollMax d _
    · rw [Set.indicator_of_notMem hw']
      have hge : 1 ≤ ‖w'‖ := by
        have : ¬ ‖w'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw'
        linarith
      rw [moll_mkPoint_zero_of_one_le_norm d (Or.inl hge), norm_zero]
  have hint_lhs : Integrable (Set.indicator (Metric.ball w₁' δ) (fun _ => m₀)) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator Metric.isOpen_ball.measurableSet
  have hle : ∫ w' : Rn d, Set.indicator (Metric.ball w₁' δ) (fun _ => m₀) w' ≤
      ∫ w' : Rn d, moll d (mkPoint d w' (f w')) := by
    refine integral_mono hint_lhs hint_rhs fun w' => ?_
    by_cases hw' : w' ∈ Metric.ball w₁' δ
    · rw [Set.indicator_of_mem hw']; exact hge_on_ball w' hw'
    · rw [Set.indicator_of_notMem hw']; exact moll_nonneg d _
  have hval_lhs : ∫ w' : Rn d, Set.indicator (Metric.ball w₁' δ) (fun _ => m₀) w' = c₀ := by
    rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
      Measure.real_def, Measure.addHaar_ball_center volume w₁' δ, ← Measure.real_def, mul_comm]
  linarith

/-- Strict monotonicity of `s ↦ chartMoll Z D ε x s` whenever `0 < chartMoll < 1`. -/
lemma chartMoll_ds_pos_of_lt_one {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    {Z : CoordCylinder d} {φ : Rn d → ℝ} (hchart : IsLipschitzChart D Z φ)
    {ε : ℝ} (hε : 0 < ε) {x : Rn d} {s : ℝ}
    (hball : Metric.ball (Z.A.symm (mkPoint d x s)) ε ⊆ Z.set)
    (hpos : 0 < chartMoll Z D ε x s) (hlt : chartMoll Z D ε x s < 1) :
    0 < ∫ w' : Rn d, moll d (mkPoint d w' ((s - φ (x - ε • w')) / ε)) := by
  let f : Rn d → ℝ := fun w' => (s - φ (x - ε • w')) / ε
  have hmaps : ∀ w' ∈ Metric.ball (0 : Rn d) 1, x - ε • w' ∈ Metric.ball (0 : Rn d) Z.r := by
    intro w' hw'
    have hwB : Z.A.symm (mkPoint d (x - ε • w') s) ∈ Metric.ball (Z.A.symm (mkPoint d x s)) ε := by
      rw [Metric.mem_ball, Z.A.symm.dist_map, dist_eq_norm, ← mkPoint_sub, sub_self,
        sub_sub_cancel_left, norm_mkPoint]
      simp only [norm_neg, norm_smul, Real.norm_of_nonneg hε.le, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (mul_nonneg hε.le (norm_nonneg w'))]
      have : ‖w'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw'
      nlinarith
    exact (mem_coordCylinder_mkPoint Z _ _).mp (hball hwB) |>.1
  have hcont_f : ContinuousOn f (Metric.ball 0 1) :=
    (continuousOn_const.sub (hchart.1.choose_spec.continuousOn.comp
      (continuous_const.sub (continuous_const_smul ε)).continuousOn hmaps)).div_const ε
  -- Since `0 < chartMoll < 1`, `ball y ε` intersects both `D` and `Dᶜ`, hence intersects `frontier D`!
  set y := Z.A.symm (mkPoint d x s)
  have hne1 : (Metric.ball y ε ∩ D).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hdisj : Disjoint (Metric.ball y ε) D := Set.disjoint_iff_inter_eq_empty.mpr h
    have hz : chartMoll Z D ε x s = 0 := mollInd_eq_zero_of_ball_disjoint d hε hdisj
    linarith
  have hne2 : (Metric.ball y ε ∩ Dᶜ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hsub : Metric.ball y ε ⊆ D := fun z hz => by
      by_contra hzD
      have : z ∈ (∅ : Set _) := h ▸ ⟨hz, hzD⟩
      exact this
    have h1 : chartMoll Z D ε x s = 1 := mollInd_eq_one_of_ball_subset d hε hsub
    linarith
  obtain ⟨Q, hQB, hQfr⟩ := isPreconnected_inter_frontier_nonempty
    (convex_ball y ε).isPreconnected hD hne1 hne2
  have hQZ : Q ∈ Z.set := hball hQB
  have hQeq : φ (projBase d (Z.A Q)) = projLast d (Z.A Q) :=
    (chart_mem_frontier_iff hD hchart hQZ).mp hQfr
  set w₁ : Rn (d + 1) := ε⁻¹ • (Z.A y - Z.A Q)
  have hw₁_norm : ‖w₁‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_lt_iff₀ hε, mul_one,
      ← dist_eq_norm, Z.A.dist_map, dist_comm]
    exact Metric.mem_ball.mp hQB
  set w₁' : Rn d := projBase d w₁
  have hfw₁ : f w₁' = projLast d w₁ := by
    have hAy : Z.A y = mkPoint d x s := AffineIsometryEquiv.apply_symm_apply _ _
    have hAQ : Z.A Q = Z.A y - ε • w₁ := by
      simp [w₁, smul_inv_smul₀ hε.ne']
    have hpx : projBase d (Z.A Q) = x - ε • w₁' := by
      rw [hAQ, hAy, projBase_sub, projBase_smul, projBase_mkPoint]
    have hpt : projLast d (Z.A Q) = s - ε * projLast d w₁ := by
      rw [hAQ, hAy, projLast_sub, projLast_smul, projLast_mkPoint]
    rw [hpx, hpt] at hQeq
    simp only [f]
    rw [hQeq]
    field_simp [hε.ne']
    ring
  have hpos_at : 0 < moll d (mkPoint d w₁' (f w₁')) := by
    rw [hfw₁, mkPoint_projBase_projLast]
    exact (moll_pos_iff d w₁).mpr hw₁_norm
  have hw₁'_ball : w₁' ∈ Metric.ball (0 : Rn d) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_projBase_le d w₁) hw₁_norm
  have hcont_m : ContinuousOn (fun w' : Rn d => moll d (mkPoint d w' (f w'))) (Metric.ball 0 1) :=
    (contDiff_moll d).continuous.continuousOn.comp
      ((continuous_mkPoint d).continuousOn.comp (continuousOn_id.prodMk hcont_f)
        (fun _ _ => Set.mem_univ _))
      (fun _ _ => Set.mem_univ _)
  have hcontAt : ContinuousAt (fun w' : Rn d => moll d (mkPoint d w' (f w'))) w₁' :=
    hcont_m.continuousAt (Metric.isOpen_ball.mem_nhds hw₁'_ball)
  obtain ⟨ρ, hρ, hball_pos⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcontAt.eventually (eventually_gt_nhds (show moll d (mkPoint d w₁' (f w₁')) / 2 < _ by linarith)))
  set m := moll d (mkPoint d w₁' (f w₁')) / 2
  have hm : 0 < m := by positivity
  have hint_rhs : Integrable (fun w' : Rn d => moll d (mkPoint d w' (f w'))) volume := by
    have heq : (fun w' : Rn d => moll d (mkPoint d w' (f w'))) =
        Set.indicator (Metric.ball (0 : Rn d) 1) (fun w' => moll d (mkPoint d w' (f w'))) := by
      ext w'
      by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
      · rw [Set.indicator_of_mem hw']
      · rw [Set.indicator_of_notMem hw']
        have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        exact moll_mkPoint_zero_of_one_le_norm d (Or.inl hge)
    have hmeas : AEStronglyMeasurable (fun w' : Rn d => moll d (mkPoint d w' (f w'))) volume := by
      rw [heq]
      exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (hcont_m.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    have hbdd : Integrable (Set.indicator (Metric.closedBall (0 : Rn d) 1) (fun _ => mollMax d)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    refine hbdd.mono' hmeas (Filter.Eventually.of_forall fun w' => ?_)
    by_cases hw' : w' ∈ Metric.closedBall (0 : Rn d) 1
    · rw [Set.indicator_of_mem hw', Real.norm_of_nonneg (moll_nonneg d _)]
      exact moll_le_mollMax d _
    · rw [Set.indicator_of_notMem hw']
      have hge : 1 ≤ ‖w'‖ := by
        have : ¬ ‖w'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw'
        linarith
      rw [moll_mkPoint_zero_of_one_le_norm d (Or.inl hge), norm_zero]
  have hint_lhs : Integrable (Set.indicator (Metric.ball w₁' ρ) (fun _ => m)) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator Metric.isOpen_ball.measurableSet
  have hle : ∫ w' : Rn d, Set.indicator (Metric.ball w₁' ρ) (fun _ => m) w' ≤
      ∫ w' : Rn d, moll d (mkPoint d w' (f w')) := by
    refine integral_mono hint_lhs hint_rhs fun w' => ?_
    by_cases hw' : w' ∈ Metric.ball w₁' ρ
    · rw [Set.indicator_of_mem hw']; exact (hball_pos w' hw').le
    · rw [Set.indicator_of_notMem hw']; exact moll_nonneg d _
  have hpos_lhs : 0 < ∫ w' : Rn d, Set.indicator (Metric.ball w₁' ρ) (fun _ => m) w' := by
    rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume w₁' hρ).ne' measure_ball_lt_top.ne) hm
  linarith

/-! ### Section 3d: Smooth graph functions `chartGraph`, smoothness, gradient bounds, and a.e./`L^q` convergence -/

/-- Small-scale threshold `ε_max` for a `CoverData` so that all level-set graphs stay inside
the shrunk cylinders `Zstar k` and have full `ε`-balls inside `Z k`. -/
noncomputable def CoverData.epsMax {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (hN : 0 < C.N) : ℝ :=
  haveI : Nonempty (Fin C.N) := ⟨⟨0, hN⟩⟩
  let hMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin C.N => (C.Z k).h)
  min (C.δ₀ / 2) (hMin / (8 * (1 + (C.L : ℝ))))

lemma CoverData.epsMax_pos {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (hN : 0 < C.N) :
    0 < C.epsMax hN := by
  unfold CoverData.epsMax
  haveI : Nonempty (Fin C.N) := ⟨⟨0, hN⟩⟩
  have hhMin : 0 < Finset.univ.inf' Finset.univ_nonempty (fun k : Fin C.N => (C.Z k).h) :=
    (Finset.lt_inf'_iff _).mpr fun k _ => (C.Z k).hh
  exact lt_min (by linarith [C.hδ₀]) (by positivity)

lemma CoverData.epsMax_le_half_delta {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (hN : 0 < C.N) : C.epsMax hN ≤ C.δ₀ / 2 := min_le_left _ _

lemma CoverData.epsMax_mul_lt_quarter_h {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (hN : 0 < C.N) {ε : ℝ} (hε : ε < C.epsMax hN) (k : Fin C.N) :
    (1 + (C.L : ℝ)) * ε < (C.Z k).h / 4 := by
  haveI : Nonempty (Fin C.N) := ⟨⟨0, hN⟩⟩
  have h1 : C.epsMax hN ≤ (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin C.N => (C.Z j).h)) /
      (8 * (1 + (C.L : ℝ))) := min_le_right _ _
  have h2 : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin C.N => (C.Z j).h) ≤ (C.Z k).h :=
    Finset.inf'_le _ (Finset.mem_univ k)
  have hLpos : (0 : ℝ) < 1 + (C.L : ℝ) := by positivity
  have h3 : ε < (C.Z k).h / (8 * (1 + (C.L : ℝ))) :=
    lt_of_lt_of_le hε (le_trans h1 (div_le_div_of_nonneg_right h2 (by positivity)))
  have h4 : (1 + (C.L : ℝ)) * ε < (C.Z k).h / 8 := by
    calc (1 + (C.L : ℝ)) * ε
        < (1 + (C.L : ℝ)) * ((C.Z k).h / (8 * (1 + (C.L : ℝ)))) := mul_lt_mul_of_pos_left h3 hLpos
      _ = (C.Z k).h / 8 := by field_simp [hLpos.ne']
  linarith [(C.Z k).hh]

/-- Monotonicity of `s ↦ chartMoll (C.Z k) D ε x s` on `(-Zstar.h, Zstar.h)`. -/
lemma chartMoll_monotone_s {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    (k : Fin C.N) {ε : ℝ} (hε : 0 < ε) (hεδ : ε < C.δ₀)
    {x : Rn d} (hx : x ∈ Metric.ball 0 (C.Zstar k).r)
    {s₁ s₂ : ℝ} (hs₁ : |s₁| < (C.Zstar k).h) (hs₂ : |s₂| < (C.Zstar k).h) (hle : s₁ ≤ s₂) :
    chartMoll (C.Z k) D ε x s₁ ≤ chartMoll (C.Z k) D ε x s₂ := by
  have hball_Icc : ∀ s ∈ Set.Icc s₁ s₂,
      ∃ δ > 0, ∀ t ∈ Metric.ball s δ, Metric.ball ((C.Z k).A.symm (mkPoint d x t)) ε ⊆ (C.Z k).set := by
    intro s hs
    have habs : |s| < (C.Zstar k).h := by
      rw [abs_lt] at hs₁ hs₂ ⊢
      exact ⟨lt_of_lt_of_le hs₁.1 hs.1, lt_of_le_of_lt hs.2 hs₂.2⟩
    set δ := ((C.Zstar k).h - |s|) / 2
    refine ⟨δ, by dsimp only [δ]; linarith, fun t ht => ?_⟩
    have ht_abs : |t| < (C.Zstar k).h := by
      have hdist : |t - s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have htri : |t| ≤ |s| + |t - s| := by simpa using abs_add_le s (t - s)
      dsimp only [δ] at hdist; linarith
    have hyZstar : (C.Z k).A.symm (mkPoint d x t) ∈ (C.Zstar k).set := by
      rw [mem_coordCylinder_iff, C.hA k, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint,
        projLast_mkPoint]
      exact ⟨hx, ht_abs⟩
    exact (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans (C.hball_Zstar k _ hyZstar)
  refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
    ((contDiff_chartMoll hD (C.Z k) hε).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    ((contDiff_chartMoll hD (C.Z k) hε).differentiable (by simp) |>.comp
      ((differentiable_const x).prodMk differentiable_id)).differentiableOn
    (fun s hs => ?_) (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  have hd := hasDerivAt_chartMoll_s hD (C.hchart k) hε (hball_Icc s (interior_subset hs))
  change 0 ≤ deriv (fun t => chartMoll (C.Z k) D ε x t) s
  rw [hd.deriv]
  exact mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg fun _ => moll_nonneg d _)

/-- Strict monotonicity of `s ↦ chartMoll (C.Z k) D ε x s` across any value in `(0, 1)`. -/
lemma chartMoll_strict_at {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    (k : Fin C.N) {ε : ℝ} (hε : 0 < ε) (hεδ : ε < C.δ₀)
    {x : Rn d} (hx : x ∈ Metric.ball 0 (C.Zstar k).r)
    {s₁ s₂ : ℝ} (hs₁ : |s₁| < (C.Zstar k).h) (hs₂ : |s₂| < (C.Zstar k).h) (hlt : s₁ < s₂)
    (hmid : (0 < chartMoll (C.Z k) D ε x s₁ ∧ chartMoll (C.Z k) D ε x s₁ < 1) ∨
            (0 < chartMoll (C.Z k) D ε x s₂ ∧ chartMoll (C.Z k) D ε x s₂ < 1)) :
    chartMoll (C.Z k) D ε x s₁ < chartMoll (C.Z k) D ε x s₂ := by
  have hle := chartMoll_monotone_s hD C k hε hεδ hx hs₁ hs₂ hlt.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  -- If equal on `[s₁, s₂]`, since monotone it is constant on `[s₁, s₂]`, so derivative is 0 at midpoint!
  set sm := (s₁ + s₂) / 2
  have hsm_abs : |sm| < (C.Zstar k).h := by
    rw [abs_lt] at hs₁ hs₂ ⊢; dsimp only [sm]; constructor <;> linarith
  have hconst : ∀ s ∈ Set.Ioo s₁ s₂, chartMoll (C.Z k) D ε x s = chartMoll (C.Z k) D ε x s₁ := by
    intro s hs
    have hs_abs : |s| < (C.Zstar k).h := by
      rw [abs_lt] at hs₁ hs₂ ⊢; constructor <;> linarith [hs.1, hs.2]
    exact le_antisymm
      (heq ▸ chartMoll_monotone_s hD C k hε hεδ hx hs_abs hs₂ hs.2.le)
      (chartMoll_monotone_s hD C k hε hεδ hx hs₁ hs_abs hs.1.le)
  have hev : (fun s => chartMoll (C.Z k) D ε x s) =ᶠ[𝓝 sm] fun _ => chartMoll (C.Z k) D ε x s₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds (show sm ∈ Set.Ioo s₁ s₂ by dsimp only [sm]; constructor <;> linarith)]
      with s hs
    exact hconst s hs
  have hder0 : HasDerivAt (fun s => chartMoll (C.Z k) D ε x s) 0 sm :=
    (hasDerivAt_const sm _).congr_of_eventuallyEq hev
  have hball_sm : ∃ δ > 0, ∀ t ∈ Metric.ball sm δ,
      Metric.ball ((C.Z k).A.symm (mkPoint d x t)) ε ⊆ (C.Z k).set := by
    set δ := ((C.Zstar k).h - |sm|) / 2
    refine ⟨δ, by dsimp only [δ]; linarith, fun t ht => ?_⟩
    have ht_abs : |t| < (C.Zstar k).h := by
      have hdist : |t - sm| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have htri : |t| ≤ |sm| + |t - sm| := by simpa using abs_add_le sm (t - sm)
      dsimp only [δ] at hdist; linarith
    have hyZstar : (C.Z k).A.symm (mkPoint d x t) ∈ (C.Zstar k).set := by
      rw [mem_coordCylinder_iff, C.hA k, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint,
        projLast_mkPoint]
      exact ⟨hx, ht_abs⟩
    exact (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans (C.hball_Zstar k _ hyZstar)
  have hder_int := hasDerivAt_chartMoll_s hD (C.hchart k) hε hball_sm
  have hzero : ε⁻¹ * ∫ w' : Rn d, moll d (mkPoint d w' ((sm - C.φ k (x - ε • w')) / ε)) = 0 :=
    hder_int.unique hder0
  have hval_sm : 0 < chartMoll (C.Z k) D ε x sm ∧ chartMoll (C.Z k) D ε x sm < 1 := by
    rw [hconst sm (by dsimp only [sm]; constructor <;> linarith)]
    rcases hmid with h | h
    · exact h
    · rwa [← heq] at h
  have hball0 : Metric.ball ((C.Z k).A.symm (mkPoint d x sm)) ε ⊆ (C.Z k).set :=
    hball_sm.choose_spec.2 sm (Metric.mem_ball_self hball_sm.choose_spec.1)
  have hpos := chartMoll_ds_pos_of_lt_one hD (C.hchart k) hε hball0 hval_sm.1 hval_sm.2
  have hprod_pos : 0 < ε⁻¹ * ∫ w' : Rn d, moll d (mkPoint d w' ((sm - C.φ k (x - ε • w')) / ε)) :=
    mul_pos (inv_pos.mpr hε) hpos
  linarith

/-- Existence and uniqueness of the smooth level-set graph height `s` for each `x ∈ B(0, Zstar.r)`. -/
lemma existsUnique_chartGraph {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε) (hεm : ε < C.epsMax hN)
    {x : Rn d} (hx : x ∈ Metric.ball 0 (C.Zstar k).r) :
    ∃! s : ℝ, |s| < (C.Zstar k).h ∧ chartMoll (C.Z k) D ε x s = cLevel d C.L := by
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  have hxZ : x ∈ Metric.ball (0 : Rn d) (C.Z k).r := by
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [C.hr k] at hx; linarith [(C.Z k).hr]
  have hφ_abs : |C.φ k x| < (C.Z k).h / 4 := C.hφbound k x hxZ
  have hshift : (1 + (C.L : ℝ)) * ε < (C.Z k).h / 4 := C.epsMax_mul_lt_quarter_h hN hεm k
  set sLo : ℝ := C.φ k x
  set sHi : ℝ := C.φ k x + (1 + (C.L : ℝ)) * ε
  have hsLo_lt : sLo < sHi := by dsimp only [sLo, sHi]; nlinarith [show (0 : ℝ) ≤ (C.L : ℝ) from C.L.2]
  have hsLo_abs : |sLo| < (C.Zstar k).h := by rw [C.hh k]; linarith [(C.Z k).hh]
  have hsHi_abs : |sHi| < (C.Zstar k).h := by
    rw [C.hh k, abs_lt]
    have := abs_lt.mp hφ_abs
    constructor <;> linarith [show (0 : ℝ) < (1 + (C.L : ℝ)) * ε by positivity]
  -- At `sLo = φ x`, the point is in `frontier D ⊆ Dᶜ`, so `chartMoll ≤ 1 - coneMass < cLevel`
  have hval_lo : chartMoll (C.Z k) D ε x sLo < cLevel d C.L := by
    have hyZ : (C.Z k).A.symm (mkPoint d x sLo) ∈ (C.Z k).set := by
      rw [mem_coordCylinder_mkPoint]; exact ⟨hxZ, by linarith [(C.Z k).hh]⟩
    have hnotD : (C.Z k).A.symm (mkPoint d x sLo) ∉ D := by
      rw [(C.hchart k).2.2 _ hyZ, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint,
        projLast_mkPoint]
      exact lt_irrefl _
    exact lt_of_le_of_lt (mollInd_le_on_compl hD C hε hεδ hnotD) (one_sub_coneMass_lt_cLevel d C.L)
  -- At `sHi = φ x + (1 + L) ε`, the entire `ε`-ball lies in `D`, so `chartMoll = 1 > cLevel`
  have hval_hi : cLevel d C.L < chartMoll (C.Z k) D ε x sHi := by
    have hyZstar : (C.Z k).A.symm (mkPoint d x sHi) ∈ (C.Zstar k).set := by
      rw [mem_coordCylinder_iff, C.hA k, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint,
        projLast_mkPoint]
      exact ⟨hx, hsHi_abs⟩
    have hballZ : Metric.ball ((C.Z k).A.symm (mkPoint d x sHi)) ε ⊆ (C.Z k).set :=
      (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans (C.hball_Zstar k _ hyZstar)
    have hballD : Metric.ball ((C.Z k).A.symm (mkPoint d x sHi)) ε ⊆ D := by
      intro z hzB
      have hzZ : z ∈ (C.Z k).set := hballZ hzB
      rw [(C.hchart k).2.2 z hzZ]
      have hdist : ‖(C.Z k).A z - mkPoint d x sHi‖ < ε := by
        have h1 := Metric.mem_ball.mp hzB
        rw [← (C.Z k).A.dist_map, AffineIsometryEquiv.apply_symm_apply, dist_eq_norm] at h1
        exact h1
      have hdx : ‖projBase d ((C.Z k).A z) - x‖ < ε := by
        have h1 := norm_projBase_le d ((C.Z k).A z - mkPoint d x sHi)
        rw [projBase_sub, projBase_mkPoint] at h1
        linarith
      have hdt : |projLast d ((C.Z k).A z) - sHi| < ε := by
        have h1 := abs_projLast_le d ((C.Z k).A z - mkPoint d x sHi)
        rw [projLast_sub, projLast_mkPoint] at h1
        linarith
      have hlip := (C.hLip k).dist_le_mul _ ((mem_coordCylinder_iff (C.Z k) z).mp hzZ).1 x hxZ
      rw [Real.dist_eq, dist_eq_norm] at hlip
      have hlip2 := (abs_le.mp hlip).2
      have hdt1 := (abs_lt.mp hdt).1
      dsimp only [sHi] at hdt1
      nlinarith [show (0 : ℝ) ≤ (C.L : ℝ) from C.L.2]
    have h1 : chartMoll (C.Z k) D ε x sHi = 1 := mollInd_eq_one_of_ball_subset d hε hballD
    rw [h1]
    exact cLevel_lt_one d C.L
  -- IVT gives existence in `[sLo, sHi]`
  have hcont : ContinuousOn (fun s => chartMoll (C.Z k) D ε x s) (Set.Icc sLo sHi) :=
    ((contDiff_chartMoll hD (C.Z k) hε).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hsLo_lt.le hcont ⟨hval_lo.le, hval_hi.le⟩
  dsimp only at hs_eq
  have hs_abs : |s| < (C.Zstar k).h := by
    rw [abs_lt] at hsLo_abs hsHi_abs ⊢
    exact ⟨lt_of_lt_of_le hsLo_abs.1 hs_mem.1, lt_of_le_of_lt hs_mem.2 hsHi_abs.2⟩
  refine ⟨s, ⟨hs_abs, hs_eq⟩, fun s' ⟨hs'_abs, hs'_eq⟩ => ?_⟩
  rcases lt_trichotomy s' s with hlt | rfl | hgt
  · have := chartMoll_strict_at hD C k hε hεδ hx hs'_abs hs_abs hlt
      (Or.inr ⟨hs_eq ▸ cLevel_pos d C.L, hs_eq ▸ cLevel_lt_one d C.L⟩)
    linarith
  · rfl
  · have := chartMoll_strict_at hD C k hε hεδ hx hs_abs hs'_abs hgt
      (Or.inl ⟨hs_eq ▸ cLevel_pos d C.L, hs_eq ▸ cLevel_lt_one d C.L⟩)
    linarith

/-- The smooth approximating graph function `φ_{k, ε}` on `Zstar k`. -/
noncomputable def chartGraph {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε) (hεm : ε < C.epsMax hN)
    (x : Rn d) : ℝ :=
  if hx : x ∈ Metric.ball 0 (C.Zstar k).r then
    (existsUnique_chartGraph hD C hN k hε hεm hx).choose
  else 0

lemma chartGraph_spec {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε) (hεm : ε < C.epsMax hN)
    {x : Rn d} (hx : x ∈ Metric.ball 0 (C.Zstar k).r) :
    |chartGraph hD C hN k hε hεm x| < (C.Zstar k).h ∧
    chartMoll (C.Z k) D ε x (chartGraph hD C hN k hε hεm x) = cLevel d C.L := by
  simp only [chartGraph, dif_pos hx]
  exact (existsUnique_chartGraph hD C hN k hε hεm hx).choose_spec.1

lemma chartGraph_unique {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε) (hεm : ε < C.epsMax hN)
    {x : Rn d} (hx : x ∈ Metric.ball 0 (C.Zstar k).r)
    {s : ℝ} (hs : |s| < (C.Zstar k).h) (heq : chartMoll (C.Z k) D ε x s = cLevel d C.L) :
    s = chartGraph hD C hN k hε hεm x := by
  simp only [chartGraph, dif_pos hx]
  exact (existsUnique_chartGraph hD C hN k hε hεm hx).choose_spec.2 s ⟨hs, heq⟩

lemma chartGraph_bounds {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D) (C : CoverData d D)
    (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε) (hεm : ε < C.epsMax hN)
    {x : Rn d} (hx : x ∈ Metric.ball 0 (C.Zstar k).r) :
    C.φ k x < chartGraph hD C hN k hε hεm x ∧
    chartGraph hD C hN k hε hεm x < C.φ k x + (1 + (C.L : ℝ)) * ε := by
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  have hxZ : x ∈ Metric.ball (0 : Rn d) (C.Z k).r := by
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [C.hr k] at hx; linarith [(C.Z k).hr]
  have hφ_abs : |C.φ k x| < (C.Z k).h / 4 := C.hφbound k x hxZ
  have hshift : (1 + (C.L : ℝ)) * ε < (C.Z k).h / 4 := C.epsMax_mul_lt_quarter_h hN hεm k
  set s := chartGraph hD C hN k hε hεm x
  obtain ⟨hs_abs, hs_eq⟩ := chartGraph_spec hD C hN k hε hεm hx
  have hsLo_abs : |C.φ k x| < (C.Zstar k).h := by rw [C.hh k]; linarith [(C.Z k).hh]
  have hsHi_abs : |C.φ k x + (1 + (C.L : ℝ)) * ε| < (C.Zstar k).h := by
    rw [C.hh k, abs_lt]
    have := abs_lt.mp hφ_abs
    constructor <;> linarith [show (0 : ℝ) < (1 + (C.L : ℝ)) * ε by positivity]
  constructor
  · by_contra hle; push Not at hle
    have hyZ : (C.Z k).A.symm (mkPoint d x (C.φ k x)) ∈ (C.Z k).set := by
      rw [mem_coordCylinder_mkPoint]; exact ⟨hxZ, by linarith [(C.Z k).hh]⟩
    have hnotD : (C.Z k).A.symm (mkPoint d x (C.φ k x)) ∉ D := by
      rw [(C.hchart k).2.2 _ hyZ, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint,
        projLast_mkPoint]
      exact lt_irrefl _
    have h1 : chartMoll (C.Z k) D ε x (C.φ k x) < cLevel d C.L :=
      lt_of_le_of_lt (mollInd_le_on_compl hD C hε hεδ hnotD) (one_sub_coneMass_lt_cLevel d C.L)
    have h2 := chartMoll_monotone_s hD C k hε hεδ hx hs_abs hsLo_abs hle
    linarith
  · by_contra hge; push Not at hge
    set sHi := C.φ k x + (1 + (C.L : ℝ)) * ε
    have hyZstar : (C.Z k).A.symm (mkPoint d x sHi) ∈ (C.Zstar k).set := by
      rw [mem_coordCylinder_iff, C.hA k, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint,
        projLast_mkPoint]
      exact ⟨hx, hsHi_abs⟩
    have hballZ : Metric.ball ((C.Z k).A.symm (mkPoint d x sHi)) ε ⊆ (C.Z k).set :=
      (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans (C.hball_Zstar k _ hyZstar)
    have hballD : Metric.ball ((C.Z k).A.symm (mkPoint d x sHi)) ε ⊆ D := by
      intro z hzB
      have hzZ : z ∈ (C.Z k).set := hballZ hzB
      rw [(C.hchart k).2.2 z hzZ]
      have hdist : ‖(C.Z k).A z - mkPoint d x sHi‖ < ε := by
        have h1 := Metric.mem_ball.mp hzB
        rw [← (C.Z k).A.dist_map, AffineIsometryEquiv.apply_symm_apply, dist_eq_norm] at h1
        exact h1
      have hdx : ‖projBase d ((C.Z k).A z) - x‖ < ε := by
        have h1 := norm_projBase_le d ((C.Z k).A z - mkPoint d x sHi)
        rw [projBase_sub, projBase_mkPoint] at h1; linarith
      have hdt : |projLast d ((C.Z k).A z) - sHi| < ε := by
        have h1 := abs_projLast_le d ((C.Z k).A z - mkPoint d x sHi)
        rw [projLast_sub, projLast_mkPoint] at h1; linarith
      have hlip := (C.hLip k).dist_le_mul _ ((mem_coordCylinder_iff (C.Z k) z).mp hzZ).1 x hxZ
      rw [Real.dist_eq, dist_eq_norm] at hlip
      have hlip2 := (abs_le.mp hlip).2
      have hdt1 := (abs_lt.mp hdt).1
      dsimp only [sHi] at hdt1
      nlinarith [show (0 : ℝ) ≤ (C.L : ℝ) from C.L.2]
    have h1 : chartMoll (C.Z k) D ε x sHi = 1 := mollInd_eq_one_of_ball_subset d hε hballD
    have h2 := chartMoll_monotone_s hD C k hε hεδ hx hsHi_abs hs_abs hge
    linarith [cLevel_lt_one d C.L]

lemma chartGraph_mem_approxDomain_iff {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεm : ε < C.epsMax hN) {y : Rn (d + 1)} (hy : y ∈ (C.Zstar k).set) :
    y ∈ approxDomain C ε ↔
      chartGraph hD C hN k hε hεm (projBase d ((C.Zstar k).A y)) < projLast d ((C.Zstar k).A y) := by
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  set x := projBase d ((C.Zstar k).A y)
  set t := projLast d ((C.Zstar k).A y)
  have hx : x ∈ Metric.ball 0 (C.Zstar k).r := (mem_coordCylinder_iff (C.Zstar k) y).mp hy |>.1
  have ht : |t| < (C.Zstar k).h := (mem_coordCylinder_iff (C.Zstar k) y).mp hy |>.2
  have hy_eq : (C.Z k).A.symm (mkPoint d x t) = y := by
    rw [← C.hA k]; simp [x, t]
  have hcm_eq : mollInd d D ε y = chartMoll (C.Z k) D ε x t := by
    unfold chartMoll; rw [hy_eq]
  obtain ⟨hs_abs, hs_eq⟩ := chartGraph_spec hD C hN k hε hεm hx
  change cLevel d C.L < mollInd d D ε y ↔ chartGraph hD C hN k hε hεm x < t
  rw [hcm_eq]
  constructor
  · intro hlt
    by_contra hle; push Not at hle
    have h1 := chartMoll_monotone_s hD C k hε hεδ hx ht hs_abs hle
    linarith
  · intro hlt
    have h1 := chartMoll_strict_at hD C k hε hεδ hx hs_abs ht hlt
      (Or.inl ⟨hs_eq ▸ cLevel_pos d C.L, hs_eq ▸ cLevel_lt_one d C.L⟩)
    linarith

/-- Smoothness (`C^∞`) and exact Fréchet derivative formula for `chartGraph`. -/
lemma contDiffOn_and_fderiv_chartGraph {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεm : ε < C.epsMax hN) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chartGraph hD C hN k hε hεm) (Metric.ball 0 (C.Zstar k).r) ∧
    ∀ x ∈ Metric.ball 0 (C.Zstar k).r,
      let s := chartGraph hD C hN k hε hεm x
      let denom := ∫ w' : Rn d, moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε))
      0 < denom ∧
      fderiv ℝ (chartGraph hD C hN k hε hεm) x =
        denom⁻¹ • ∫ w' : Rn d,
          moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε)) • fderiv ℝ (C.φ k) (x - ε • w') := by
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  let g : Rn d × ℝ → ℝ := fun p => chartMoll (C.Z k) D ε p.1 p.2
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_chartMoll hD (C.Z k) hε
  let G : Rn d × ℝ → Rn d × ℝ := fun p => (p.1, g p)
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_fst.prodMk hg_smooth
  have hpoint : ∀ x₀ ∈ Metric.ball 0 (C.Zstar k).r,
      ContDiffAt ℝ (⊤ : ℕ∞) (chartGraph hD C hN k hε hεm) x₀ ∧
      let s₀ := chartGraph hD C hN k hε hεm x₀
      let denom := ∫ w' : Rn d, moll d (mkPoint d w' ((s₀ - C.φ k (x₀ - ε • w')) / ε))
      0 < denom ∧
      fderiv ℝ (chartGraph hD C hN k hε hεm) x₀ =
        denom⁻¹ • ∫ w' : Rn d,
          moll d (mkPoint d w' ((s₀ - C.φ k (x₀ - ε • w')) / ε)) • fderiv ℝ (C.φ k) (x₀ - ε • w') := by
    intro x₀ hx₀
    set s₀ := chartGraph hD C hN k hε hεm x₀
    obtain ⟨hs₀_abs, hs₀_eq⟩ := chartGraph_spec hD C hN k hε hεm hx₀
    have hy₀Zstar : (C.Z k).A.symm (mkPoint d x₀ s₀) ∈ (C.Zstar k).set := by
      rw [mem_coordCylinder_iff, C.hA k, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint,
        projLast_mkPoint]
      exact ⟨hx₀, hs₀_abs⟩
    have hball_nhds : ∃ δ > 0, ∀ p ∈ Metric.ball (x₀, s₀) δ,
        Metric.ball ((C.Z k).A.symm (mkPoint d p.1 p.2)) ε ⊆ (C.Z k).set := by
      have hopen : IsOpen ((fun p : Rn d × ℝ => (C.Z k).A.symm (mkPoint d p.1 p.2)) ⁻¹' (C.Zstar k).set) :=
        (isOpen_coordCylinder_set (C.Zstar k)).preimage
          ((C.Z k).A.symm.continuous.comp (continuous_mkPoint d))
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen (x₀, s₀) hy₀Zstar
      refine ⟨δ, hδ, fun p hp => ?_⟩
      exact (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans (C.hball_Zstar k _ (hsub hp))
    obtain ⟨δ, hδ, hball_p⟩ := hball_nhds
    have hball_s : ∃ δ' > 0, ∀ s ∈ Metric.ball s₀ δ',
        Metric.ball ((C.Z k).A.symm (mkPoint d x₀ s)) ε ⊆ (C.Z k).set :=
      ⟨δ, hδ, fun s hs => hball_p (x₀, s) (by simpa [Metric.mem_ball, Prod.dist_eq, hδ] using hs)⟩
    have hball_x : ∃ δ' > 0, ∀ x ∈ Metric.ball x₀ δ',
        Metric.ball ((C.Z k).A.symm (mkPoint d x s₀)) ε ⊆ (C.Z k).set :=
      ⟨δ, hδ, fun x hx => hball_p (x, s₀) (by simpa [Metric.mem_ball, Prod.dist_eq, hδ] using hx)⟩
    set denom := ∫ w' : Rn d, moll d (mkPoint d w' ((s₀ - C.φ k (x₀ - ε • w')) / ε))
    set num := ∫ w' : Rn d,
      moll d (mkPoint d w' ((s₀ - C.φ k (x₀ - ε • w')) / ε)) • fderiv ℝ (C.φ k) (x₀ - ε • w')
    have hdenom_pos : 0 < denom := chartMoll_ds_pos_of_lt_one hD (C.hchart k) hε
      (hball_p (x₀, s₀) (Metric.mem_ball_self hδ))
      (hs₀_eq ▸ cLevel_pos d C.L) (hs₀_eq ▸ cLevel_lt_one d C.L)
    set a : ℝ := ε⁻¹ * denom
    have ha_pos : 0 < a := mul_pos (inv_pos.mpr hε) hdenom_pos
    set Lx : Rn d →L[ℝ] ℝ := (-(ε⁻¹)) • num
    have hds : HasDerivAt (fun s => g (x₀, s)) a s₀ :=
      hasDerivAt_chartMoll_s hD (C.hchart k) hε hball_s
    have hdx : HasFDerivAt (fun x => g (x, s₀)) Lx x₀ :=
      hasFDerivAt_chartMoll_x hD (C.hchart k) (C.hLip k) hε hball_x
    -- Assemble total derivative `Dg` of `g` at `(x₀, s₀)`
    let Dg : Rn d × ℝ →L[ℝ] ℝ := Lx.comp (ContinuousLinearMap.fst ℝ (Rn d) ℝ) +
      a • ContinuousLinearMap.snd ℝ (Rn d) ℝ
    have hg_fderiv : HasFDerivAt g Dg (x₀, s₀) := by
      have hdiff := (hg_smooth.differentiable (by simp)).differentiableAt (x := (x₀, s₀))
      have heq : fderiv ℝ g (x₀, s₀) = Dg := by
        refine ContinuousLinearMap.ext fun p => ?_
        rcases p with ⟨dx, ds⟩
        have h1 : fderiv ℝ g (x₀, s₀) (dx, 0) = Lx dx := by
          have hc := hdiff.hasFDerivAt.comp x₀
            ((hasFDerivAt_id (𝕜 := ℝ) x₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) s₀ x₀))
          have hu := hc.unique hdx
          have := congrArg (fun L : Rn d →L[ℝ] ℝ => L dx) hu
          simpa using this
        have h2 : fderiv ℝ g (x₀, s₀) (0, ds) = a * ds := by
          have hc := hdiff.hasFDerivAt.comp s₀
            ((hasFDerivAt_const (𝕜 := ℝ) x₀ s₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) s₀))
          have hu := (hc.hasDerivAt).unique hds
          have hmul : fderiv ℝ g (x₀, s₀) (0, 1) = a := by simpa using hu
          have hsm : (0, ds) = ds • ((0 : Rn d), (1 : ℝ)) := by simp
          rw [hsm, map_smul, hmul, smul_eq_mul, mul_comm]
        have hsplit : (dx, ds) = (dx, (0 : ℝ)) + ((0 : Rn d), ds) := by simp
        rw [hsplit, map_add, h1, h2]
        simp [Dg, smul_eq_mul]
      rw [← heq]
      exact hdiff.hasFDerivAt
    -- Build explicit ContinuousLinearEquiv `eDG` for `DF(x₀, s₀)`
    let eDG : (Rn d × ℝ) ≃L[ℝ] (Rn d × ℝ) :=
      { toFun := fun p => (p.1, Lx p.1 + a * p.2)
        map_add' := fun p q => by ext <;> simp [map_add]; ring
        map_smul' := fun c p => by ext <;> simp [map_smul]; ring
        invFun := fun p => (p.1, a⁻¹ * (p.2 - Lx p.1))
        left_inv := fun p => by ext <;> simp [ha_pos.ne']
        right_inv := fun p => by ext <;> simp [mul_sub, mul_inv_cancel_left₀ ha_pos.ne']
        continuous_toFun := continuous_fst.prodMk
          ((Lx.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd))
        continuous_invFun := continuous_fst.prodMk
          (continuous_const.mul (continuous_snd.sub (Lx.continuous.comp continuous_fst))) }
    have hG_fderiv : HasFDerivAt G eDG.toContinuousLinearMap (x₀, s₀) := by
      have h1 : HasFDerivAt (fun p : Rn d × ℝ => (p.1, g p))
          ((ContinuousLinearMap.fst ℝ (Rn d) ℝ).prod Dg) (x₀, s₀) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := Rn d) (F := ℝ)).prodMk hg_fderiv
      have heq : (ContinuousLinearMap.fst ℝ (Rn d) ℝ).prod Dg = eDG.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext
        rintro ⟨dx, ds⟩
        exact Prod.ext rfl (by simp [eDG, Dg, smul_eq_mul])
      rwa [heq] at h1
    have hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) G (x₀, s₀) := hG_smooth.contDiffAt
    have hne0 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    set Ginv := hG_cd.localInverse hG_fderiv hne0
    have hGinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) Ginv (G (x₀, s₀)) := hG_cd.to_localInverse hG_fderiv hne0
    have hG_val : G (x₀, s₀) = (x₀, cLevel d C.L) := Prod.ext rfl hs₀_eq
    have hGinv_val : Ginv (x₀, cLevel d C.L) = (x₀, s₀) := by
      rw [← hG_val]; exact hG_cd.localInverse_apply_image hG_fderiv hne0
    have hright := (hG_cd.hasStrictFDerivAt' hG_fderiv hne0).eventually_right_inverse
    rw [hG_val] at hright hGinv_cd
    -- For `x` near `x₀`, `chartGraph x = (Ginv (x, cLevel d C.L)).2`
    have hev_graph : chartGraph hD C hN k hε hεm =ᶠ[𝓝 x₀] fun x => (Ginv (x, cLevel d C.L)).2 := by
      have hcont_inv0 : ContinuousAt (fun x : Rn d => Ginv (x, cLevel d C.L)) x₀ :=
        ContinuousAt.comp (g := Ginv) (f := fun x : Rn d => (x, cLevel d C.L)) hGinv_cd.continuousAt
          (continuousAt_id.prodMk continuousAt_const)
      have hcont_inv : ContinuousAt (fun x : Rn d => (Ginv (x, cLevel d C.L)).2) x₀ :=
        continuous_snd.continuousAt.comp hcont_inv0
      have hnhds1 : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball (0 : Rn d) (C.Zstar k).r :=
        Metric.isOpen_ball.mem_nhds hx₀
      have hnhds2 : ∀ᶠ x in 𝓝 x₀, |(Ginv (x, cLevel d C.L)).2| < (C.Zstar k).h := by
        have hopen : IsOpen {t : ℝ | |t| < (C.Zstar k).h} := isOpen_lt continuous_abs continuous_const
        have h0 : (Ginv (x₀, cLevel d C.L)).2 ∈ {t : ℝ | |t| < (C.Zstar k).h} := by
          rw [hGinv_val]; exact hs₀_abs
        exact hcont_inv.preimage_mem_nhds (hopen.mem_nhds h0)
      have hnhds3 : ∀ᶠ x in 𝓝 x₀, G (Ginv (x, cLevel d C.L)) = (x, cLevel d C.L) :=
        (continuousAt_id.prodMk continuousAt_const).eventually hright
      filter_upwards [hnhds1, hnhds2, hnhds3] with x hx habs hGeq
      have h1 : (Ginv (x, cLevel d C.L)).1 = x := congrArg Prod.fst hGeq
      have h2 : g (x, (Ginv (x, cLevel d C.L)).2) = cLevel d C.L := by
        have h := congrArg Prod.snd hGeq
        dsimp only [G] at h
        have hpair : Ginv (x, cLevel d C.L) = (x, (Ginv (x, cLevel d C.L)).2) := Prod.ext h1 rfl
        rwa [hpair] at h
      exact (chartGraph_unique hD C hN k hε hεm hx habs h2).symm
    have hcd_x₀ : ContDiffAt ℝ (⊤ : ℕ∞) (chartGraph hD C hN k hε hεm) x₀ :=
      (contDiffAt_snd.comp _ (hGinv_cd.comp x₀ (contDiffAt_id.prodMk contDiffAt_const))).congr_of_eventuallyEq
        hev_graph
    -- Compute `fderiv ℝ chartGraph x₀` by chain rule on `g (x, chartGraph x) = cLevel`
    have hchain_eq : (fun x => g (x, chartGraph hD C hN k hε hεm x)) =ᶠ[𝓝 x₀] fun _ => cLevel d C.L := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₀] with x hx
      exact (chartGraph_spec hD C hN k hε hεm hx).2
    have hdiff_cg : DifferentiableAt ℝ (chartGraph hD C hN k hε hεm) x₀ :=
      hcd_x₀.differentiableAt (by simp)
    have hcomp_fd := hg_fderiv.comp x₀ ((hasFDerivAt_id x₀).prodMk hdiff_cg.hasFDerivAt)
    have hzero_fd : HasFDerivAt (fun _ : Rn d => cLevel d C.L) (0 : Rn d →L[ℝ] ℝ) x₀ :=
      hasFDerivAt_const (cLevel d C.L) x₀
    have hzero_fd' : HasFDerivAt (fun x => g (x, chartGraph hD C hN k hε hεm x))
        (0 : Rn d →L[ℝ] ℝ) x₀ :=
      hzero_fd.congr_of_eventuallyEq hchain_eq
    have hu_fd := hcomp_fd.unique hzero_fd'
    have hfderiv_eq : fderiv ℝ (chartGraph hD C hN k hε hεm) x₀ = denom⁻¹ • num := by
      ext v
      have hv := congrArg (fun L : Rn d →L[ℝ] ℝ => L v) hu_fd
      have hv1 : Lx v + a * fderiv ℝ (chartGraph hD C hN k hε hεm) x₀ v = 0 := by
        simpa [Dg, smul_eq_mul] using hv
      have hLx : Lx v = -(ε⁻¹) * num v := by simp [Lx]
      have ha : a = ε⁻¹ * denom := rfl
      rw [hLx, ha] at hv1
      have hsolve : fderiv ℝ (chartGraph hD C hN k hε hεm) x₀ v = denom⁻¹ * num v := by
        have hεne : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
        have hdne : denom ≠ 0 := hdenom_pos.ne'
        have h1 : ε⁻¹ * (denom * fderiv ℝ (chartGraph hD C hN k hε hεm) x₀ v - num v) = 0 := by
          linarith
        have h2 : denom * fderiv ℝ (chartGraph hD C hN k hε hεm) x₀ v - num v = 0 :=
          (mul_eq_zero.mp h1).resolve_left hεne
        field_simp [hdne]
        linarith
      simpa [smul_eq_mul] using hsolve
    exact ⟨hcd_x₀, hdenom_pos, hfderiv_eq⟩
  exact ⟨fun x hx => (hpoint x hx).1.contDiffWithinAt, fun x hx => (hpoint x hx).2⟩

/-- Exact gradient `L^∞` bound `‖∇ φ_{k, ε}(x)‖ ≤ ‖∇ φ_k‖_{L^∞(B(0, Z.r))}`! -/
lemma norm_fderiv_chartGraph_le {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεm : ε < C.epsMax hN) {x : Rn d} (hx : x ∈ Metric.ball 0 (C.Zstar k).r) :
    ENNReal.ofReal ‖fderiv ℝ (chartGraph hD C hN k hε hεm) x‖ ≤
      eLpNorm (fun y => fderiv ℝ (C.φ k) y) ⊤ (volume.restrict (Metric.ball 0 (C.Z k).r)) := by
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  obtain ⟨_, hfd_all⟩ := contDiffOn_and_fderiv_chartGraph hD C hN k hε hεm
  obtain ⟨hdenom_pos, hfd_eq⟩ := hfd_all x hx
  set s := chartGraph hD C hN k hε hεm x
  obtain ⟨hs_abs, _⟩ := chartGraph_spec hD C hN k hε hεm hx
  set μr : Measure (Rn d) := volume.restrict (Metric.ball 0 (C.Z k).r)
  set M_enn : ℝ≥0∞ := eLpNorm (fun y => fderiv ℝ (C.φ k) y) ⊤ μr
  -- If `M_enn = ⊤`, the inequality is trivial; otherwise `M := M_enn.toReal` bounds `‖fderiv φ‖` a.e.
  by_cases htop : M_enn = ⊤
  · rw [htop]; exact le_top
  · set M : ℝ := M_enn.toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hM_eq : ENNReal.ofReal M = M_enn := ENNReal.ofReal_toReal htop
    rw [← hM_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    -- For a.e. `z ∈ B(0, Z.r)`, `‖fderiv ℝ (C.φ k) z‖ ≤ M`
    have hae_z : ∀ᵐ z ∂volume, z ∈ Metric.ball 0 (C.Z k).r → ‖fderiv ℝ (C.φ k) z‖ ≤ M := by
      have h1 : ∀ᵐ z ∂μr, ‖fderiv ℝ (C.φ k) z‖ₑ ≤ M_enn := ae_le_eLpNormEssSup
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at h1
      filter_upwards [h1] with z hz hzm
      have h2 := hz hzm
      rw [← hM_eq, ← ofReal_norm_eq_enorm] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp h2
    have hmp_aff : Measure.QuasiMeasurePreserving (fun w' : Rn d => x - ε • w') volume volume := by
      have h1 : Measure.QuasiMeasurePreserving (fun w' : Rn d => (-ε) • w') volume volume :=
        Measure.quasiMeasurePreserving_smul volume (neg_ne_zero.mpr hε.ne')
      have h2 : Measure.QuasiMeasurePreserving (fun z : Rn d => x + z) volume volume :=
        (MeasureTheory.measurePreserving_add_left volume x).quasiMeasurePreserving
      have heq : (fun w' : Rn d => x - ε • w') = (fun z => x + z) ∘ (fun w' => (-ε) • w') := by
        ext w'; simp [sub_eq_add_neg]
      rw [heq]; exact h2.comp h1
    have hmaps : ∀ w' ∈ Metric.ball (0 : Rn d) 1, x - ε • w' ∈ Metric.ball 0 (C.Z k).r := by
      intro w' hw'
      have hyZstar : (C.Z k).A.symm (mkPoint d x s) ∈ (C.Zstar k).set := by
        rw [mem_coordCylinder_iff, C.hA k, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint,
          projLast_mkPoint]
        exact ⟨hx, hs_abs⟩
      have hballZ : Metric.ball ((C.Z k).A.symm (mkPoint d x s)) ε ⊆ (C.Z k).set :=
        (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans (C.hball_Zstar k _ hyZstar)
      have hwB : (C.Z k).A.symm (mkPoint d (x - ε • w') s) ∈ Metric.ball ((C.Z k).A.symm (mkPoint d x s)) ε := by
        rw [Metric.mem_ball, (C.Z k).A.symm.dist_map, dist_eq_norm, ← mkPoint_sub, sub_self,
          sub_sub_cancel_left, norm_mkPoint]
        simp only [norm_neg, norm_smul, Real.norm_of_nonneg hε.le, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (mul_nonneg hε.le (norm_nonneg w'))]
        have : ‖w'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        have hmul := mul_lt_mul_of_pos_left this hε
        linarith
      exact (mem_coordCylinder_mkPoint (C.Z k) _ _).mp (hballZ hwB) |>.1
    set denom := ∫ w' : Rn d, moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε))
    have hint_denom : Integrable (fun w' : Rn d =>
        moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε))) volume := by
      have heq : (fun w' : Rn d => moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε))) =
          Set.indicator (Metric.ball (0 : Rn d) 1)
            (fun w' => moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε))) := by
        ext w'
        by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
        · rw [Set.indicator_of_mem hw']
        · rw [Set.indicator_of_notMem hw']
          have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
          exact moll_mkPoint_zero_of_one_le_norm d (Or.inl hge)
      have hcont : ContinuousOn (fun w' : Rn d => moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε)))
          (Metric.ball 0 1) :=
        (contDiff_moll d).continuous.continuousOn.comp
          ((continuous_mkPoint d).continuousOn.comp
            (continuousOn_id.prodMk ((continuousOn_const.sub ((C.hLip k).continuousOn.comp
              (continuous_const.sub (continuous_const_smul ε)).continuousOn hmaps)).div_const ε))
            (fun _ _ => Set.mem_univ _))
          (fun _ _ => Set.mem_univ _)
      have hmeas : AEStronglyMeasurable
          (fun w' : Rn d => moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε))) volume := by
        rw [heq]
        exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          (hcont.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
      have hbdd : Integrable (Set.indicator (Metric.closedBall (0 : Rn d) 1) (fun _ => mollMax d)) volume :=
        (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
      refine hbdd.mono' hmeas (Filter.Eventually.of_forall fun w' => ?_)
      by_cases hw' : w' ∈ Metric.closedBall (0 : Rn d) 1
      · rw [Set.indicator_of_mem hw', Real.norm_of_nonneg (moll_nonneg d _)]
        exact moll_le_mollMax d _
      · rw [Set.indicator_of_notMem hw']
        have hge : 1 ≤ ‖w'‖ := by
          have : ¬ ‖w'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw'
          linarith
        rw [moll_mkPoint_zero_of_one_le_norm d (Or.inl hge), norm_zero]
    rw [hfd_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdenom_pos.le)]
    have hnorm_le : ‖∫ w' : Rn d,
        moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε)) • fderiv ℝ (C.φ k) (x - ε • w')‖ ≤
        ∫ w' : Rn d, moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε)) * M := by
      refine norm_integral_le_of_norm_le (hint_denom.mul_const M) ?_
      filter_upwards [hmp_aff.ae hae_z] with w' hw'
      rw [norm_smul, Real.norm_of_nonneg (moll_nonneg d _)]
      by_cases hw1 : w' ∈ Metric.ball (0 : Rn d) 1
      · exact mul_le_mul_of_nonneg_left (hw' (hmaps w' hw1)) (moll_nonneg d _)
      · have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw1
        rw [moll_mkPoint_zero_of_one_le_norm d (Or.inl hge), zero_mul, zero_mul]
    rw [integral_mul_const] at hnorm_le
    calc denom⁻¹ * ‖∫ w' : Rn d,
            moll d (mkPoint d w' ((s - C.φ k (x - ε • w')) / ε)) • fderiv ℝ (C.φ k) (x - ε • w')‖
        ≤ denom⁻¹ * (denom * M) := mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hdenom_pos.le)
      _ = M := inv_mul_cancel_left₀ hdenom_pos.ne' M

/-- If `f` is `L`-Lipschitz on an open set `U`, then `‖fderiv ℝ f x‖ ≤ L` for every `x ∈ U`. -/
lemma norm_fderiv_le_of_lipschitzOnWith {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : ℝ≥0} {U : Set E}
    (hU : IsOpen U) (hLip : LipschitzOnWith L f U) {x : E} (hx : x ∈ U) :
    ‖fderiv ℝ f x‖ ≤ L := by
  by_cases hd : DifferentiableAt ℝ f x
  · refine ContinuousLinearMap.opNorm_le_bound _ L.2 fun v => ?_
    have hline : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
      have hd' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
      exact hd'.comp_hasDerivAt (0 : ℝ) h1
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hline
      have h' := h.mono_left (nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht))
      refine h'.congr' (Filter.Eventually.of_forall fun t => ?_)
      simp [slope, vsub_eq_sub]
    have hnorm_tend : Tendsto (fun t : ℝ => ‖t⁻¹ • (f (x + t • v) - f x)‖) (𝓝[>] 0)
        (𝓝 ‖fderiv ℝ f x v‖) := hslope.norm
    have hev_le : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t⁻¹ • (f (x + t • v) - f x)‖ ≤ (L : ℝ) * ‖v‖ := by
      have hcont : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ U :=
        hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t htU htpos
      have ht0 : (0 : ℝ) < t := htpos
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
      have hlip := hLip.dist_le_mul (x + t • v) htU x hx
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht0.le] at hlip
      rw [inv_mul_le_iff₀ ht0]
      linarith
    exact le_of_tendsto hnorm_tend hev_le
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]; exact L.2

/-- Pointwise a.e. gradient convergence along ANY `y_j` within `K * ε_j` of `x`!
This simultaneously handles `y_j = x` (Part (iii)) and `y_j = Ψ_j(x)` (Parts (iv) and (v)). -/
lemma tendsto_fderiv_chartGraph_ae_near {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N)
    {ε : ℕ → ℝ} (hε_pos : ∀ j, 0 < ε j) (hε_max : ∀ j, ε j < C.epsMax hN)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball 0 (C.Zstar k).r)),
      ∀ (y : ℕ → Rn d), (∀ j, y j ∈ Metric.ball 0 (C.Zstar k).r) →
        (∀ j, ‖y j - x‖ ≤ K * ε j) →
        Tendsto (fun j => fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_max j)) (y j))
          atTop (𝓝 (fderiv ℝ (C.φ k) x)) := by
  obtain ⟨c₀, hc₀, hds_lb⟩ := exists_chartMoll_ds_lower_bound d C.L
  -- Local integrability of `Set.indicator (ball 0 Z.r) (fderiv ℝ (C.φ k))`
  let F : Rn d → Rn d →L[ℝ] ℝ :=
    Set.indicator (Metric.ball 0 (C.Z k).r) (fderiv ℝ (C.φ k))
  have hF_locInt : LocallyIntegrable F volume := by
    have hmeas : Measurable F :=
      (measurable_fderiv ℝ (f := C.φ k)).indicator Metric.isOpen_ball.measurableSet
    have hae_le : ∀ᵐ z ∂volume, ‖F z‖ ≤ (C.L : ℝ) := by
      filter_upwards with z
      by_cases hzm : z ∈ Metric.ball (0 : Rn d) (C.Z k).r
      · rw [show F z = fderiv ℝ (C.φ k) z from Set.indicator_of_mem hzm _]
        exact norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (C.hLip k) hzm
      · rw [show F z = 0 from Set.indicator_of_notMem hzm _, norm_zero]
        exact C.L.2
    intro z
    refine ⟨Metric.closedBall z 1, Metric.closedBall_mem_nhds z zero_lt_one, ?_⟩
    exact (integrableOn_const (C := (C.L : ℝ)) (hs := measure_closedBall_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable (ae_restrict_of_ae hae_le)
  -- Apply Besicovitch Lebesgue differentiation theorem to `F`!
  have hLDT := (Besicovitch.vitaliFamily (volume : Measure (Rn d))).ae_tendsto_average_norm_sub hF_locInt
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  filter_upwards [hLDT] with x hx_ldt hx_ball
  intro y hy_ball hy_near
  have hxZ : x ∈ Metric.ball (0 : Rn d) (C.Z k).r := by
    rw [Metric.mem_ball, dist_zero_right] at hx_ball ⊢
    rw [C.hr k] at hx_ball; linarith [(C.Z k).hr]
  have hFx : F x = fderiv ℝ (C.φ k) x := Set.indicator_of_mem hxZ _
  -- From `hx_ldt`, the average of `‖F z - F x‖` on `closedBall x ((K + 1) * ε j)` tends to `0`
  have hrad_tend : Tendsto (fun j => (K + 1) * ε j) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun j => mul_pos (by linarith) (hε_pos j)⟩
    simpa using hε_lim.const_mul (K + 1)
  have havg_tend : Tendsto (fun j => ⨍ z in Metric.closedBall x ((K + 1) * ε j), ‖F z - F x‖)
      atTop (𝓝 0) :=
    (hx_ldt.comp (Besicovitch.tendsto_filterAt volume x)).comp hrad_tend
  -- Bound `‖fderiv chartGraph (y j) - F x‖` by `C_const * (average on closedBall x ((K + 1) * ε j))`
  set Cconst : ℝ := (mollMax d / c₀) * (K + 1) ^ d * volume.real (Metric.ball (0 : Rn d) 1)
  have hbound : ∀ j,
      ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_max j)) (y j) - F x‖ ≤
        Cconst * ⨍ z in Metric.closedBall x ((K + 1) * ε j), ‖F z - F x‖ := by
    intro j
    have hεδ : ε j < C.δ₀ :=
      lt_of_lt_of_le (hε_max j) (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
    obtain ⟨_, hfd_all⟩ := contDiffOn_and_fderiv_chartGraph hD C hN k (hε_pos j) (hε_max j)
    obtain ⟨hdenom_pos, hfd_eq⟩ := hfd_all (y j) (hy_ball j)
    set sj := chartGraph hD C hN k (hε_pos j) (hε_max j) (y j)
    obtain ⟨hsj_abs, hsj_eq⟩ := chartGraph_spec hD C hN k (hε_pos j) (hε_max j) (hy_ball j)
    have hsj_gt : C.φ k (y j) < sj := (chartGraph_bounds hD C hN k (hε_pos j) (hε_max j) (hy_ball j)).1
    have hyZstar : (C.Z k).A.symm (mkPoint d (y j) sj) ∈ (C.Zstar k).set := by
      rw [mem_coordCylinder_iff, C.hA k, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint,
        projLast_mkPoint]
      exact ⟨hy_ball j, hsj_abs⟩
    have hballZ : Metric.ball ((C.Z k).A.symm (mkPoint d (y j) sj)) (ε j) ⊆ (C.Z k).set :=
      (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans (C.hball_Zstar k _ hyZstar)
    set denom := ∫ w' : Rn d, moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j))
    have hc₀_le : c₀ ≤ denom := hds_lb hD (C.hchart k) (C.hLip k) (hε_pos j) hballZ hsj_gt hsj_eq
    have hmaps : ∀ w' ∈ Metric.ball (0 : Rn d) 1, y j - ε j • w' ∈ Metric.ball 0 (C.Z k).r := by
      intro w' hw'
      have hwB : (C.Z k).A.symm (mkPoint d (y j - ε j • w') sj) ∈
          Metric.ball ((C.Z k).A.symm (mkPoint d (y j) sj)) (ε j) := by
        rw [Metric.mem_ball, (C.Z k).A.symm.dist_map, dist_eq_norm, ← mkPoint_sub, sub_self,
          sub_sub_cancel_left, norm_mkPoint]
        simp only [norm_neg, norm_smul, Real.norm_of_nonneg (hε_pos j).le, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_sq (mul_nonneg (hε_pos j).le (norm_nonneg w'))]
        have : ‖w'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        have hmul := mul_lt_mul_of_pos_left this (hε_pos j)
        linarith
      exact (mem_coordCylinder_mkPoint (C.Z k) _ _).mp (hballZ hwB) |>.1
    have hint_denom : Integrable (fun w' : Rn d =>
        moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j))) volume := by
      have heq : (fun w' : Rn d => moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j))) =
          Set.indicator (Metric.ball (0 : Rn d) 1)
            (fun w' => moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j))) := by
        ext w'
        by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
        · rw [Set.indicator_of_mem hw']
        · rw [Set.indicator_of_notMem hw']
          have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
          exact moll_mkPoint_zero_of_one_le_norm d (Or.inl hge)
      have hcont : ContinuousOn (fun w' : Rn d => moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)))
          (Metric.ball 0 1) :=
        (contDiff_moll d).continuous.continuousOn.comp
          ((continuous_mkPoint d).continuousOn.comp
            (continuousOn_id.prodMk ((continuousOn_const.sub ((C.hLip k).continuousOn.comp
              (continuous_const.sub (continuous_const_smul (ε j))).continuousOn hmaps)).div_const (ε j)))
            (fun _ _ => Set.mem_univ _))
          (fun _ _ => Set.mem_univ _)
      have hmeas : AEStronglyMeasurable
          (fun w' : Rn d => moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j))) volume := by
        rw [heq]
        exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          (hcont.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
      have hbdd : Integrable (Set.indicator (Metric.closedBall (0 : Rn d) 1) (fun _ => mollMax d)) volume :=
        (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
      refine hbdd.mono' hmeas (Filter.Eventually.of_forall fun w' => ?_)
      by_cases hw' : w' ∈ Metric.closedBall (0 : Rn d) 1
      · rw [Set.indicator_of_mem hw', Real.norm_of_nonneg (moll_nonneg d _)]
        exact moll_le_mollMax d _
      · rw [Set.indicator_of_notMem hw']
        have hge : 1 ≤ ‖w'‖ := by
          have : ¬ ‖w'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw'
          linarith
        rw [moll_mkPoint_zero_of_one_le_norm d (Or.inl hge), norm_zero]
    -- Rewrite `fderiv chartGraph (y j) - F x = denom⁻¹ • ∫ w', moll(...) • (F (y j - ε j • w') - F x)`
    have hdiff_eq : fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_max j)) (y j) - F x =
        denom⁻¹ • ∫ w' : Rn d,
          moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) •
            (F (y j - ε j • w') - F x) := by
      have hint_num : Integrable (fun w' : Rn d =>
          moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) • F (y j - ε j • w')) volume := by
        have hmeas_F : Measurable (fun w' : Rn d => F (y j - ε j • w')) :=
          ((measurable_fderiv ℝ (f := C.φ k)).indicator Metric.isOpen_ball.measurableSet).comp
            (continuous_const.sub (continuous_const_smul (ε j))).measurable
        refine (hint_denom.mul_const (C.L : ℝ)).mono'
          (hint_denom.aestronglyMeasurable.smul hmeas_F.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun w' => ?_)
        rw [norm_smul, Real.norm_of_nonneg (moll_nonneg d _)]
        refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg d _)
        by_cases hzm : y j - ε j • w' ∈ Metric.ball (0 : Rn d) (C.Z k).r
        · rw [show F (y j - ε j • w') = fderiv ℝ (C.φ k) (y j - ε j • w') from Set.indicator_of_mem hzm _]
          exact norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (C.hLip k) hzm
        · rw [show F (y j - ε j • w') = 0 from Set.indicator_of_notMem hzm _, norm_zero]
          exact C.L.2
      have hint_const : Integrable (fun w' : Rn d =>
          moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) • F x) volume :=
        hint_denom.smul_const (F x)
      have hnum_eq : ∫ w' : Rn d,
          moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) • fderiv ℝ (C.φ k) (y j - ε j • w') =
          ∫ w' : Rn d,
          moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) • F (y j - ε j • w') := by
        congr 1; ext w'
        by_cases hw1 : w' ∈ Metric.ball (0 : Rn d) 1
        · rw [show F (y j - ε j • w') = fderiv ℝ (C.φ k) (y j - ε j • w') from
            Set.indicator_of_mem (hmaps w' hw1) _]
        · have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw1
          rw [moll_mkPoint_zero_of_one_le_norm d (Or.inl hge), zero_smul, zero_smul]
      rw [hfd_eq, hnum_eq]
      have hsub_int : ∫ w' : Rn d,
          moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) • (F (y j - ε j • w') - F x) =
          (∫ w' : Rn d, moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) • F (y j - ε j • w')) -
          denom • F x := by
        have h1 : (fun w' : Rn d => moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) •
            (F (y j - ε j • w') - F x)) =
            fun w' => moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) • F (y j - ε j • w') -
              moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) • F x := by
          funext w'
          exact smul_sub (moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)))
            (F (y j - ε j • w')) (F x)
        rw [h1, integral_sub hint_num hint_const, integral_smul_const]
      rw [hsub_int, smul_sub, inv_smul_smul₀ hdenom_pos.ne']
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdenom_pos.le)]
    have hint_norm_ball : Integrable (fun w' : Rn d =>
        Set.indicator (Metric.ball (0 : Rn d) 1) (fun u => ‖F (y j - ε j • u) - F x‖) w') volume := by
      have hsub_cb : (fun w' : Rn d => y j - ε j • w') '' Metric.ball (0 : Rn d) 1 ⊆
          Metric.closedBall x ((K + 1) * ε j) := by
        rintro z ⟨w', hw', rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hw1 : ‖w'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        have htri : ‖(y j - ε j • w') - x‖ ≤ ‖y j - x‖ + ‖ε j • w'‖ := by
          have : (y j - ε j • w') - x = (y j - x) - ε j • w' := by abel
          rw [this]; exact norm_sub_le _ _
        rw [norm_smul, Real.norm_of_nonneg (hε_pos j).le] at htri
        have := hy_near j
        have hmul := mul_lt_mul_of_pos_left hw1 (hε_pos j)
        linarith
      have hint_cb : IntegrableOn (fun z : Rn d => ‖F z - F x‖) (Metric.closedBall x ((K + 1) * ε j)) volume :=
        ((hF_locInt.sub (locallyIntegrable_const (F x))).integrableOn_isCompact (isCompact_closedBall _ _)).norm
      have hint_z : Integrable (Set.indicator (Metric.closedBall x ((K + 1) * ε j))
          (fun z => ‖F z - F x‖)) volume :=
        hint_cb.integrable_indicator measurableSet_closedBall
      have hcomp_int : Integrable (fun w' : Rn d =>
          Set.indicator (Metric.closedBall x ((K + 1) * ε j))
            (fun z => ‖F z - F x‖) (y j - ε j • w')) volume := by
        have h1 := hint_z.comp_add_left (y j)
        have h2 := h1.comp_smul (neg_ne_zero.mpr (hε_pos j).ne')
        refine h2.congr (Filter.Eventually.of_forall fun w' => ?_)
        simp [sub_eq_add_neg, add_comm]
      have hmeas_ind : AEStronglyMeasurable (fun w' : Rn d =>
          Set.indicator (Metric.ball (0 : Rn d) 1) (fun u => ‖F (y j - ε j • u) - F x‖) w') volume := by
        have hm : Measurable (fun u : Rn d => ‖F (y j - ε j • u) - F x‖) :=
          (((measurable_fderiv ℝ (f := C.φ k)).indicator Metric.isOpen_ball.measurableSet).comp
            (continuous_const.sub (continuous_const_smul (ε j))).measurable |>.sub measurable_const).norm
        exact (hm.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
      refine hcomp_int.mono' hmeas_ind (Filter.Eventually.of_forall fun w' => ?_)
      by_cases hw1 : w' ∈ Metric.ball (0 : Rn d) 1
      · have hmem_cb : y j - ε j • w' ∈ Metric.closedBall x ((K + 1) * ε j) := hsub_cb ⟨w', hw1, rfl⟩
        rw [Set.indicator_of_mem hw1, Set.indicator_of_mem hmem_cb, Real.norm_of_nonneg (norm_nonneg _)]
      · rw [Set.indicator_of_notMem hw1, norm_zero]
        by_cases hm : y j - ε j • w' ∈ Metric.closedBall x ((K + 1) * ε j)
        · rw [Set.indicator_of_mem hm]; exact norm_nonneg _
        · rw [Set.indicator_of_notMem hm]
    have hnorm_int_le : ‖∫ w' : Rn d,
        moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) • (F (y j - ε j • w') - F x)‖ ≤
        mollMax d * ∫ w' : Rn d,
          Set.indicator (Metric.ball (0 : Rn d) 1) (fun u => ‖F (y j - ε j • u) - F x‖) w' := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hint_norm_ball.const_mul (mollMax d))
        (Filter.Eventually.of_forall fun w' => ?_)
      rw [norm_smul, Real.norm_of_nonneg (moll_nonneg d _)]
      by_cases hw1 : w' ∈ Metric.ball (0 : Rn d) 1
      · rw [Set.indicator_of_mem hw1]
        exact mul_le_mul_of_nonneg_right (moll_le_mollMax d _) (norm_nonneg _)
      · have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw1
        rw [Set.indicator_of_notMem hw1, moll_mkPoint_zero_of_one_le_norm d (Or.inl hge),
          zero_mul, mul_zero]
    have hcov : ∫ w' : Rn d,
        Set.indicator (Metric.ball (0 : Rn d) 1) (fun u => ‖F (y j - ε j • u) - F x‖) w' ≤
        ((ε j) ^ d)⁻¹ * ∫ z in Metric.closedBall x ((K + 1) * ε j), ‖F z - F x‖ := by
      have hint_cb : Integrable (Set.indicator (Metric.closedBall x ((K + 1) * ε j))
          (fun z => ‖F z - F x‖)) volume :=
        IntegrableOn.integrable_indicator
          (((hF_locInt.sub (locallyIntegrable_const (F x))).integrableOn_isCompact
            (isCompact_closedBall _ _)).norm)
          measurableSet_closedBall
      have hcomp_int : Integrable (fun w' : Rn d =>
          Set.indicator (Metric.closedBall x ((K + 1) * ε j))
            (fun z => ‖F z - F x‖) (y j - ε j • w')) volume := by
        have h1 := hint_cb.comp_add_left (y j)
        have h2 := h1.comp_smul (neg_ne_zero.mpr (hε_pos j).ne')
        refine h2.congr (Filter.Eventually.of_forall fun w' => ?_)
        simp [sub_eq_add_neg, add_comm]
      have hle_pt : ∫ w' : Rn d,
          Set.indicator (Metric.ball (0 : Rn d) 1) (fun u => ‖F (y j - ε j • u) - F x‖) w' ≤
          ∫ w' : Rn d, Set.indicator (Metric.closedBall x ((K + 1) * ε j))
            (fun z => ‖F z - F x‖) (y j - ε j • w') := by
        refine integral_mono hint_norm_ball hcomp_int fun w' => ?_
        by_cases hw1 : w' ∈ Metric.ball (0 : Rn d) 1
        · have hmem_cb : y j - ε j • w' ∈ Metric.closedBall x ((K + 1) * ε j) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hw1' : ‖w'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw1
            have htri : ‖(y j - ε j • w') - x‖ ≤ ‖y j - x‖ + ‖ε j • w'‖ := by
              have : (y j - ε j • w') - x = (y j - x) - ε j • w' := by abel
              rw [this]; exact norm_sub_le _ _
            rw [norm_smul, Real.norm_of_nonneg (hε_pos j).le] at htri
            have := hy_near j
            have hmul := mul_lt_mul_of_pos_left hw1' (hε_pos j)
            linarith
          rw [Set.indicator_of_mem hw1, Set.indicator_of_mem hmem_cb]
        · rw [Set.indicator_of_notMem hw1]
          by_cases hm : y j - ε j • w' ∈ Metric.closedBall x ((K + 1) * ε j)
          · rw [Set.indicator_of_mem hm]; exact norm_nonneg _
          · rw [Set.indicator_of_notMem hm]
      have heq_cov : ∫ w' : Rn d, Set.indicator (Metric.closedBall x ((K + 1) * ε j))
          (fun z => ‖F z - F x‖) (y j - ε j • w') =
          ((ε j) ^ d)⁻¹ * ∫ z in Metric.closedBall x ((K + 1) * ε j), ‖F z - F x‖ := by
        have hrew : (fun w' : Rn d => Set.indicator (Metric.closedBall x ((K + 1) * ε j))
            (fun z => ‖F z - F x‖) (y j - ε j • w')) =
            fun w' => (fun z => Set.indicator (Metric.closedBall x ((K + 1) * ε j))
              (fun u => ‖F u - F x‖) (y j + z)) ((-ε j) • w') := by
          ext w'; simp [sub_eq_add_neg]
        rw [hrew, Measure.integral_comp_smul (μ := (volume : Measure (Rn d)))
          (f := fun z => Set.indicator (Metric.closedBall x ((K + 1) * ε j)) (fun u => ‖F u - F x‖) (y j + z))
          (-ε j)]
        have hdim : Module.finrank ℝ (Rn d) = d := by simp
        rw [hdim, abs_inv, abs_pow, abs_neg, abs_of_pos (hε_pos j), smul_eq_mul,
          integral_add_left_eq_self, integral_indicator measurableSet_closedBall]
      linarith
    have hvol : volume.real (Metric.closedBall x ((K + 1) * ε j)) =
        ((K + 1) * ε j) ^ d * volume.real (Metric.ball (0 : Rn d) 1) := by
      have hr : 0 < (K + 1) * ε j := mul_pos (by linarith) (hε_pos j)
      rw [Measure.real_def, Measure.real_def, Measure.addHaar_closedBall_center volume x,
        Measure.addHaar_closedBall volume (0 : Rn d) hr.le]
      have hdim : Module.finrank ℝ (Rn d) = d := by simp
      rw [hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    have havg_eq : ∫ z in Metric.closedBall x ((K + 1) * ε j), ‖F z - F x‖ =
        volume.real (Metric.closedBall x ((K + 1) * ε j)) *
          ⨍ z in Metric.closedBall x ((K + 1) * ε j), ‖F z - F x‖ := by
      rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀]
      exact (ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x
        (mul_pos (by linarith) (hε_pos j))).ne' measure_closedBall_lt_top.ne).ne'
    have hinv_le : denom⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hc₀_le
    calc denom⁻¹ * ‖∫ w' : Rn d,
            moll d (mkPoint d w' ((sj - C.φ k (y j - ε j • w')) / ε j)) • (F (y j - ε j • w') - F x)‖
        ≤ c₀⁻¹ * (mollMax d * (((ε j) ^ d)⁻¹ *
            ∫ z in Metric.closedBall x ((K + 1) * ε j), ‖F z - F x‖)) := by
          refine mul_le_mul hinv_le (le_trans hnorm_int_le
            (mul_le_mul_of_nonneg_left hcov (mollMax_pos d).le)) (norm_nonneg _)
            (inv_nonneg.mpr hc₀.le)
      _ = Cconst * ⨍ z in Metric.closedBall x ((K + 1) * ε j), ‖F z - F x‖ := by
          rw [havg_eq, hvol, mul_pow]
          have hεd : (ε j) ^ d ≠ 0 := pow_ne_zero d (hε_pos j).ne'
          dsimp only [Cconst]
          field_simp [hc₀.ne', hεd]
  rw [← hFx]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) hbound ?_
  simpa using havg_tend.const_mul Cconst

/-- `L^q` convergence of `fderiv ℝ (chartGraph ε_j)` to `fderiv ℝ (C.φ k)` on `B(0, Zstar.r)`
for every `1 ≤ q < ∞`. -/
lemma tendsto_fderiv_chartGraph_Lp {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N)
    {ε : ℕ → ℝ} (hε_pos : ∀ j, 0 < ε j) (hε_max : ∀ j, ε j < C.epsMax hN)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun j => ∫ x in Metric.ball 0 (C.Zstar k).r,
      ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_max j)) x - fderiv ℝ (C.φ k) x‖ ^ q)
      atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ in Metric.ball (0 : Rn d) (C.Zstar k).r, (0 : ℝ) := by simp
  rw [h0]
  have hqpos : 0 < q := by linarith
  have hL_bound_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 (C.Zstar k).r)),
      ‖fderiv ℝ (C.φ k) x‖ ≤ (C.L : ℝ) := by
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards with x hxm
    have hxZ : x ∈ Metric.ball (0 : Rn d) (C.Z k).r := by
      rw [Metric.mem_ball, dist_zero_right] at hxm ⊢
      rw [C.hr k] at hxm; linarith [(C.Z k).hr]
    exact norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (C.hLip k) hxZ
  have heLp_le_L : eLpNorm (fun y => fderiv ℝ (C.φ k) y) ⊤ (volume.restrict (Metric.ball 0 (C.Z k).r)) ≤
      ENNReal.ofReal (C.L : ℝ) := by
    refine eLpNormEssSup_le_of_ae_bound (C := (C.L : ℝ)) ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards with x hxZ
    exact norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (C.hLip k) hxZ
  have hcg_le_L : ∀ j, ∀ x ∈ Metric.ball 0 (C.Zstar k).r,
      ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_max j)) x‖ ≤ (C.L : ℝ) := by
    intro j x hx
    have h1 := le_trans (norm_fderiv_chartGraph_le hD C hN k (hε_pos j) (hε_max j) hx) heLp_le_L
    exact (ENNReal.ofReal_le_ofReal_iff C.L.2).mp h1
  refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (C.L : ℝ)) ^ q) ?_ ?_ ?_ ?_
  · intro j
    have hm1 : Measurable (fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_max j))) :=
      measurable_fderiv ℝ (f := chartGraph hD C hN k (hε_pos j) (hε_max j))
    have hm2 : Measurable (fderiv ℝ (C.φ k)) := measurable_fderiv ℝ (f := C.φ k)
    exact ((hm1.sub hm2).norm.pow_const q).aestronglyMeasurable
  · exact integrableOn_const (hs := measure_ball_lt_top.ne)
  · intro j
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hL_bound_ae] with x hx hφx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have htri : ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_max j)) x - fderiv ℝ (C.φ k) x‖ ≤
        2 * (C.L : ℝ) := by
      calc ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_max j)) x - fderiv ℝ (C.φ k) x‖
          ≤ ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_max j)) x‖ + ‖fderiv ℝ (C.φ k) x‖ :=
            norm_sub_le _ _
        _ ≤ (C.L : ℝ) + (C.L : ℝ) := add_le_add (hcg_le_L j x hx) hφx
        _ = 2 * (C.L : ℝ) := by ring
    exact Real.rpow_le_rpow (norm_nonneg _) htri hqpos.le
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
        tendsto_fderiv_chartGraph_ae_near hD C hN k hε_pos hε_max hε_lim le_rfl] with x hx hnear
    have hlim := hnear (fun _ => x) (fun _ => hx) (fun j => by simp)
    have hnorm0 : Tendsto (fun j =>
        ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_max j)) x - fderiv ℝ (C.φ k) x‖)
        atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hlim
    have hrpow : Tendsto (fun t : ℝ => t ^ q) (𝓝 0) (𝓝 ((0 : ℝ) ^ q)) :=
      (Real.continuousAt_rpow_const 0 q (Or.inr hqpos.le)).tendsto
    rw [Real.zero_rpow hqpos.ne'] at hrpow
    exact hrpow.comp hnorm0

/-! ### Section 4: Smoothness of `approxDomain` and boundary homeomorphisms `Λ_ε` (Part (ii)) -/

/-- `approxDomain C ε` is a `C^∞` domain for all `0 < ε < C.epsMax hN`. -/
lemma isSmoothDomain_approxDomain {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεm : ε < C.epsMax hN) :
    IsSmoothDomain (approxDomain C ε) := by
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  refine ⟨isOpen_approxDomain hD C hε, fun P hP => ?_⟩
  obtain ⟨_, Q, hQ, hPQ⟩ := frontier_approxDomain_near_frontier hD C hε hεδ hP
  obtain ⟨k, hPZstar⟩ := C.hcover_nhds P ⟨Q, hQ, lt_trans hPQ hεδ⟩
  refine ⟨C.Zstar k, chartGraph hD C hN k hε hεm, hPZstar, ?_⟩
  refine ⟨(contDiffOn_and_fderiv_chartGraph hD C hN k hε hεm).1,
    fun x hx => (chartGraph_spec hD C hN k hε hεm hx).1,
    fun y hy => chartGraph_mem_approxDomain_iff hD C hN k hε hεm hy⟩

/-- Exact level-set characterization of `frontier (approxDomain C ε)`. -/
lemma mem_frontier_approxDomain_iff {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεm : ε < C.epsMax hN)
    (P : Rn (d + 1)) :
    P ∈ frontier (approxDomain C ε) ↔ mollInd d D ε P = cLevel d C.L := by
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  constructor
  · exact fun hP => (frontier_approxDomain_near_frontier hD C hε hεδ hP).1
  · intro heq
    -- Since `cLevel ∈ (0, 1)`, `P` must be within `ε` of `frontier D`
    have hnear : ∃ Q ∈ frontier D, dist P Q < ε := by
      by_contra hfar; push Not at hfar
      by_cases hPD : P ∈ D
      · have hsub : Metric.ball P ε ⊆ D := by
          intro z hzB; by_contra hzD
          obtain ⟨Q, hQB, hQfr⟩ := isPreconnected_inter_frontier_nonempty
            (convex_ball P ε).isPreconnected hD ⟨P, Metric.mem_ball_self hε, hPD⟩ ⟨z, hzB, hzD⟩
          have h1 : dist Q P < ε := Metric.mem_ball.mp hQB
          rw [dist_comm] at h1; linarith [hfar Q hQfr]
        have h1 : mollInd d D ε P = 1 := mollInd_eq_one_of_ball_subset d hε hsub
        linarith [cLevel_lt_one d C.L]
      · have hdisj := ball_disjoint_of_notMem_of_disjoint_frontier hD hε hPD hfar
        have h0 : mollInd d D ε P = 0 := mollInd_eq_zero_of_ball_disjoint d hε hdisj
        linarith [cLevel_pos d C.L]
    obtain ⟨Q, hQ, hPQ⟩ := hnear
    obtain ⟨k, hPZstar⟩ := C.hcover_nhds P ⟨Q, hQ, lt_trans hPQ hεδ⟩
    have hchart_lip : IsLipschitzChart (approxDomain C ε) (C.Zstar k) (chartGraph hD C hN k hε hεm) := by
      refine ⟨⟨C.L, ?_⟩, fun x hx => (chartGraph_spec hD C hN k hε hεm hx).1,
        fun y hy => chartGraph_mem_approxDomain_iff hD C hN k hε hεm hy⟩
      refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x hx => ((contDiffOn_and_fderiv_chartGraph hD C hN k hε hεm).1 x hx).differentiableWithinAt
          (by simp) |>.differentiableAt (Metric.isOpen_ball.mem_nhds hx))
        (fun x hx => ?_) (convex_ball 0 (C.Zstar k).r)
      have heLp_le_L : eLpNorm (fun y => fderiv ℝ (C.φ k) y) ⊤ (volume.restrict (Metric.ball 0 (C.Z k).r)) ≤
          ENNReal.ofReal (C.L : ℝ) := by
        refine eLpNormEssSup_le_of_ae_bound (C := (C.L : ℝ)) ?_
        rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
        filter_upwards with x hxZ
        exact norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (C.hLip k) hxZ
      have h1 := le_trans (norm_fderiv_chartGraph_le hD C hN k hε hεm hx) heLp_le_L
      exact_mod_cast (ENNReal.ofReal_le_ofReal_iff C.L.2).mp h1
    rw [chart_mem_frontier_iff (isOpen_approxDomain hD C hε) hchart_lip hPZstar]
    set x := projBase d ((C.Zstar k).A P)
    set t := projLast d ((C.Zstar k).A P)
    have hx : x ∈ Metric.ball 0 (C.Zstar k).r := (mem_coordCylinder_iff (C.Zstar k) P).mp hPZstar |>.1
    have ht : |t| < (C.Zstar k).h := (mem_coordCylinder_iff (C.Zstar k) P).mp hPZstar |>.2
    have hPeq : (C.Z k).A.symm (mkPoint d x t) = P := by rw [← C.hA k]; simp [x, t]
    have hcm : chartMoll (C.Z k) D ε x t = cLevel d C.L := by unfold chartMoll; rw [hPeq]; exact heq
    exact (chartGraph_unique hD C hN k hε hεm hx ht hcm).symm

/-- Tighter scale threshold `epsHomeo` ensuring injectivity and Banach-contraction surjectivity
of the ray homeomorphism `Λ_ε : frontier D ≃ₜ frontier (approxDomain C ε)`. -/
noncomputable def CoverData.epsHomeo {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (hN : 0 < C.N) : ℝ :=
  min (C.epsMax hN) (min (C.cCone * C.δ₀ / 8) (C.cCone ^ 2 / (32 * ((C.M_h : ℝ) + 1))))

lemma CoverData.epsHomeo_pos {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (hN : 0 < C.N) :
    0 < C.epsHomeo hN := by
  unfold CoverData.epsHomeo
  have hc := C.cCone_pos
  have hd := C.hδ₀
  exact lt_min (C.epsMax_pos hN) (lt_min (by positivity) (by positivity))

lemma CoverData.epsHomeo_le_epsMax {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (hN : 0 < C.N) :
    C.epsHomeo hN ≤ C.epsMax hN := min_le_left _ _

/-- Derivative of `t ↦ mollInd d D ε (Q + t • C.hvec Q)` is nonnegative everywhere on `[0, 2ε/c]`
and strictly positive whenever `0 < mollInd < 1`. -/
lemma hasDerivAt_mollInd_ray {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN)
    {Q : Rn (d + 1)} (hQ : Q ∈ frontier D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * ε / C.cCone) :
    ∃ a : ℝ, 0 ≤ a ∧
      HasDerivAt (fun s => mollInd d D ε (Q + s • C.hvec Q)) a t ∧
      (0 < mollInd d D ε (Q + t • C.hvec Q) → mollInd d D ε (Q + t • C.hvec Q) < 1 → 0 < a) := by
  have hεm : ε < C.epsMax hN := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  have ht_lt_δ : t < C.δ₀ / 2 := by
    have h1 : ε < C.cCone * C.δ₀ / 8 := lt_of_lt_of_le hεh (le_trans (min_le_right _ _) (min_le_left _ _))
    have hc := C.cCone_pos
    have h2 : 2 * ε / C.cCone < C.δ₀ / 4 := by
      rw [div_lt_iff₀ hc]; linarith
    linarith [C.hδ₀]
  have hQnear : ∃ Q' ∈ frontier D, dist Q Q' < C.δ₀ := ⟨Q, hQ, by simp [C.hδ₀]⟩
  have hnorm_h : ‖C.hvec Q‖ ≤ 1 := C.norm_hvec_le_one hQnear
  set y := Q + t • C.hvec Q
  have hdist_yQ : dist y Q < C.δ₀ / 2 := by
    rw [dist_eq_norm, show y - Q = t • C.hvec Q by simp [y], norm_smul, Real.norm_of_nonneg ht0]
    nlinarith
  have hdiff_u : DifferentiableAt ℝ (mollInd d D ε) y :=
    ((contDiff_mollInd d hD hε).differentiable (by simp)).differentiableAt
  have hray_deriv : HasDerivAt (fun s => mollInd d D ε (Q + s • C.hvec Q))
      (fderiv ℝ (mollInd d D ε) y (C.hvec Q)) t := by
    have hline : HasDerivAt (fun s => Q + s • C.hvec Q) (C.hvec Q) t := by
      simpa using ((hasDerivAt_id t).smul_const (C.hvec Q)).const_add Q
    exact hdiff_u.hasFDerivAt.comp_hasDerivAt t hline
  -- Expand `fderiv u y (hvec Q) = ∑ k, ψ k Q * fderiv u y (e_k)`
  have hexpand : fderiv ℝ (mollInd d D ε) y (C.hvec Q) =
      ∑ k : Fin C.N, C.ψ k Q * fderiv ℝ (mollInd d D ε) y ((C.Z k).A.linearIsometryEquiv.symm (eLast d)) := by
    unfold CoverData.hvec
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
  -- For every `k` with `0 < ψ k Q`, `ball y (2 * ε) ⊆ (C.Z k).set`, so `fderiv u y e_k ≥ 0` (and `> 0` when `0 < u y < 1`)
  have hterm : ∀ k : Fin C.N, 0 < C.ψ k Q →
      0 ≤ fderiv ℝ (mollInd d D ε) y ((C.Z k).A.linearIsometryEquiv.symm (eLast d)) ∧
      (0 < mollInd d D ε y → mollInd d D ε y < 1 →
        0 < fderiv ℝ (mollInd d D ε) y ((C.Z k).A.linearIsometryEquiv.symm (eLast d))) := by
    intro k hkpos
    have hyZstar : y ∈ (C.Zstar k).set :=
      C.hψ_supp k Q hkpos (by rw [Metric.mem_ball]; linarith [C.hδ₀])
    set x := projBase d ((C.Z k).A y)
    set s₀ := projLast d ((C.Z k).A y)
    have hball_s : ∃ δ > 0, ∀ s ∈ Metric.ball s₀ δ,
        Metric.ball ((C.Z k).A.symm (mkPoint d x s)) ε ⊆ (C.Z k).set := by
      refine ⟨C.δ₀, C.hδ₀, fun s hs => ?_⟩
      intro z hz
      have hdist_sy : dist ((C.Z k).A.symm (mkPoint d x s)) y < C.δ₀ := by
        rw [← (C.Z k).A.dist_map, AffineIsometryEquiv.apply_symm_apply]
        have hAy : (C.Z k).A y = mkPoint d x s₀ := (mkPoint_projBase_projLast d _).symm
        rw [hAy, dist_eq_norm, ← mkPoint_sub, sub_self, norm_mkPoint]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          Real.sqrt_sq_eq_abs]
        simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hzy : dist z y < 4 * C.δ₀ := by
        calc dist z y ≤ dist z ((C.Z k).A.symm (mkPoint d x s)) +
              dist ((C.Z k).A.symm (mkPoint d x s)) y := dist_triangle _ _ _
          _ < ε + C.δ₀ := add_lt_add (Metric.mem_ball.mp hz) hdist_sy
          _ < 4 * C.δ₀ := by linarith [C.hδ₀]
      exact C.hball_Zstar k y hyZstar (Metric.mem_ball.mpr hzy)
    have hds := hasDerivAt_chartMoll_s hD (C.hchart k) hε hball_s
    -- Relate `chartMoll (C.Z k) D ε x (s₀ + r)` to `mollInd d D ε (y + r • e_k)`
    have hcomp_eq : (fun s : ℝ => chartMoll (C.Z k) D ε x s) =
        fun s => mollInd d D ε (y + (s - s₀) • (C.Z k).A.linearIsometryEquiv.symm (eLast d)) := by
      funext s
      unfold chartMoll
      congr 1
      apply (C.Z k).A.injective
      rw [AffineIsometryEquiv.apply_symm_apply]
      have h1 : y + (s - s₀) • (C.Z k).A.linearIsometryEquiv.symm (eLast d) =
          ((s - s₀) • (C.Z k).A.linearIsometryEquiv.symm (eLast d)) +ᵥ y := by
        rw [vadd_eq_add]; exact add_comm _ _
      rw [h1, AffineIsometryEquiv.map_vadd]
      simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, vadd_eq_add]
      have hAy : (C.Z k).A y = mkPoint d x s₀ := (mkPoint_projBase_projLast d _).symm
      rw [hAy, eLast, ← mkPoint_smul, ← mkPoint_add]
      simp
    have hline_ek : HasDerivAt (fun s => mollInd d D ε (y + (s - s₀) • (C.Z k).A.linearIsometryEquiv.symm (eLast d)))
        (fderiv ℝ (mollInd d D ε) y ((C.Z k).A.linearIsometryEquiv.symm (eLast d))) s₀ := by
      have h1 : HasDerivAt (fun s : ℝ => y + (s - s₀) • (C.Z k).A.linearIsometryEquiv.symm (eLast d))
          ((C.Z k).A.linearIsometryEquiv.symm (eLast d)) s₀ := by
        simpa using (((hasDerivAt_id s₀).sub_const s₀).smul_const
          ((C.Z k).A.linearIsometryEquiv.symm (eLast d))).const_add y
      have hd' : HasFDerivAt (mollInd d D ε) (fderiv ℝ (mollInd d D ε) y)
          (y + (s₀ - s₀) • (C.Z k).A.linearIsometryEquiv.symm (eLast d)) := by
        simpa using hdiff_u.hasFDerivAt
      exact hd'.comp_hasDerivAt s₀ h1
    rw [hcomp_eq] at hds
    have hval_eq : fderiv ℝ (mollInd d D ε) y ((C.Z k).A.linearIsometryEquiv.symm (eLast d)) =
        ε⁻¹ * ∫ w' : Rn d, moll d (mkPoint d w' ((s₀ - C.φ k (x - ε • w')) / ε)) :=
      hline_ek.unique hds
    rw [hval_eq]
    refine ⟨mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg fun _ => moll_nonneg d _), fun hpos hlt => ?_⟩
    have hcm_eq : chartMoll (C.Z k) D ε x s₀ = mollInd d D ε y := by
      unfold chartMoll
      have hAy : (C.Z k).A.symm (mkPoint d x s₀) = y := by
        apply (C.Z k).A.injective
        rw [AffineIsometryEquiv.apply_symm_apply]
        exact mkPoint_projBase_projLast d ((C.Z k).A y)
      rw [hAy]
    have hball0 : Metric.ball ((C.Z k).A.symm (mkPoint d x s₀)) ε ⊆ (C.Z k).set :=
      hball_s.choose_spec.2 s₀ (Metric.mem_ball_self hball_s.choose_spec.1)
    exact mul_pos (inv_pos.mpr hε)
      (chartMoll_ds_pos_of_lt_one hD (C.hchart k) hε hball0 (hcm_eq.symm ▸ hpos) (hcm_eq.symm ▸ hlt))
  refine ⟨fderiv ℝ (mollInd d D ε) y (C.hvec Q), ?_, hray_deriv, ?_⟩
  · rw [hexpand]
    refine Finset.sum_nonneg fun k _ => ?_
    by_cases hk : 0 < C.ψ k Q
    · exact mul_nonneg hk.le (hterm k hk).1
    · have hk0 : C.ψ k Q = 0 := le_antisymm (le_of_not_gt hk) (C.hψ_nn k Q)
      rw [hk0, zero_mul]
  · intro hpos hlt
    rw [hexpand]
    have hex : ∃ k : Fin C.N, 0 < C.ψ k Q := by
      by_contra hno; push Not at hno
      have hsum0 : ∑ k : Fin C.N, C.ψ k Q = 0 :=
        Finset.sum_eq_zero fun k _ => le_antisymm (hno k) (C.hψ_nn k Q)
      linarith [C.hψ_sum Q hQnear]
    obtain ⟨k₀, hk₀⟩ := hex
    calc (0 : ℝ) < C.ψ k₀ Q * fderiv ℝ (mollInd d D ε) y ((C.Z k₀).A.linearIsometryEquiv.symm (eLast d)) :=
          mul_pos hk₀ ((hterm k₀ hk₀).2 hpos hlt)
      _ ≤ ∑ k : Fin C.N, C.ψ k Q * fderiv ℝ (mollInd d D ε) y ((C.Z k).A.linearIsometryEquiv.symm (eLast d)) := by
          refine Finset.single_le_sum (f := fun k : Fin C.N =>
            C.ψ k Q * fderiv ℝ (mollInd d D ε) y ((C.Z k).A.linearIsometryEquiv.symm (eLast d)))
            (fun k _ => ?_) (Finset.mem_univ k₀)
          by_cases hk : 0 < C.ψ k Q
          · exact mul_nonneg hk.le (hterm k hk).1
          · have hk0 : C.ψ k Q = 0 := le_antisymm (le_of_not_gt hk) (C.hψ_nn k Q)
            rw [hk0, zero_mul]

/-- Unique ray intersection time `t ∈ (0, 2ε / c)` with `Q + t • h Q ∈ frontier (approxDomain C ε)`. -/
lemma existsUnique_rayTime {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN)
    {Q : Rn (d + 1)} (hQ : Q ∈ frontier D) :
    ∃! t : ℝ, t ∈ Set.Icc 0 (2 * ε / C.cCone) ∧ mollInd d D ε (Q + t • C.hvec Q) = cLevel d C.L := by
  have hεm : ε < C.epsMax hN := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  set T : ℝ := 2 * ε / C.cCone
  have hT_pos : 0 < T := div_pos (by linarith) C.cCone_pos
  have hT_lt_δ : T < C.δ₀ := by
    have h1 : ε < C.cCone * C.δ₀ / 8 := lt_of_lt_of_le hεh (le_trans (min_le_right _ _) (min_le_left _ _))
    have hc := C.cCone_pos
    have h2 : 2 * ε / C.cCone < C.δ₀ / 4 := by rw [div_lt_iff₀ hc]; linarith
    linarith [C.hδ₀]
  have hQnear : ∃ Q' ∈ frontier D, dist Q Q' < C.δ₀ := ⟨Q, hQ, by simp [C.hδ₀]⟩
  have hval0 : mollInd d D ε (Q + (0 : ℝ) • C.hvec Q) < cLevel d C.L := by
    simp only [zero_smul, add_zero]
    have hnotD : Q ∉ D := fun h => hQ.2 (hD.interior_eq.symm ▸ h)
    exact lt_of_le_of_lt (mollInd_le_on_compl hD C hε hεδ hnotD) (one_sub_coneMass_lt_cLevel d C.L)
  have hvalT : cLevel d C.L < mollInd d D ε (Q + T • C.hvec Q) := by
    have hballD : Metric.ball (Q + T • C.hvec Q) ε ⊆ D := by
      intro z hz
      set w := z - (Q + T • C.hvec Q)
      have hz_eq : z = Q + T • C.hvec Q + w := by simp [w]
      rw [hz_eq]
      refine C.cone_in hD hQnear hQ.1 hT_pos hT_lt_δ ?_
      have hw : ‖w‖ < ε := by simpa [w, Metric.mem_ball, dist_eq_norm] using hz
      have hct : C.cCone * T = 2 * ε := by dsimp only [T]; field_simp [C.cCone_pos.ne']
      linarith
    rw [mollInd_eq_one_of_ball_subset d hε hballD]
    exact cLevel_lt_one d C.L
  have hcont : ContinuousOn (fun s => mollInd d D ε (Q + s • C.hvec Q)) (Set.Icc 0 T) :=
    ((contDiff_mollInd d hD hε).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hT_pos.le hcont ⟨hval0.le, hvalT.le⟩
  dsimp only at ht_eq
  -- Monotonicity on `[0, T]`
  have hmono : MonotoneOn (fun s => mollInd d D ε (Q + s • C.hvec Q)) (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hcont
      (((contDiff_mollInd d hD hε).differentiable (by simp)).comp
        ((differentiable_const Q).add (differentiable_id.smul_const (C.hvec Q)))).differentiableOn ?_
    intro s hs
    have hs_mem : s ∈ Set.Icc 0 T := interior_subset hs
    obtain ⟨a, ha_nn, hda, _⟩ := hasDerivAt_mollInd_ray hD C hN hε hεh hQ hs_mem.1 hs_mem.2
    rw [hda.deriv]; exact ha_nn
  refine ⟨t, ⟨ht_mem, ht_eq⟩, fun t' ⟨ht'_mem, ht'_eq⟩ => ?_⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · exfalso
    set tm := (t' + t) / 2
    have htm_mem : tm ∈ Set.Ioo t' t := by dsimp only [tm]; constructor <;> linarith
    have hconst : ∀ s ∈ Set.Ioo t' t, mollInd d D ε (Q + s • C.hvec Q) = cLevel d C.L := fun s hs =>
      le_antisymm
        (ht_eq ▸ hmono ⟨le_trans ht'_mem.1 hs.1.le, le_trans hs.2.le ht_mem.2⟩ ht_mem hs.2.le)
        (ht'_eq ▸ hmono ht'_mem ⟨le_trans ht'_mem.1 hs.1.le, le_trans hs.2.le ht_mem.2⟩ hs.1.le)
    have hev : (fun s => mollInd d D ε (Q + s • C.hvec Q)) =ᶠ[𝓝 tm] fun _ => cLevel d C.L := by
      filter_upwards [isOpen_Ioo.mem_nhds htm_mem] with s hs; exact hconst s hs
    have hder0 : HasDerivAt (fun s => mollInd d D ε (Q + s • C.hvec Q)) 0 tm :=
      (hasDerivAt_const tm _).congr_of_eventuallyEq hev
    obtain ⟨a, _, hda, ha_pos⟩ := hasDerivAt_mollInd_ray hD C hN hε hεh hQ
      (le_trans ht'_mem.1 htm_mem.1.le) (le_trans htm_mem.2.le ht_mem.2)
    have ha0 : a = 0 := hda.unique hder0
    have htm_val := hconst tm htm_mem
    have hpos := ha_pos (htm_val ▸ cLevel_pos d C.L) (htm_val ▸ cLevel_lt_one d C.L)
    linarith
  · rfl
  · exfalso
    set tm := (t + t') / 2
    have htm_mem : tm ∈ Set.Ioo t t' := by dsimp only [tm]; constructor <;> linarith
    have hconst : ∀ s ∈ Set.Ioo t t', mollInd d D ε (Q + s • C.hvec Q) = cLevel d C.L := fun s hs =>
      le_antisymm
        (ht'_eq ▸ hmono ⟨le_trans ht_mem.1 hs.1.le, le_trans hs.2.le ht'_mem.2⟩ ht'_mem hs.2.le)
        (ht_eq ▸ hmono ht_mem ⟨le_trans ht_mem.1 hs.1.le, le_trans hs.2.le ht'_mem.2⟩ hs.1.le)
    have hev : (fun s => mollInd d D ε (Q + s • C.hvec Q)) =ᶠ[𝓝 tm] fun _ => cLevel d C.L := by
      filter_upwards [isOpen_Ioo.mem_nhds htm_mem] with s hs; exact hconst s hs
    have hder0 : HasDerivAt (fun s => mollInd d D ε (Q + s • C.hvec Q)) 0 tm :=
      (hasDerivAt_const tm _).congr_of_eventuallyEq hev
    obtain ⟨a, _, hda, ha_pos⟩ := hasDerivAt_mollInd_ray hD C hN hε hεh hQ
      (le_trans ht_mem.1 htm_mem.1.le) (le_trans htm_mem.2.le ht'_mem.2)
    have ha0 : a = 0 := hda.unique hder0
    have htm_val := hconst tm htm_mem
    have hpos := ha_pos (htm_val ▸ cLevel_pos d C.L) (htm_val ▸ cLevel_lt_one d C.L)
    linarith

/-- The ray intersection time `t_ε(Q) ∈ (0, 2ε / c)` for `Q ∈ frontier D`. -/
noncomputable def rayTime {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN)
    (Q : frontier D) : ℝ :=
  (existsUnique_rayTime hD C hN hε hεh Q.2).choose

lemma rayTime_spec {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN)
    (Q : frontier D) :
    rayTime hD C hN hε hεh Q ∈ Set.Icc 0 (2 * ε / C.cCone) ∧
    mollInd d D ε (Q.1 + rayTime hD C hN hε hεh Q • C.hvec Q.1) = cLevel d C.L :=
  (existsUnique_rayTime hD C hN hε hεh Q.2).choose_spec.1

lemma rayTime_unique {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN)
    (Q : frontier D) {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * ε / C.cCone))
    (heq : mollInd d D ε (Q.1 + t • C.hvec Q.1) = cLevel d C.L) :
    t = rayTime hD C hN hε hεh Q :=
  (existsUnique_rayTime hD C hN hε hεh Q.2).choose_spec.2 t ⟨ht, heq⟩

/-- The boundary map `Λ_ε(Q) = Q + t_ε(Q) • h(Q) ∈ frontier (approxDomain C ε)`. -/
noncomputable def rayMap {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN)
    (Q : frontier D) : frontier (approxDomain C ε) :=
  ⟨Q.1 + rayTime hD C hN hε hεh Q • C.hvec Q.1,
    (mem_frontier_approxDomain_iff hD C hN hε
      (lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)) _).mpr (rayTime_spec hD C hN hε hεh Q).2⟩

/-- Injectivity of `Q + t • h(Q)` on `frontier D × [0, 2ε / c]`! -/
lemma ray_pair_injective {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN)
    {Q₁ Q₂ : Rn (d + 1)} (hQ₁ : Q₁ ∈ frontier D) (hQ₂ : Q₂ ∈ frontier D)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 (2 * ε / C.cCone)) (ht₂ : t₂ ∈ Set.Icc 0 (2 * ε / C.cCone))
    (heq : Q₁ + t₁ • C.hvec Q₁ = Q₂ + t₂ • C.hvec Q₂) :
    Q₁ = Q₂ ∧ t₁ = t₂ := by
  have hc := C.cCone_pos
  have hT_lt_δ : 2 * ε / C.cCone < C.δ₀ := by
    have h1 : ε < C.cCone * C.δ₀ / 8 := lt_of_lt_of_le hεh (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : 2 * ε / C.cCone < C.δ₀ / 4 := by rw [div_lt_iff₀ hc]; linarith
    linarith [C.hδ₀]
  have hTM : (2 * ε / C.cCone) * (C.M_h : ℝ) < C.cCone / 4 := by
    have h1 : ε < C.cCone ^ 2 / (32 * ((C.M_h : ℝ) + 1)) :=
      lt_of_lt_of_le hεh (le_trans (min_le_right _ _) (min_le_right _ _))
    have hMpos : (0 : ℝ) < (C.M_h : ℝ) + 1 := by positivity
    have h2 : (2 * ε / C.cCone) * ((C.M_h : ℝ) + 1) < C.cCone / 16 := by
      have h3 : 2 * ε * ((C.M_h : ℝ) + 1) < C.cCone ^ 2 / 16 := by
        have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 * ((C.M_h : ℝ) + 1) by positivity)
        have hcalc : 2 * ((C.M_h : ℝ) + 1) * (C.cCone ^ 2 / (32 * ((C.M_h : ℝ) + 1))) =
            C.cCone ^ 2 / 16 := by field_simp [hMpos.ne']; ring
        linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hc]; nlinarith
    have h3 : (2 * ε / C.cCone) * (C.M_h : ℝ) ≤ (2 * ε / C.cCone) * ((C.M_h : ℝ) + 1) := by
      have : 0 ≤ 2 * ε / C.cCone := by positivity
      nlinarith
    linarith
  have hTM_half : (2 * ε / C.cCone) * (C.M_h : ℝ) < 1 / 2 := by
    linarith [C.cCone_le_one]
  -- WLOG lemma: if `t₁ > t₂`, we get `Q₂ ∈ D`, contradiction!
  have hnot_gt : ∀ {A B : Rn (d + 1)} {s₁ s₂ : ℝ},
      A ∈ frontier D → B ∈ frontier D →
      s₁ ∈ Set.Icc 0 (2 * ε / C.cCone) → s₂ ∈ Set.Icc 0 (2 * ε / C.cCone) →
      A + s₁ • C.hvec A = B + s₂ • C.hvec B → s₂ < s₁ → False := by
    intro A B s₁ s₂ hA hB hs₁ hs₂ hab hlt
    set s := s₁ - s₂
    have hs_pos : 0 < s := sub_pos.mpr hlt
    have hs_lt_δ : s < C.δ₀ := by linarith [hs₁.2, hs₂.1]
    have hAnear : ∃ Q' ∈ frontier D, dist A Q' < C.δ₀ := ⟨A, hA, by simp [C.hδ₀]⟩
    have hnormA : ‖C.hvec A‖ ≤ 1 := C.norm_hvec_le_one hAnear
    have hdiff_eq : B - A = s • C.hvec A + s₂ • (C.hvec A - C.hvec B) := by
      have : s₁ • C.hvec A - s₂ • C.hvec B = s • C.hvec A + s₂ • (C.hvec A - C.hvec B) := by
        dsimp only [s]; rw [sub_smul, smul_sub]; abel
      rw [← this]
      have h1 : B - A = s₁ • C.hvec A - s₂ • C.hvec B := by
        calc B - A = (B + s₂ • C.hvec B) - (A + s₂ • C.hvec B) := by abel
          _ = (A + s₁ • C.hvec A) - (A + s₂ • C.hvec B) := by rw [← hab]
          _ = s₁ • C.hvec A - s₂ • C.hvec B := by abel
      exact h1
    have hlip_h : ‖C.hvec A - C.hvec B‖ ≤ (C.M_h : ℝ) * ‖B - A‖ := by
      rw [norm_sub_rev B A]; exact C.hvec_dist_le A B
    have hBA_le : ‖B - A‖ ≤ 2 * s := by
      have htri : ‖B - A‖ ≤ s * ‖C.hvec A‖ + s₂ * ((C.M_h : ℝ) * ‖B - A‖) := by
        calc ‖B - A‖ = ‖s • C.hvec A + s₂ • (C.hvec A - C.hvec B)‖ := by rw [hdiff_eq]
          _ ≤ ‖s • C.hvec A‖ + ‖s₂ • (C.hvec A - C.hvec B)‖ := norm_add_le _ _
          _ = s * ‖C.hvec A‖ + s₂ * ‖C.hvec A - C.hvec B‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg hs₂.1]
          _ ≤ s * ‖C.hvec A‖ + s₂ * ((C.M_h : ℝ) * ‖B - A‖) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hlip_h hs₂.1) _
      have h2 : s₂ * (C.M_h : ℝ) ≤ 1 / 2 :=
        le_trans (mul_le_mul_of_nonneg_right hs₂.2 C.M_h.2) hTM_half.le
      nlinarith [norm_nonneg (B - A)]
    set w := s₂ • (C.hvec A - C.hvec B)
    have hw_lt : ‖w‖ < C.cCone * s := by
      rw [norm_smul, Real.norm_of_nonneg hs₂.1]
      calc s₂ * ‖C.hvec A - C.hvec B‖
          ≤ s₂ * ((C.M_h : ℝ) * ‖B - A‖) := mul_le_mul_of_nonneg_left hlip_h hs₂.1
        _ = (s₂ * (C.M_h : ℝ)) * ‖B - A‖ := by ring
        _ ≤ ((2 * ε / C.cCone) * (C.M_h : ℝ)) * (2 * s) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hs₂.2 C.M_h.2) hBA_le (norm_nonneg _)
              (by positivity)
        _ < (C.cCone / 4) * (2 * s) := mul_lt_mul_of_pos_right hTM (by linarith)
        _ < C.cCone * s := by linarith [mul_pos hc hs_pos]
    have hB_eq : B = A + s • C.hvec A + w := by
      have : A + (B - A) = B := by abel
      rw [← this, hdiff_eq]; simp [w, add_assoc]
    have hBD : B ∈ D := hB_eq ▸ C.cone_in hD hAnear hA.1 hs_pos hs_lt_δ hw_lt
    exact hB.2 (hD.interior_eq.symm ▸ hBD)
  have ht_eq : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | heqt | hgt
    · exact (hnot_gt hQ₂ hQ₁ ht₂ ht₁ heq.symm hlt).elim
    · exact heqt
    · exact (hnot_gt hQ₁ hQ₂ ht₁ ht₂ heq hgt).elim
  refine ⟨?_, ht_eq⟩
  rw [ht_eq] at heq
  have hdiff : Q₁ - Q₂ = t₂ • (C.hvec Q₂ - C.hvec Q₁) := by
    calc Q₁ - Q₂ = (Q₁ + t₂ • C.hvec Q₁) - (Q₂ + t₂ • C.hvec Q₁) := by abel
      _ = (Q₂ + t₂ • C.hvec Q₂) - (Q₂ + t₂ • C.hvec Q₁) := by rw [heq]
      _ = t₂ • (C.hvec Q₂ - C.hvec Q₁) := by rw [smul_sub]; abel
  have hnorm : ‖Q₁ - Q₂‖ ≤ (t₂ * (C.M_h : ℝ)) * ‖Q₁ - Q₂‖ := by
    conv_lhs => rw [hdiff]
    rw [norm_smul, Real.norm_of_nonneg ht₂.1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht₂.1
    rw [norm_sub_rev Q₁ Q₂]
    exact C.hvec_dist_le Q₂ Q₁
  have h2 : t₂ * (C.M_h : ℝ) < 1 / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht₂.2 C.M_h.2) hTM_half
  have h0 : ‖Q₁ - Q₂‖ = 0 := by nlinarith [norm_nonneg (Q₁ - Q₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

lemma rayMap_injective {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN) :
    Function.Injective (rayMap hD C hN hε hεh) := by
  intro Q₁ Q₂ h
  have heq : Q₁.1 + rayTime hD C hN hε hεh Q₁ • C.hvec Q₁.1 =
      Q₂.1 + rayTime hD C hN hε hεh Q₂ • C.hvec Q₂.1 := congrArg Subtype.val h
  exact Subtype.ext (ray_pair_injective hD C hN hε hεh Q₁.2 Q₂.2
    (rayTime_spec hD C hN hε hεh Q₁).1 (rayTime_spec hD C hN hε hεh Q₂).1 heq).1

/-- Surjectivity of `rayMap : frontier D → frontier (approxDomain C ε)` via Banach fixed point
on the contraction `F_P(Q) = P - s_*(h(Q)) • h(Q)`! -/
lemma rayMap_surjective {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN) :
    Function.Surjective (rayMap hD C hN hε hεh) := by
  have hεm : ε < C.epsMax hN := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  have hc := C.cCone_pos
  have hc1 := C.cCone_le_one
  set T : ℝ := 2 * ε / C.cCone
  have hT_pos : 0 < T := div_pos (by linarith) hc
  have hT_lt_δ : T < C.δ₀ / 4 := by
    have h1 : ε < C.cCone * C.δ₀ / 8 := lt_of_lt_of_le hεh (le_trans (min_le_right _ _) (min_le_left _ _))
    dsimp only [T]
    rw [div_lt_iff₀ hc]; linarith
  intro ⟨P, hP⟩
  obtain ⟨hPu, Q₀, hQ₀, hPQ₀⟩ := frontier_approxDomain_near_frontier hD C hε hεδ hP
  have hPD : P ∈ D := closure_approxDomain_subset hD C hε hεδ hP.1
  -- Work on the closed complete subset `S = frontier D ∩ closedBall Q₀ (2 * T)`
  set S : Set (Rn (d + 1)) := frontier D ∩ Metric.closedBall Q₀ (2 * T)
  have hS_closed : IsClosed S := isClosed_frontier.inter isClosed_closedBall
  have hS_complete : IsComplete S := hS_closed.isComplete
  have hQ₀S : Q₀ ∈ S := ⟨hQ₀, Metric.mem_closedBall_self (by linarith)⟩
  -- For any `Q ∈ S`, `Q` is within `2 * T < δ₀ / 2` of `Q₀`, and the line `s ↦ P - s • h Q` crosses `frontier D`
  -- at a unique `s ∈ (0, T)`.
  have hex_s : ∀ Q ∈ S, ∃ s ∈ Set.Ioo 0 T, P - s • C.hvec Q ∈ frontier D := by
    intro Q hQS
    have hQnear : ∃ Q' ∈ frontier D, dist Q Q' < C.δ₀ := ⟨Q, hQS.1, by simp [C.hδ₀]⟩
    -- At `s = 0`, `P ∈ D`. At `s = T`, `P - T • h Q ∉ closure D`!
    -- Wait: to apply `convex_cone_out` at `Q₀` with direction `h Q`, we just need `ball Q₀ (2 * T) ⊆ Z_k` for all `k` with `ψ k Q > 0`!
    have hP_T_out : P - T • C.hvec Q ∉ closure D := by
      have hPQ₀_lt : ‖P - Q₀‖ < C.cCone * T := by
        have h1 : C.cCone * T = 2 * ε := by dsimp only [T]; field_simp [hc.ne']
        rw [h1]
        have : ‖P - Q₀‖ < ε := by simpa [dist_eq_norm] using hPQ₀
        linarith
      have heq : P - T • C.hvec Q = Q₀ - T • C.hvec Q + (P - Q₀) := by abel
      rw [heq]
      refine convex_cone_out (δ := C.δ₀) hD C.hchart C.hLip hT_pos (by linarith [C.hδ₀])
        (fun h => hQ₀.2 (hD.interior_eq.symm ▸ h))
        (fun k => C.hψ_nn k Q) (C.hψ_sum Q hQnear) ?_ ?_
      · intro k hk z hz
        have hdist_zQ : dist z Q < 4 * C.δ₀ := by
          calc dist z Q ≤ dist z Q₀ + dist Q₀ Q := dist_triangle z Q₀ Q
            _ < 2 * C.δ₀ + 2 * T := add_lt_add_of_lt_of_le (Metric.mem_ball.mp hz)
                (by rw [dist_comm]; exact Metric.mem_closedBall.mp hQS.2)
            _ < 4 * C.δ₀ := by linarith [C.hδ₀]
        have hzZstar : z ∈ (C.Zstar k).set := C.hψ_supp k Q hk (Metric.mem_ball.mpr hdist_zQ)
        exact C.hball_Zstar k z hzZstar (Metric.mem_ball_self (by linarith [C.hδ₀]))
      · have h3 := hPQ₀_lt
        rw [CoverData.cCone, one_div, inv_mul_eq_div] at h3
        exact h3
    -- Let `s* = sSup { s ∈ [0, T] | P - s • h Q ∈ D }`
    set E := {s : ℝ | s ∈ Set.Icc 0 T ∧ P - s • C.hvec Q ∈ D}
    have h0E : (0 : ℝ) ∈ E := ⟨⟨le_rfl, hT_pos.le⟩, by simpa using hPD⟩
    have hEbdd : BddAbove E := ⟨T, fun s hs => hs.1.2⟩
    set sStar := sSup E
    have hsStar_ge : 0 ≤ sStar := le_csSup hEbdd h0E
    have hsStar_le : sStar ≤ T := csSup_le ⟨0, h0E⟩ fun s hs => hs.1.2
    have hcont_ray : Continuous (fun s : ℝ => P - s • C.hvec Q) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    -- `sStar > 0` because `D` is open and `P ∈ D`
    have hsStar_pos : 0 < sStar := by
      have hopen : IsOpen ((fun s : ℝ => P - s • C.hvec Q) ⁻¹' D) := hD.preimage hcont_ray
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa using hPD)
      have hs1 : min (δ / 2) T ∈ E := by
        refine ⟨⟨le_min (by positivity) hT_pos.le, min_le_right _ _⟩, hsub ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (le_min (by positivity) hT_pos.le)]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact lt_of_lt_of_le (lt_min (by positivity) hT_pos) (le_csSup hEbdd hs1)
    -- `sStar < T` because `(closure D)ᶜ` is open and `P - T • h Q ∈ (closure D)ᶜ`
    have hsStar_lt : sStar < T := by
      have hopen : IsOpen ((fun s : ℝ => P - s • C.hvec Q) ⁻¹' (closure D)ᶜ) :=
        isClosed_closure.isOpen_compl.preimage hcont_ray
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen T hP_T_out
      have hle : sStar ≤ max 0 (T - δ / 2) := by
        refine csSup_le ⟨0, h0E⟩ fun s hs => ?_
        by_contra hgt; push Not at hgt
        have hs_gt : T - δ / 2 < s := lt_of_le_of_lt (le_max_right _ _) hgt
        have hmem_ball : s ∈ Metric.ball T δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1.2]
        exact hsub hmem_ball (subset_closure hs.2)
      exact lt_of_le_of_lt hle (max_lt hT_pos (by linarith))
    -- `P - sStar • h Q ∈ frontier D`
    have hfr : P - sStar • C.hvec Q ∈ frontier D := by
      refine ⟨?_, ?_⟩
      · -- In `closure D`: sequence in `E` approaches `sStar`
        rw [Metric.mem_closure_iff]
        intro r hr
        have hlt_s : sStar - min (r / 2) sStar < sStar := by
          have : 0 < min (r / 2) sStar := lt_min (by positivity) hsStar_pos
          linarith
        obtain ⟨s, hsE, hss⟩ := exists_lt_of_lt_csSup ⟨0, h0E⟩ hlt_s
        refine ⟨P - s • C.hvec Q, hsE.2, ?_⟩
        rw [dist_eq_norm, show (P - sStar • C.hvec Q) - (P - s • C.hvec Q) = (s - sStar) • C.hvec Q by
          rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs]
        have hsle : s ≤ sStar := le_csSup hEbdd hsE
        have habs : |s - sStar| < r / 2 := by
          rw [abs_of_nonpos (by linarith)]
          have : min (r / 2) sStar ≤ r / 2 := min_le_left _ _
          linarith
        have hnormQ : ‖C.hvec Q‖ ≤ 1 := C.norm_hvec_le_one hQnear
        nlinarith [norm_nonneg (C.hvec Q)]
      · -- Not in `interior D = D`: if in `D`, then `sStar + δ ∈ E`, contradicting `sStar = sSup E`!
        rw [hD.interior_eq]
        intro hmemD
        have hopen : IsOpen ((fun s : ℝ => P - s • C.hvec Q) ⁻¹' D) := hD.preimage hcont_ray
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen sStar hmemD
        set s' := min (sStar + δ / 2) T
        have hs'gt : sStar < s' := lt_min (by linarith) hsStar_lt
        have hs'E : s' ∈ E := by
          refine ⟨⟨le_trans hsStar_ge hs'gt.le, min_le_right _ _⟩, hsub ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
          have : s' ≤ sStar + δ / 2 := min_le_left _ _
          linarith
        linarith [le_csSup hEbdd hs'E]
    exact ⟨sStar, ⟨hsStar_pos, hsStar_lt⟩, hfr⟩
  -- Define `sMap Q` and `F Q := P - sMap Q • C.hvec Q`
  let sMap : Rn (d + 1) → ℝ := fun Q =>
    if hQ : Q ∈ S then (hex_s Q hQ).choose else 0
  let F : Rn (d + 1) → Rn (d + 1) := fun Q => P - sMap Q • C.hvec Q
  have hsMap_spec : ∀ Q ∈ S, sMap Q ∈ Set.Ioo 0 T ∧ F Q ∈ frontier D := fun Q hQ => by
    simp only [sMap, F, dif_pos hQ]
    exact (hex_s Q hQ).choose_spec
  -- `F` maps `S` into `S`!
  have hF_maps : Set.MapsTo F S S := by
    intro Q hQ
    obtain ⟨hs, hFfr⟩ := hsMap_spec Q hQ
    refine ⟨hFfr, ?_⟩
    rw [Metric.mem_closedBall]
    have hQnear : ∃ Q' ∈ frontier D, dist Q Q' < C.δ₀ := ⟨Q, hQ.1, by simp [C.hδ₀]⟩
    have hnormQ : ‖C.hvec Q‖ ≤ 1 := C.norm_hvec_le_one hQnear
    have h1 : dist (F Q) P ≤ T := by
      rw [dist_eq_norm, show F Q - P = -(sMap Q • C.hvec Q) by
        change (P - sMap Q • C.hvec Q) - P = _; abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hs.1.le]
      nlinarith [hs.1, hs.2, norm_nonneg (C.hvec Q)]
    have h2 : dist P Q₀ < T := by
      have : ε < T := by
        have hct : C.cCone * T = 2 * ε := by dsimp only [T]; field_simp [hc.ne']
        nlinarith
      linarith
    calc dist (F Q) Q₀ ≤ dist (F Q) P + dist P Q₀ := dist_triangle _ _ _
      _ ≤ T + T := by linarith
      _ = 2 * T := by ring
  -- `F` is a `1/2`-contraction on `S`!
  have hTM_c : T * (C.M_h : ℝ) < C.cCone / 16 := by
    have h1 : ε < C.cCone ^ 2 / (32 * ((C.M_h : ℝ) + 1)) :=
      lt_of_lt_of_le hεh (le_trans (min_le_right _ _) (min_le_right _ _))
    have hMpos : (0 : ℝ) < (C.M_h : ℝ) + 1 := by positivity
    have h2 : 2 * ε * ((C.M_h : ℝ) + 1) < C.cCone ^ 2 / 16 := by
      have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 * ((C.M_h : ℝ) + 1) by positivity)
      have hcalc : 2 * ((C.M_h : ℝ) + 1) * (C.cCone ^ 2 / (32 * ((C.M_h : ℝ) + 1))) =
          C.cCone ^ 2 / 16 := by field_simp [hMpos.ne']; ring
      linarith
    have h3 : T * ((C.M_h : ℝ) + 1) < C.cCone / 16 := by
      dsimp only [T]; rw [div_mul_eq_mul_div, div_lt_iff₀ hc]; nlinarith
    have h4 : T * (C.M_h : ℝ) ≤ T * ((C.M_h : ℝ) + 1) := by nlinarith
    linarith
  have hF_lip : LipschitzOnWith (1 / 2 : ℝ≥0) F S := by
    refine LipschitzOnWith.of_dist_le_mul fun Q₁ hQ₁ Q₂ hQ₂ => ?_
    obtain ⟨hs₁, hF₁⟩ := hsMap_spec Q₁ hQ₁
    obtain ⟨hs₂, hF₂⟩ := hsMap_spec Q₂ hQ₂
    have hQ₁near : ∃ Q' ∈ frontier D, dist Q₁ Q' < C.δ₀ := ⟨Q₁, hQ₁.1, by simp [C.hδ₀]⟩
    have hvh : ‖C.hvec Q₁ - C.hvec Q₂‖ ≤ (C.M_h : ℝ) * ‖Q₁ - Q₂‖ := C.hvec_dist_le Q₁ Q₂
    -- Bound `|sMap Q₁ - sMap Q₂| ≤ (T / cCone) * ‖hvec Q₁ - hvec Q₂‖`
    have hs_diff_bound : ∀ {A B : Rn (d + 1)}, A ∈ S → B ∈ S → sMap B ≤ sMap A →
        C.cCone * (sMap A - sMap B) ≤ T * ‖C.hvec A - C.hvec B‖ := by
      intro A B hA hB hle
      obtain ⟨hsA, hFA⟩ := hsMap_spec A hA
      obtain ⟨hsB, hFB⟩ := hsMap_spec B hB
      by_cases heq : sMap A = sMap B
      · rw [heq, sub_self, mul_zero]; positivity
      · have hlt : sMap B < sMap A := lt_of_le_of_ne hle (Ne.symm heq)
        set ds := sMap A - sMap B
        have hds_pos : 0 < ds := sub_pos.mpr hlt
        have hds_lt_δ : ds < C.δ₀ := by linarith [hsA.2, hsB.1]
        by_contra hbig; push Not at hbig
        have hFB_eq : F B = F A + ds • C.hvec A + sMap B • (C.hvec A - C.hvec B) := by
          have halg : ∀ (x y : ℝ) (u v : Rn (d + 1)),
              P - y • v = (P - x • u) + (x - y) • u + y • (u - v) := fun x y u v => by
            rw [sub_smul, smul_sub]; abel
          exact halg (sMap A) (sMap B) (C.hvec A) (C.hvec B)
        have hAnear : ∃ Q' ∈ frontier D, dist A Q' < C.δ₀ := ⟨A, hA.1, by simp [C.hδ₀]⟩
        have hFA_in_D : F B ∈ D := by
          rw [hFB_eq]
          refine convex_cone_in (δ := C.δ₀) hD C.hchart C.hLip hds_pos hds_lt_δ hFA.1
            (fun k => C.hψ_nn k A) (C.hψ_sum A hAnear) ?_ ?_
          · intro k hk z hz
            have hdist_zA : dist z A < 4 * C.δ₀ := by
              have hFA_Q₀ : dist (F A) Q₀ ≤ 2 * T := Metric.mem_closedBall.mp (hF_maps hA).2
              have hA_Q₀ : dist A Q₀ ≤ 2 * T := Metric.mem_closedBall.mp hA.2
              have hFA_A : dist (F A) A ≤ 4 * T := le_trans (dist_triangle (F A) Q₀ A)
                (by rw [dist_comm Q₀ A]; linarith)
              calc dist z A ≤ dist z (F A) + dist (F A) A := dist_triangle z (F A) A
                _ < 2 * C.δ₀ + 4 * T := add_lt_add_of_lt_of_le (Metric.mem_ball.mp hz) hFA_A
                _ < 4 * C.δ₀ := by linarith [C.hδ₀]
            have hzZstar : z ∈ (C.Zstar k).set := C.hψ_supp k A hk (Metric.mem_ball.mpr hdist_zA)
            exact C.hball_Zstar k z hzZstar (Metric.mem_ball_self (by linarith [C.hδ₀]))
          · rw [norm_smul, Real.norm_of_nonneg hsB.1.le]
            have h1 : sMap B * ‖C.hvec A - C.hvec B‖ ≤ T * ‖C.hvec A - C.hvec B‖ :=
              mul_le_mul_of_nonneg_right hsB.2.le (norm_nonneg _)
            have h3 : sMap B * ‖C.hvec A - C.hvec B‖ < C.cCone * ds := lt_of_le_of_lt h1 hbig
            rw [CoverData.cCone, one_div, inv_mul_eq_div] at h3
            exact h3
        exact hFB.2 (hD.interior_eq.symm ▸ hFA_in_D)
    have habs_s : |sMap Q₁ - sMap Q₂| ≤ (T / C.cCone) * ‖C.hvec Q₁ - C.hvec Q₂‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
      rcases le_total (sMap Q₂) (sMap Q₁) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hs_diff_bound hQ₁ hQ₂ hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, norm_sub_rev]
        exact hs_diff_bound hQ₂ hQ₁ hle
    have hFdiff : F Q₁ - F Q₂ = (sMap Q₂ - sMap Q₁) • C.hvec Q₁ + sMap Q₂ • (C.hvec Q₂ - C.hvec Q₁) := by
      have halg : ∀ (x y : ℝ) (u v : Rn (d + 1)),
          (P - x • u) - (P - y • v) = (y - x) • u + y • (v - u) := fun x y u v => by
        rw [sub_smul, smul_sub]; abel
      exact halg (sMap Q₁) (sMap Q₂) (C.hvec Q₁) (C.hvec Q₂)
    have hnorm1 : ‖C.hvec Q₁‖ ≤ 1 := C.norm_hvec_le_one hQ₁near
    have hdist_F : dist (F Q₁) (F Q₂) ≤ ((T / C.cCone) * (C.M_h : ℝ) + T * (C.M_h : ℝ)) * dist Q₁ Q₂ := by
      rw [dist_eq_norm, dist_eq_norm, hFdiff]
      calc ‖(sMap Q₂ - sMap Q₁) • C.hvec Q₁ + sMap Q₂ • (C.hvec Q₂ - C.hvec Q₁)‖
          ≤ ‖(sMap Q₂ - sMap Q₁) • C.hvec Q₁‖ + ‖sMap Q₂ • (C.hvec Q₂ - C.hvec Q₁)‖ := norm_add_le _ _
        _ = |sMap Q₁ - sMap Q₂| * ‖C.hvec Q₁‖ + sMap Q₂ * ‖C.hvec Q₁ - C.hvec Q₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm, Real.norm_of_nonneg hs₂.1.le,
              norm_sub_rev (C.hvec Q₂)]
        _ ≤ |sMap Q₁ - sMap Q₂| * 1 + T * ‖C.hvec Q₁ - C.hvec Q₂‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hnorm1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hs₂.2.le (norm_nonneg _))
        _ ≤ (T / C.cCone) * ((C.M_h : ℝ) * ‖Q₁ - Q₂‖) + T * ((C.M_h : ℝ) * ‖Q₁ - Q₂‖) := by
            rw [mul_one]
            exact add_le_add (le_trans habs_s (mul_le_mul_of_nonneg_left hvh (by positivity)))
              (mul_le_mul_of_nonneg_left hvh hT_pos.le)
        _ = ((T / C.cCone) * (C.M_h : ℝ) + T * (C.M_h : ℝ)) * ‖Q₁ - Q₂‖ := by ring
    have hconst_le : (T / C.cCone) * (C.M_h : ℝ) + T * (C.M_h : ℝ) ≤ (1 / 2 : ℝ) := by
      have h1 : (T / C.cCone) * (C.M_h : ℝ) < 1 / 16 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hc]; linarith
      have h2 : T * (C.M_h : ℝ) < 1 / 16 := by linarith
      linarith
    calc dist (F Q₁) (F Q₂) ≤ ((T / C.cCone) * (C.M_h : ℝ) + T * (C.M_h : ℝ)) * dist Q₁ Q₂ := hdist_F
      _ ≤ (1 / 2 : ℝ) * dist Q₁ Q₂ := mul_le_mul_of_nonneg_right hconst_le dist_nonneg
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist Q₁ Q₂ := by norm_num
  -- Apply Banach fixed-point theorem on the complete subtype `S`!
  haveI : CompleteSpace S := hS_complete.completeSpace_coe
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (Set.MapsTo.restrict F S S hF_maps) := by
    refine ⟨by norm_num, ?_⟩
    intro ⟨x, hx⟩ ⟨y, hy⟩
    exact hF_lip hx hy
  obtain ⟨⟨Q, hQS⟩, hQfix_sub, _, _⟩ := hcontr.exists_fixedPoint ⟨Q₀, hQ₀S⟩ (edist_ne_top _ _)
  have hQfix : F Q = Q := congrArg Subtype.val hQfix_sub
  -- At the fixed point `Q`, `F Q = Q`, so `P = Q + sMap Q • hvec Q`!
  have hPeq : Q + sMap Q • C.hvec Q = P := by
    have h1 : P - sMap Q • C.hvec Q = Q := hQfix
    calc Q + sMap Q • C.hvec Q = (P - sMap Q • C.hvec Q) + sMap Q • C.hvec Q := by rw [h1]
      _ = P := sub_add_cancel _ _
  have hsQ_Icc : sMap Q ∈ Set.Icc 0 T := ⟨(hsMap_spec Q hQS).1.1.le, (hsMap_spec Q hQS).1.2.le⟩
  have ht_eq : sMap Q = rayTime hD C hN hε hεh ⟨Q, hQS.1⟩ :=
    rayTime_unique hD C hN hε hεh ⟨Q, hQS.1⟩ hsQ_Icc (by rwa [hPeq])
  refine ⟨⟨Q, hQS.1⟩, Subtype.ext ?_⟩
  change Q + rayTime hD C hN hε hεh ⟨Q, hQS.1⟩ • C.hvec Q = P
  rw [← ht_eq, hPeq]

/-- Continuity of `rayTime` (by compactness of `[0, 2ε / c]` and uniqueness of the solution). -/
lemma continuous_rayTime {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN) :
    Continuous (rayTime hD C hN hε hεh) := by
  rw [continuous_iff_seqContinuous]
  intro u Q hu
  set T : ℝ := 2 * ε / C.cCone
  by_contra hnot
  have hnot' : ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (rayTime hD C hN hε hεh (u n)) (rayTime hD C hN hε hεh Q) := by
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    exact hnot
  obtain ⟨δ, hδ, hbad⟩ := hnot'
  have hfreq : ∃ᶠ n in atTop, δ ≤ dist (rayTime hD C hN hε hεh (u n)) (rayTime hD C hN hε hεh Q) :=
    Filter.frequently_atTop.mpr hbad
  obtain ⟨seq, hseq_mono, hseq_far⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hmem_Icc : ∀ n, rayTime hD C hN hε hεh (u (seq n)) ∈ Set.Icc 0 T := fun n =>
    (rayTime_spec hD C hN hε hεh (u (seq n))).1
  obtain ⟨t_lim, ht_lim_mem, ψ, hψ_mono, ht_tend⟩ :=
    isCompact_Icc.tendsto_subseq hmem_Icc
  have hu_sub : Tendsto (fun n => (u (seq (ψ n))).1) atTop (𝓝 Q.1) :=
    (continuous_subtype_val.tendsto Q).comp (hu.comp (hseq_mono.comp hψ_mono).tendsto_atTop)
  have harg_tend : Tendsto (fun n => (u (seq (ψ n))).1 + rayTime hD C hN hε hεh (u (seq (ψ n))) •
      C.hvec (u (seq (ψ n))).1) atTop (𝓝 (Q.1 + t_lim • C.hvec Q.1)) :=
    hu_sub.add (ht_tend.smul ((C.hvec_smooth.continuous.tendsto Q.1).comp hu_sub))
  have hmoll_tend : Tendsto (fun n => mollInd d D ε ((u (seq (ψ n))).1 +
      rayTime hD C hN hε hεh (u (seq (ψ n))) • C.hvec (u (seq (ψ n))).1))
      atTop (𝓝 (mollInd d D ε (Q.1 + t_lim • C.hvec Q.1))) :=
    ((contDiff_mollInd d hD hε).continuous.tendsto _).comp harg_tend
  have hmoll_const : (fun n => mollInd d D ε ((u (seq (ψ n))).1 +
      rayTime hD C hN hε hεh (u (seq (ψ n))) • C.hvec (u (seq (ψ n))).1)) =
      fun _ => cLevel d C.L := by
    funext n; exact (rayTime_spec hD C hN hε hεh (u (seq (ψ n)))).2
  rw [hmoll_const] at hmoll_tend
  have hval_eq : mollInd d D ε (Q.1 + t_lim • C.hvec Q.1) = cLevel d C.L :=
    tendsto_nhds_unique hmoll_tend tendsto_const_nhds
  have ht_eq : t_lim = rayTime hD C hN hε hεh Q :=
    rayTime_unique hD C hN hε hεh Q ht_lim_mem hval_eq
  rw [ht_eq] at ht_tend
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht_tend δ hδ
  have h1 : dist (rayTime hD C hN hε hεh (u (seq (ψ N₀)))) (rayTime hD C hN hε hεh Q) < δ :=
    hN₀ N₀ le_rfl
  have h2 : δ ≤ dist (rayTime hD C hN hε hεh (u (seq (ψ N₀)))) (rayTime hD C hN hε hεh Q) :=
    hseq_far (ψ N₀)
  linarith

/-- The boundary homeomorphism `Λ_ε : frontier D ≃ₜ frontier (approxDomain C ε)`. -/
noncomputable def boundaryHomeo {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (hBdd : Bornology.IsBounded D) (C : CoverData d D) (hN : 0 < C.N)
    {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN) :
    frontier D ≃ₜ frontier (approxDomain C ε) := by
  have hK : IsCompact (frontier D) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier, hBdd.closure.subset frontier_subset_closure⟩
  haveI : CompactSpace (frontier D) := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (rayMap hD C hN hε hεh) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.add
      ((continuous_rayTime hD C hN hε hεh).smul (C.hvec_smooth.continuous.comp continuous_subtype_val))
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (rayMap hD C hN hε hεh)
      ⟨rayMap_injective hD C hN hε hεh, rayMap_surjective hD C hN hε hεh⟩)
    hcont

lemma boundaryHomeo_apply {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (hBdd : Bornology.IsBounded D) (C : CoverData d D) (hN : 0 < C.N)
    {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN) (Q : frontier D) :
    (boundaryHomeo hD hBdd C hN hε hεh Q : Rn (d + 1)) =
      Q.1 + rayTime hD C hN hε hεh Q • C.hvec Q.1 :=
  rfl

lemma boundaryHomeo_dist_le {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (hBdd : Bornology.IsBounded D) (C : CoverData d D) (hN : 0 < C.N)
    {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN) (Q : frontier D) :
    ‖(Q : Rn (d + 1)) - (boundaryHomeo hD hBdd C hN hε hεh Q : Rn (d + 1))‖ ≤
      2 * ε / C.cCone := by
  rw [boundaryHomeo_apply, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (rayTime_spec hD C hN hε hεh Q).1.1]
  have hQnear : ∃ Q' ∈ frontier D, dist Q.1 Q' < C.δ₀ := ⟨Q.1, Q.2, by simp [C.hδ₀]⟩
  have h1 : ‖C.hvec Q.1‖ ≤ 1 := C.norm_hvec_le_one hQnear
  have h2 : rayTime hD C hN hε hεh Q ≤ 2 * ε / C.cCone := (rayTime_spec hD C hN hε hεh Q).1.2
  nlinarith [(rayTime_spec hD C hN hε hεh Q).1.1]

/-! ### Section 5: Area Formula for Lipschitz Graphs & Part (iv) (Surface Measure Weights) -/

/-- Matrix determinant lemma for rank-one perturbations of the identity:
`det (id + l.smulRight u) = 1 + l u`. -/
lemma det_id_add_smulRight {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] ℝ) (u : E) :
    (LinearMap.id + l.smulRight u).det = 1 + l u := by
  by_cases hl : l = 0
  · subst hl
    simp [LinearMap.smulRight_zero]
  · have hex : ∃ w : E, l w ≠ 0 := by
      by_contra h
      push Not at h
      exact hl (LinearMap.ext h)
    obtain ⟨w, hw⟩ := hex
    set w₀ : E := (l w)⁻¹ • w
    have hlw₀ : l w₀ = 1 := by simp [w₀, map_smul, inv_mul_cancel₀ hw]
    set K : Submodule ℝ E := LinearMap.ker l
    set m : ℕ := Module.finrank ℝ K
    let bK : Module.Basis (Fin m) ℝ K := Module.finBasis ℝ K
    let v : Fin (m + 1) → E := Fin.cons w₀ (fun i : Fin m => (bK i : E))
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc0 : c 0 = 0 := by
        have h1 := congrArg l hc
        rw [map_sum, map_zero, Fin.sum_univ_succ] at h1
        have h2 : ∑ i : Fin m, l (c i.succ • v i.succ) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_smul]
          have hmem : (bK i : E) ∈ K := (bK i).2
          have hzero : l (bK i : E) = 0 := LinearMap.mem_ker.mp hmem
          simp [v, hzero]
        rw [h2, add_zero, map_smul] at h1
        simpa [v, hlw₀] using h1
      have hrest : ∑ i : Fin m, c i.succ • (bK i : E) = 0 := by
        rw [Fin.sum_univ_succ] at hc
        simpa [v, hc0] using hc
      have hrestK : ∑ i : Fin m, c i.succ • bK i = 0 := by
        apply Subtype.ext
        simpa using hrest
      have hci : ∀ i : Fin m, c i.succ = 0 :=
        Fintype.linearIndependent_iff.mp bK.linearIndependent _ hrestK
      intro j
      refine Fin.cases hc0 hci j
    have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
      intro x _
      set xK : E := x - l x • w₀
      have hxK : xK ∈ K := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hlw₀, smul_eq_mul, mul_one, sub_self]
      have hxK_span : xK ∈ Submodule.span ℝ (Set.range v) := by
        have h1 : (⟨xK, hxK⟩ : K) ∈ Submodule.span ℝ (Set.range bK) := by
          rw [bK.span_eq]; trivial
        have h2 : K.subtype ⟨xK, hxK⟩ ∈
            Submodule.map K.subtype (Submodule.span ℝ (Set.range bK)) :=
          Submodule.mem_map_of_mem h1
        rw [Submodule.map_span] at h2
        refine Submodule.span_mono ?_ h2
        rintro y ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i.succ, rfl⟩
      have hw₀_span : l x • w₀ ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      have heq : x = xK + l x • w₀ := by simp [xK]
      rw [heq]
      exact Submodule.add_mem _ hxK_span hw₀_span
    let b : Module.Basis (Fin (m + 1)) ℝ E := Module.Basis.mk hv_li hv_span
    have hb0 : b 0 = w₀ := by simp [b, v]
    have hbsucc : ∀ i : Fin m, b i.succ = (bK i : E) := fun i => by simp [b, v]
    have hbrepr0 : ∀ x : E, b.repr x 0 = l x := by
      intro x
      have hx := (b.sum_repr x).symm
      have h1 := congrArg l hx
      rw [map_sum, Fin.sum_univ_succ] at h1
      have h2 : ∑ i : Fin m, l ((b.repr x i.succ) • b i.succ) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, hbsucc i]
        have hzero : l (bK i : E) = 0 := LinearMap.mem_ker.mp (bK i).2
        simp [hzero]
      rw [h2, add_zero, map_smul, hb0, hlw₀, smul_eq_mul, mul_one] at h1
      exact h1.symm
    set T : E →ₗ[ℝ] E := LinearMap.id + l.smulRight u
    set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := LinearMap.toMatrix b b T
    rw [← LinearMap.det_toMatrix b T]
    change M.det = 1 + l u
    have hM00 : M 0 0 = 1 + l u := by
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, hbrepr0, hb0]
      simp [T, hlw₀]
    have hM0s : ∀ j : Fin m, M 0 j.succ = 0 := by
      intro j
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, hbrepr0, hbsucc j]
      have hzero : l (bK j : E) = 0 := LinearMap.mem_ker.mp (bK j).2
      simp [T, hzero]
    have hMsub : M.submatrix Fin.succ (0 : Fin (m + 1)).succAbove = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.one_apply]
      dsimp only [M]
      rw [LinearMap.toMatrix_apply]
      have hT : T (b j.succ) = b j.succ := by
        rw [hbsucc j]
        have hzero : l (bK j : E) = 0 := LinearMap.mem_ker.mp (bK j).2
        simp [T, hzero]
      rw [hT, b.repr_self]
      simp [Finsupp.single_apply, Fin.succ_inj, eq_comm]
    rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin m, (-1 : ℝ) ^ (j.succ : ℕ) * M 0 j.succ *
        (M.submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hM0s j, mul_zero, zero_mul]
    rw [hrest, add_zero, hM00, hMsub, Matrix.det_one]
    simp

/-- Linear graph map `x ↦ (x, L x)` from `ℝ^d` to `ℝ^{d+1}`. -/
noncomputable def graphCLM (d : ℕ) (L : Rn d →L[ℝ] ℝ) : Rn d →L[ℝ] Rn (d + 1) :=
  (mkPointCLM d).comp ((ContinuousLinearMap.id ℝ (Rn d)).prod L)

@[simp] lemma graphCLM_apply (d : ℕ) (L : Rn d →L[ℝ] ℝ) (x : Rn d) :
    graphCLM d L x = mkPoint d x (L x) := rfl

/-- `normDet` of the linear graph map `x ↦ (x, L x)` is `√(1 + ‖L‖^2)`. -/
lemma normDet_graphCLM (d : ℕ) (L : Rn d →L[ℝ] ℝ) :
    (graphCLM d L).toLinearMap.normDet = Real.sqrt (1 + ‖L‖ ^ 2) := by
  set T : Rn d →ₗ[ℝ] Rn (d + 1) := (graphCLM d L).toLinearMap
  have hsq : T.normDet ^ 2 = (T.adjoint ∘ₗ T).det := by
    simpa using LinearMap.normDet_sq T
  set v : Rn d := (InnerProductSpace.toDual ℝ (Rn d)).symm L
  have hv_inner : ∀ x : Rn d, inner ℝ v x = L x := fun x => by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Rn d) (y := L) (x := x)
    exact this
  have hadj : T.adjoint ∘ₗ T = LinearMap.id + L.toLinearMap.smulRight v := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    simp only [T, ContinuousLinearMap.coe_coe, graphCLM_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hv_inner]
    -- Compute `inner ℝ (mkPoint d x (L x)) (mkPoint d y (L y))`
    have hinner : inner ℝ (mkPoint d x (L x)) (mkPoint d y (L y)) =
        inner ℝ x y + L x * L y := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_castSucc, mkPoint, WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      ring
    exact hinner
  have hdet : (T.adjoint ∘ₗ T).det = 1 + ‖L‖ ^ 2 := by
    rw [hadj, det_id_add_smulRight]
    have hLv : L v = ‖L‖ ^ 2 := by
      rw [← hv_inner v, real_inner_self_eq_norm_sq]
      simp [v]
    rw [ContinuousLinearMap.coe_coe, hLv]
  have hnn : 0 ≤ T.normDet := T.normDet_nonneg
  rw [← Real.sqrt_sq hnn, hsq, hdet]

/-- `LipschitzOnWith` bound for `d`-dimensional Euclidean Hausdorff measure. -/
lemma lipschitzOnWith_euclideanHausdorffMeasure_image_le {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {d : ℕ} {K : ℝ≥0} {f : X → Y} {s : Set X} (hf : LipschitzOnWith K f s) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def]
  have h1 := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d)
  rw [ENNReal.rpow_natCast] at h1
  set c : ℝ≥0∞ := (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞)
  calc c * μH[(d : ℝ)] (f '' s)
      ≤ c * ((K : ℝ≥0∞) ^ d * μH[(d : ℝ)] s) := mul_le_mul_right h1 c
    _ = (K : ℝ≥0∞) ^ d * (c * μH[(d : ℝ)] s) := by ring

/-- Indicator of a function continuous on an open set is Borel measurable. -/
lemma measurable_indicator_of_continuousOn_isOpen {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {s : Set X} {f : X → Y} (hs : IsOpen s) (hf : ContinuousOn f s) :
    Measurable (Set.indicator s f) := by
  refine measurable_of_isOpen fun U hU => ?_
  have heq : (Set.indicator s f) ⁻¹' U =
      (s ∩ f ⁻¹' U) ∪ (sᶜ ∩ (if (0 : Y) ∈ U then Set.univ else ∅)) := by
    ext x
    by_cases hx : x ∈ s
    · simp [Set.indicator_of_mem hx, hx]
    · by_cases h0 : (0 : Y) ∈ U <;> simp [Set.indicator_of_notMem hx, hx, h0]
  rw [heq]
  refine (hf.isOpen_inter_preimage hs hU).measurableSet.union (hs.measurableSet.compl.inter ?_)
  split_ifs <;> simp

/-- Graph image of a measurable subset of `B(0, r)` under a continuous function on `B(0, r)` is
Borel measurable. -/
lemma measurableSet_graph_image {d : ℕ} {r : ℝ} {φ : Rn d → ℝ}
    (hφ : ContinuousOn φ (Metric.ball 0 r)) {S : Set (Rn d)}
    (hS_sub : S ⊆ Metric.ball 0 r) (hS_meas : MeasurableSet S) :
    MeasurableSet ((fun x => mkPoint d x (φ x)) '' S) := by
  have heq : (fun x => mkPoint d x (φ x)) '' S =
      (projBase d ⁻¹' S) ∩
      { y : Rn (d + 1) | projBase d y ∈ Metric.ball 0 r ∧ projLast d y = φ (projBase d y) } := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa [projBase_mkPoint] using hx,
        by simpa [projBase_mkPoint] using hS_sub hx,
        by simp [projBase_mkPoint, projLast_mkPoint]⟩
    · rintro ⟨hyS, _, hlast⟩
      refine ⟨projBase d y, hyS, ?_⟩
      dsimp only
      rw [← hlast, mkPoint_projBase_projLast d y]
  rw [heq]
  refine (hS_meas.preimage (continuous_projBase d).measurable).inter ?_
  set U : Set (Rn (d + 1)) := projBase d ⁻¹' Metric.ball 0 r
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage (continuous_projBase d)
  have hcont_diff : ContinuousOn (fun y : Rn (d + 1) => projLast d y - φ (projBase d y)) U :=
    (continuous_projLast d).continuousOn.sub
      (hφ.comp (continuous_projBase d).continuousOn (fun _ hy => hy))
  have hset : { y : Rn (d + 1) | projBase d y ∈ Metric.ball 0 r ∧ projLast d y = φ (projBase d y) } =
      U \ (U ∩ (fun y : Rn (d + 1) => projLast d y - φ (projBase d y)) ⁻¹' {(0 : ℝ)}ᶜ) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero, U]
    tauto
  rw [hset]
  exact hU_open.measurableSet.diff
    (hcont_diff.isOpen_inter_preimage hU_open isClosed_singleton.isOpen_compl).measurableSet

/-- `1`-Lipschitz property of `t ↦ √(1 + t^2)` on `[0, ∞)`. -/
lemma abs_sqrt_one_add_sq_sub_le (a b : ℝ) :
    |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
  have ha : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsum : 0 < Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by linarith
  have hdiff : (Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)) *
      (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = (a - b) * (a + b) := by
    have h1 : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have h1 : |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| *
      (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = |a - b| * |a + b| := by
    rw [← abs_of_pos hsum, ← abs_mul, hdiff, abs_mul]
  have h2 : |a + b| ≤ Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by
    have ha1 : |a| ≤ Real.sqrt (1 + a ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hb1 : |b| ≤ Real.sqrt (1 + b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    exact le_trans (abs_add_le a b) (add_le_add ha1 hb1)
  nlinarith [abs_nonneg (a - b)]

/-- Area formula for Lipschitz graphs `x ↦ (x, φ x)` over measurable `S ⊆ B(0, r)`. -/
lemma hausdorffMeasure_graph_eq_lintegral {d : ℕ} {r : ℝ} (hr : 0 < r) {L : ℝ≥0}
    {φ : Rn d → ℝ} (hφ : LipschitzOnWith L φ (Metric.ball 0 r))
    {S : Set (Rn d)} (hS_sub : S ⊆ Metric.ball 0 r) (hS_meas : MeasurableSet S) :
    μHE[d] ((fun x => mkPoint d x (φ x)) '' S) =
      ∫⁻ x in S, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume := by
  set Φ : Rn d → Rn (d + 1) := fun x => mkPoint d x (φ x)
  have hΦ_inj : Function.Injective Φ := fun x y h => by
    have := congrArg (projBase d) h
    simpa [Φ] using this
  -- `Φ` is `K_Φ`-Lipschitz on `Metric.ball 0 r` with `K_Φ = 1 + L`
  have hΦ_lip : LipschitzOnWith (1 + L) Φ (Metric.ball 0 r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, ← mkPoint_sub, norm_mkPoint]
    have h1 : |φ x - φ y| ≤ (L : ℝ) * ‖x - y‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul x hx y hy
    have h2 : ‖x - y‖ ^ 2 + (φ x - φ y) ^ 2 ≤ ((1 + (L : ℝ)) * ‖x - y‖) ^ 2 := by
      have hsq : (φ x - φ y) ^ 2 ≤ ((L : ℝ) * ‖x - y‖) ^ 2 := by
        rw [← sq_abs (φ x - φ y)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
      have hLnn : 0 ≤ (L : ℝ) := L.2
      nlinarith
    calc Real.sqrt (‖x - y‖ ^ 2 + (φ x - φ y) ^ 2)
        ≤ Real.sqrt (((1 + (L : ℝ)) * ‖x - y‖) ^ 2) := Real.sqrt_le_sqrt h2
      _ = (1 + (L : ℝ)) * ‖x - y‖ := Real.sqrt_sq (by positivity)
      _ = ((1 + L : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  have hΦ_null : ∀ A ⊆ Metric.ball 0 r, volume A = 0 → μHE[d] (Φ '' A) = 0 := by
    intro A hA_sub hA0
    have hle := lipschitzOnWith_euclideanHausdorffMeasure_image_le (d := d) (hΦ_lip.mono hA_sub)
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume d, hA0, mul_zero] at hle
    exact le_antisymm hle bot_le
  -- Rademacher: a.e. `x ∈ S`, `φ` is differentiable at `x`
  have hae_diff : ∀ᵐ x ∂(volume.restrict S), DifferentiableAt ℝ φ x := by
    have h1 := hφ.ae_differentiableWithinAt_of_mem (μ := volume)
    have h1' : ∀ᵐ x ∂(volume.restrict S), x ∈ Metric.ball 0 r →
        DifferentiableWithinAt ℝ φ (Metric.ball 0 r) x :=
      ae_restrict_of_ae h1
    filter_upwards [h1', ae_restrict_mem hS_meas] with x hx hxS
    exact (hx (hS_sub hxS)).differentiableAt (Metric.isOpen_ball.mem_nhds (hS_sub hxS))
  -- For any `ε ∈ (0, 1)`, prove two-sided `(1 + ε)^(d + 1)` bounds!
  have hε_bounds : ∀ ε : ℝ, 0 < ε → ε < 1 →
      μHE[d] (Φ '' S) ≤ ENNReal.ofReal ((1 + ε) ^ (d + 1)) *
        ∫⁻ x in S, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume ∧
      ∫⁻ x in S, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume ≤
        ENNReal.ofReal ((1 + ε) ^ (d + 1)) * μHE[d] (Φ '' S) := by
    intro ε hε hε1
    -- Countable dense sequences in `Rn d →L[ℝ] ℝ` and `Rn d`
    obtain ⟨Tseq, hTdense⟩ := TopologicalSpace.exists_dense_seq (Rn d →L[ℝ] ℝ)
    obtain ⟨qseq, hqdense⟩ := TopologicalSpace.exists_dense_seq (Rn d)
    -- `A m k := { x ∈ S | ∀ y ∈ ball 0 r, ‖y - x‖ < 1/(k+1) → |φ y - φ x - T_m(y - x)| ≤ ε‖y - x‖ }`
    let A : ℕ → ℕ → Set (Rn d) := fun m k =>
      { x ∈ S | ∀ y ∈ Metric.ball 0 r, ‖y - x‖ < (1 : ℝ) / ((k : ℝ) + 1) →
          |φ y - φ x - Tseq m (y - x)| ≤ ε * ‖y - x‖ }
    have hA_meas : ∀ m k, MeasurableSet (A m k) := by
      intro m k
      have heq : A m k = S ∩ ⋂ y : Metric.ball (0 : Rn d) r,
          { x ∈ Metric.ball 0 r | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖y.1 - x‖ ∨
              |φ y.1 - φ x - Tseq m (y.1 - x)| ≤ ε * ‖y.1 - x‖ } := by
        ext x
        simp only [A, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
        constructor
        · rintro ⟨hxS, h⟩
          refine ⟨hxS, fun y hy => ⟨hS_sub hxS, ?_⟩⟩
          by_cases hlt : ‖y - x‖ < (1 : ℝ) / ((k : ℝ) + 1)
          · exact Or.inr (h y hy hlt)
          · exact Or.inl (le_of_not_gt hlt)
        · rintro ⟨hxS, h⟩
          refine ⟨hxS, fun y hy hlt => ?_⟩
          rcases (h y hy).2 with hge | hle
          · linarith
          · exact hle
      rw [heq]
      refine hS_meas.inter ?_
      -- Each fiber is relatively closed in `Metric.ball 0 r`, so their intersection is relatively closed in `Metric.ball 0 r`!
      have hrel_closed : ∀ y : Metric.ball (0 : Rn d) r,
          IsClosed { x : Metric.ball (0 : Rn d) r |
            (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖y.1 - x.1‖ ∨
            |φ y.1 - φ x.1 - Tseq m (y.1 - x.1)| ≤ ε * ‖y.1 - x.1‖ } := by
        intro y
        have hcont_x : Continuous (fun x : Metric.ball (0 : Rn d) r => x.1) := continuous_subtype_val
        have hcont_φ : Continuous (fun x : Metric.ball (0 : Rn d) r => φ x.1) :=
          hφ.continuousOn.comp_continuous hcont_x (fun x => x.2)
        have hcont_norm : Continuous (fun x : Metric.ball (0 : Rn d) r => ‖y.1 - x.1‖) :=
          (continuous_const.sub hcont_x).norm
        have h1 : IsClosed { x : Metric.ball (0 : Rn d) r | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖y.1 - x.1‖ } :=
          isClosed_le continuous_const hcont_norm
        have h2 : IsClosed { x : Metric.ball (0 : Rn d) r |
            |φ y.1 - φ x.1 - Tseq m (y.1 - x.1)| ≤ ε * ‖y.1 - x.1‖ } :=
          isClosed_le
            (((continuous_const.sub hcont_φ).sub ((Tseq m).continuous.comp (continuous_const.sub hcont_x))).abs)
            (continuous_const.mul hcont_norm)
        exact h1.union h2
      have hinter_closed : IsClosed (⋂ y : Metric.ball (0 : Rn d) r,
          { x : Metric.ball (0 : Rn d) r |
            (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖y.1 - x.1‖ ∨
            |φ y.1 - φ x.1 - Tseq m (y.1 - x.1)| ≤ ε * ‖y.1 - x.1‖ }) :=
        isClosed_iInter hrel_closed
      obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hinter_closed
      have hset_eq : (⋂ y : Metric.ball (0 : Rn d) r,
          { x ∈ Metric.ball 0 r | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖y.1 - x‖ ∨
              |φ y.1 - φ x - Tseq m (y.1 - x)| ≤ ε * ‖y.1 - x‖ }) =
          Metric.ball (0 : Rn d) r ∩ F := by
        ext x
        constructor
        · intro hx
          have hxB : x ∈ Metric.ball (0 : Rn d) r := by
            have h0 : (0 : Rn d) ∈ Metric.ball (0 : Rn d) r := Metric.mem_ball_self hr
            exact (Set.mem_iInter.mp hx ⟨0, h0⟩).1
          refine ⟨hxB, ?_⟩
          have : (⟨x, hxB⟩ : Metric.ball (0 : Rn d) r) ∈ Subtype.val ⁻¹' F := by
            rw [hF_eq]
            exact Set.mem_iInter.mpr fun y => (Set.mem_iInter.mp hx y).2
          exact this
        · rintro ⟨hxB, hxF⟩
          refine Set.mem_iInter.mpr fun y => ⟨hxB, ?_⟩
          have : (⟨x, hxB⟩ : Metric.ball (0 : Rn d) r) ∈ Subtype.val ⁻¹' F := hxF
          rw [hF_eq] at this
          exact Set.mem_iInter.mp this y
      rw [hset_eq]
      exact Metric.isOpen_ball.measurableSet.inter hF_closed.measurableSet
    -- Refine with balls `B(q_j, 1 / (2 * (k + 1)))` indexed by `ℕ ≃ ℕ × ℕ × ℕ`
    let enc : ℕ ≃ ℕ × ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ × ℕ)).symm
    let B : ℕ → Set (Rn d) := fun n =>
      let (m, k, j) := enc n
      A m k ∩ Metric.ball (qseq j) (1 / (2 * ((k : ℝ) + 1)))
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n =>
      (hA_meas (enc n).1 (enc n).2.1).inter Metric.isOpen_ball.measurableSet
    let E : ℕ → Set (Rn d) := disjointed B
    have hE_meas : ∀ n, MeasurableSet (E n) := MeasurableSet.disjointed hB_meas
    have hE_disj : Pairwise fun i j => Disjoint (E i) (E j) := fun i j hij =>
      disjoint_disjointed (f := B) hij
    have hE_sub_B : ∀ n, E n ⊆ B n := fun n => disjointed_subset B n
    have hE_sub_S : ∀ n, E n ⊆ S := fun n x hx => ((hE_sub_B n hx).1).1
    have hE_union : ⋃ n, E n = ⋃ n, B n := iUnion_disjointed
    -- Every differentiability point of `φ` in `S` lies in `⋃ n, E n`!
    have hdiff_sub : { x ∈ S | DifferentiableAt ℝ φ x } ⊆ ⋃ n, E n := by
      rw [hE_union]
      rintro x ⟨hxS, hxdiff⟩
      obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp (hTdense (fderiv ℝ φ x)) (ε / 2) (by positivity)
      rw [dist_eq_norm] at hm
      have hfd := hxdiff.hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfd
      have hev := Asymptotics.IsLittleO.bound hfd (show 0 < ε / 2 by positivity)
      obtain ⟨δ, hδ, hball_δ⟩ := Metric.eventually_nhds_iff.mp hev
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      have hxA : x ∈ A m k := by
        refine ⟨hxS, fun y hy hlt => ?_⟩
        have hyx_δ : dist (y - x) 0 < δ := by
          rw [dist_zero_right]
          exact lt_trans hlt hk
        have h1 : ‖φ (x + (y - x)) - φ x - fderiv ℝ φ x (y - x)‖ ≤ (ε / 2) * ‖y - x‖ :=
          hball_δ hyx_δ
        rw [add_sub_cancel, Real.norm_eq_abs] at h1
        have h2 : |fderiv ℝ φ x (y - x) - Tseq m (y - x)| ≤ (ε / 2) * ‖y - x‖ := by
          have : fderiv ℝ φ x (y - x) - Tseq m (y - x) = (fderiv ℝ φ x - Tseq m) (y - x) := rfl
          rw [this, ← Real.norm_eq_abs]
          calc ‖(fderiv ℝ φ x - Tseq m) (y - x)‖
              ≤ ‖fderiv ℝ φ x - Tseq m‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (ε / 2) * ‖y - x‖ := mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)
        have htri : |φ y - φ x - Tseq m (y - x)| ≤
            |φ y - φ x - fderiv ℝ φ x (y - x)| + |fderiv ℝ φ x (y - x) - Tseq m (y - x)| := by
          have : φ y - φ x - Tseq m (y - x) =
              (φ y - φ x - fderiv ℝ φ x (y - x)) + (fderiv ℝ φ x (y - x) - Tseq m (y - x)) := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hqdense x) (1 / (2 * ((k : ℝ) + 1))) (by positivity)
      refine Set.mem_iUnion.mpr ⟨enc.symm (m, k, j), ?_⟩
      simp only [B, Equiv.apply_symm_apply]
      exact ⟨hxA, Metric.mem_ball.mpr hj⟩
    -- Therefore `volume (S \ ⋃ n, E n) = 0`!
    have hrem_null : volume (S \ ⋃ n, E n) = 0 := by
      have hae' : ∀ᵐ x ∂volume, x ∈ S → DifferentiableAt ℝ φ x :=
        (ae_restrict_iff' hS_meas).mp hae_diff
      rw [ae_iff] at hae'
      refine measure_mono_null (fun x hx => ?_) hae'
      simp only [Set.mem_setOf_eq, Classical.not_imp]
      exact ⟨hx.1, fun hd => hx.2 (hdiff_sub ⟨hx.1, hd⟩)⟩
    have hrem_H0 : μHE[d] (Φ '' (S \ ⋃ n, E n)) = 0 :=
      hΦ_null _ (Set.diff_subset.trans hS_sub) hrem_null
    -- On each piece `E n`, prove both bounds!
    have hpiece : ∀ n : ℕ,
        μHE[d] (Φ '' E n) ≤ ENNReal.ofReal ((1 + ε) ^ (d + 1)) *
          ∫⁻ x in E n, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume ∧
        ∫⁻ x in E n, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume ≤
          ENNReal.ofReal ((1 + ε) ^ (d + 1)) * μHE[d] (Φ '' E n) := by
      intro n
      set m := (enc n).1
      set k := (enc n).2.1
      set j := (enc n).2.2
      set Ln : Rn d →L[ℝ] ℝ := Tseq m
      set Gn : Rn d →L[ℝ] Rn (d + 1) := graphCLM d Ln
      have hpair : ∀ x ∈ E n, ∀ y ∈ E n, |φ y - φ x - Ln (y - x)| ≤ ε * ‖y - x‖ := by
        intro x hx y hy
        have hxB := hE_sub_B n hx
        have hyB := hE_sub_B n hy
        have hdist : ‖y - x‖ < (1 : ℝ) / ((k : ℝ) + 1) := by
          have hx_q : dist x (qseq j) < 1 / (2 * ((k : ℝ) + 1)) := Metric.mem_ball.mp hxB.2
          have hy_q : dist y (qseq j) < 1 / (2 * ((k : ℝ) + 1)) := Metric.mem_ball.mp hyB.2
          have htri : dist y x ≤ dist y (qseq j) + dist (qseq j) x := dist_triangle _ _ _
          rw [dist_comm (qseq j) x] at htri
          rw [← dist_eq_norm]
          calc dist y x < 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := by linarith
            _ = 1 / ((k : ℝ) + 1) := by field_simp; ring
        exact hxB.1.2 y (hS_sub (hE_sub_S n hy)) hdist
      set Kε : ℝ≥0 := ⟨1 + ε, by positivity⟩
      -- `Φ ∘ projBase d` is `Kε`-Lipschitz on `Gn '' E n`
      have hlip_up : LipschitzOnWith Kε (Φ ∘ projBase d) (Gn '' E n) := by
        refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ => ?_
        rcases hp₁ with ⟨x, hx, rfl⟩
        rcases hp₂ with ⟨y, hy, rfl⟩
        simp only [Function.comp_apply, Gn, graphCLM_apply, projBase_mkPoint, dist_eq_norm]
        have h1 : |φ x - φ y - Ln (x - y)| ≤ ε * ‖x - y‖ := hpair y hy x hx
        have hdiff : Φ x - Φ y = (Gn x - Gn y) + mkPoint d 0 (φ x - φ y - Ln (x - y)) := by
          simp only [Φ, Gn, graphCLM_apply, ← mkPoint_sub, ← mkPoint_add, add_zero, map_sub]
          congr 1; ring
        have hnorm_xy : ‖x - y‖ ≤ ‖Gn x - Gn y‖ := by
          have : projBase d (Gn x - Gn y) = x - y := by
            simp [Gn, graphCLM_apply, ← mkPoint_sub]
          rw [← this]
          exact norm_projBase_le d _
        calc ‖Φ x - Φ y‖
            = ‖(Gn x - Gn y) + mkPoint d 0 (φ x - φ y - Ln (x - y))‖ := by rw [hdiff]
          _ ≤ ‖Gn x - Gn y‖ + ‖mkPoint d 0 (φ x - φ y - Ln (x - y))‖ := norm_add_le _ _
          _ = ‖Gn x - Gn y‖ + |φ x - φ y - Ln (x - y)| := by
              rw [norm_mkPoint]; simp [Real.sqrt_sq_eq_abs]
          _ ≤ ‖Gn x - Gn y‖ + ε * ‖x - y‖ := add_le_add_right h1 _
          _ ≤ ‖Gn x - Gn y‖ + ε * ‖Gn x - Gn y‖ :=
              add_le_add_right (mul_le_mul_of_nonneg_left hnorm_xy hε.le) _
          _ = (Kε : ℝ) * ‖Gn x - Gn y‖ := by
              change ‖Gn x - Gn y‖ + ε * ‖Gn x - Gn y‖ = (1 + ε) * ‖Gn x - Gn y‖; ring
      -- `Gn ∘ projBase d` is `Kε`-Lipschitz on `Φ '' E n`
      have hlip_dn : LipschitzOnWith Kε (Gn ∘ projBase d) (Φ '' E n) := by
        refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ => ?_
        rcases hp₁ with ⟨x, hx, rfl⟩
        rcases hp₂ with ⟨y, hy, rfl⟩
        simp only [Function.comp_apply, Φ, projBase_mkPoint, dist_eq_norm]
        have h1 : |φ x - φ y - Ln (x - y)| ≤ ε * ‖x - y‖ := hpair y hy x hx
        have hdiff : Gn x - Gn y = (Φ x - Φ y) + mkPoint d 0 (-(φ x - φ y - Ln (x - y))) := by
          simp only [Φ, Gn, graphCLM_apply, ← mkPoint_sub, ← mkPoint_add, add_zero, map_sub]
          congr 1; ring
        have hnorm_xy : ‖x - y‖ ≤ ‖Φ x - Φ y‖ := by
          have : projBase d (Φ x - Φ y) = x - y := by
            simp [Φ, ← mkPoint_sub]
          rw [← this]
          exact norm_projBase_le d _
        calc ‖Gn x - Gn y‖
            = ‖(Φ x - Φ y) + mkPoint d 0 (-(φ x - φ y - Ln (x - y)))‖ := by rw [hdiff]
          _ ≤ ‖Φ x - Φ y‖ + ‖mkPoint d 0 (-(φ x - φ y - Ln (x - y)))‖ := norm_add_le _ _
          _ = ‖Φ x - Φ y‖ + |φ x - φ y - Ln (x - y)| := by
              rw [norm_mkPoint, norm_zero, zero_pow two_ne_zero, zero_add, neg_sq, Real.sqrt_sq_eq_abs]
          _ ≤ ‖Φ x - Φ y‖ + ε * ‖x - y‖ := add_le_add_right h1 _
          _ ≤ ‖Φ x - Φ y‖ + ε * ‖Φ x - Φ y‖ :=
              add_le_add_right (mul_le_mul_of_nonneg_left hnorm_xy hε.le) _
          _ = (Kε : ℝ) * ‖Φ x - Φ y‖ := by
              change ‖Φ x - Φ y‖ + ε * ‖Φ x - Φ y‖ = (1 + ε) * ‖Φ x - Φ y‖; ring
      -- `μHE[d] (Gn '' E n) = √(1 + ‖Ln‖^2) * volume (E n)`
      have hGn_meas : μHE[d] (Gn '' E n) =
          ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) * volume (E n) := by
        have h1 := LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume Gn.toLinearMap (E n)
        have hfin : Module.finrank ℝ (Rn d) = d := by
          simp [Rn, finrank_euclideanSpace_fin]
        rw [hfin, normDet_graphCLM] at h1
        exact h1
      have himg_up : (Φ ∘ projBase d) '' (Gn '' E n) = Φ '' E n := by
        ext p; simp [Gn, graphCLM_apply, projBase_mkPoint]
      have himg_dn : (Gn ∘ projBase d) '' (Φ '' E n) = Gn '' E n := by
        ext p; simp [Φ, projBase_mkPoint]
      have hK_eq : (Kε : ℝ≥0∞) ^ d = ENNReal.ofReal ((1 + ε) ^ d) := by
        rw [ENNReal.ofReal_pow (by positivity)]
        congr 1
        exact (ENNReal.ofReal_eq_coe_nnreal (show (0 : ℝ) ≤ 1 + ε by positivity)).symm
      have hH_le_Gn : μHE[d] (Φ '' E n) ≤
          ENNReal.ofReal ((1 + ε) ^ d) * (ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) * volume (E n)) := by
        rw [← himg_up, ← hGn_meas]
        have hle := lipschitzOnWith_euclideanHausdorffMeasure_image_le (d := d) hlip_up
        rwa [hK_eq] at hle
      have hGn_le_H : ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) * volume (E n) ≤
          ENNReal.ofReal ((1 + ε) ^ d) * μHE[d] (Φ '' E n) := by
        rw [← hGn_meas, ← himg_dn]
        have hle := lipschitzOnWith_euclideanHausdorffMeasure_image_le (d := d) hlip_dn
        rwa [hK_eq] at hle
      -- At every differentiability point `x ∈ E n`, `‖fderiv ℝ φ x - Ln‖ ≤ ε`!
      have hfd_close : ∀ x ∈ E n, DifferentiableAt ℝ φ x → ‖fderiv ℝ φ x - Ln‖ ≤ ε := by
        intro x hx hxdiff
        refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
        have hxA : x ∈ A m k := (hE_sub_B n hx).1
        have hxB : x ∈ Metric.ball (0 : Rn d) r := hS_sub (hE_sub_S n hx)
        have hderiv : HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
          have h0 : x + (0 : ℝ) • v = x := by simp
          have h2 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v) := by
            rw [h0]; exact hxdiff.hasFDerivAt
          exact h2.comp_hasDerivAt 0 h1
        have htend := hderiv.tendsto_slope_zero_right
        have hslope_sub : Tendsto (fun t : ℝ => |t⁻¹ * (φ (x + t • v) - φ x) - Ln v|)
            (𝓝[>] 0) (𝓝 |fderiv ℝ φ x v - Ln v|) := by
          have h1 := (htend.sub_const (Ln v)).abs
          refine h1.congr' (Filter.Eventually.of_forall fun t => ?_)
          simp [slope_def_field, div_eq_inv_mul]
        have hev_le : ∀ᶠ t : ℝ in 𝓝[>] 0, |t⁻¹ * (φ (x + t • v) - φ x) - Ln v| ≤ ε * ‖v‖ := by
          have hcont : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
            (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
          have hnhds1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ Metric.ball 0 r :=
            hcont.preimage_mem_nhds (by simpa using Metric.isOpen_ball.mem_nhds hxB)
          have hnhds2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖(x + t • v) - x‖ < (1 : ℝ) / ((k : ℝ) + 1) := by
            have hcont2 : ContinuousAt (fun t : ℝ => ‖(x + t • v) - x‖) 0 :=
              ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm.continuousAt
            exact hcont2.preimage_mem_nhds (Iio_mem_nhds (by simp; positivity))
          filter_upwards [nhdsWithin_le_nhds hnhds1, nhdsWithin_le_nhds hnhds2,
            self_mem_nhdsWithin] with t htB htnorm htpos
          have htpos' : (0 : ℝ) < t := htpos
          have hbound := hxA.2 (x + t • v) htB htnorm
          rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
            Real.norm_of_nonneg htpos'.le] at hbound
          have hdiv : |t⁻¹ * (φ (x + t • v) - φ x) - Ln v| =
              t⁻¹ * |φ (x + t • v) - φ x - t * Ln v| := by
            conv_rhs => rw [← abs_of_pos (inv_pos.mpr htpos'), ← abs_mul]
            congr 1
            have h1 : t⁻¹ * (φ (x + t • v) - φ x - t * Ln v) =
                t⁻¹ * (φ (x + t • v) - φ x) - (t⁻¹ * t) * Ln v := by ring
            rw [h1, inv_mul_cancel₀ htpos'.ne', one_mul]
          rw [hdiv]
          calc t⁻¹ * |φ (x + t • v) - φ x - t * Ln v|
              ≤ t⁻¹ * (ε * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr htpos'.le)
            _ = ε * ‖v‖ := by field_simp [htpos'.ne']
        exact le_of_tendsto hslope_sub hev_le
      -- Compare `√(1 + ‖Ln‖^2)` and `√(1 + ‖fderiv ℝ φ x‖^2)` a.e. on `E n`
      have hae_En : ∀ᵐ x ∂(volume.restrict (E n)), DifferentiableAt ℝ φ x :=
        ae_mono (Measure.restrict_mono (hE_sub_S n) le_rfl) hae_diff
      have hsqrt_le1 : ∀ᵐ x ∂(volume.restrict (E n)),
          ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) ≤
            ENNReal.ofReal (1 + ε) * ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) := by
        filter_upwards [hae_En, ae_restrict_mem (hE_meas n)] with x hxdiff hxE
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hclose := hfd_close x hxE hxdiff
        have hnorm_diff : |‖fderiv ℝ φ x‖ - ‖Ln‖| ≤ ε :=
          le_trans (abs_norm_sub_norm_le _ _) hclose
        have hsq_diff := le_trans (abs_sqrt_one_add_sq_sub_le ‖fderiv ℝ φ x‖ ‖Ln‖) hnorm_diff
        have hge1 : 1 ≤ Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
        have := (abs_le.mp hsq_diff).1
        nlinarith
      have hsqrt_le2 : ∀ᵐ x ∂(volume.restrict (E n)),
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ≤
            ENNReal.ofReal (1 + ε) * ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) := by
        filter_upwards [hae_En, ae_restrict_mem (hE_meas n)] with x hxdiff hxE
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hclose := hfd_close x hxE hxdiff
        have hnorm_diff : |‖fderiv ℝ φ x‖ - ‖Ln‖| ≤ ε :=
          le_trans (abs_norm_sub_norm_le _ _) hclose
        have hsq_diff := le_trans (abs_sqrt_one_add_sq_sub_le ‖fderiv ℝ φ x‖ ‖Ln‖) hnorm_diff
        have hge1 : 1 ≤ Real.sqrt (1 + ‖Ln‖ ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
        have := (abs_le.mp hsq_diff).2
        nlinarith
      have hpow : ENNReal.ofReal ((1 + ε) ^ d) * ENNReal.ofReal (1 + ε) =
          ENNReal.ofReal ((1 + ε) ^ (d + 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity), pow_succ]
      constructor
      · have hint1 : ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) * volume (E n) ≤
            ENNReal.ofReal (1 + ε) *
              ∫⁻ x in E n, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume := by
          calc ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) * volume (E n)
              = ∫⁻ _ in E n, ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) ∂volume := by
                rw [setLIntegral_const]
            _ ≤ ∫⁻ x in E n, ENNReal.ofReal (1 + ε) *
                  ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume :=
                lintegral_mono_ae hsqrt_le1
            _ = ENNReal.ofReal (1 + ε) *
                  ∫⁻ x in E n, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume :=
                lintegral_const_mul' _ _ (by simp)
        calc μHE[d] (Φ '' E n)
            ≤ ENNReal.ofReal ((1 + ε) ^ d) *
                (ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) * volume (E n)) := hH_le_Gn
          _ ≤ ENNReal.ofReal ((1 + ε) ^ d) * (ENNReal.ofReal (1 + ε) *
                ∫⁻ x in E n, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume) :=
              mul_le_mul_right hint1 _
          _ = ENNReal.ofReal ((1 + ε) ^ (d + 1)) *
                ∫⁻ x in E n, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume := by
              rw [← mul_assoc, hpow]
      · have hint2 : ∫⁻ x in E n, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume ≤
            ENNReal.ofReal (1 + ε) *
              (ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) * volume (E n)) := by
          calc ∫⁻ x in E n, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume
              ≤ ∫⁻ _ in E n, ENNReal.ofReal (1 + ε) *
                  ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) ∂volume :=
                lintegral_mono_ae hsqrt_le2
            _ = ENNReal.ofReal (1 + ε) * ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) * volume (E n) := by
                rw [setLIntegral_const]
            _ = ENNReal.ofReal (1 + ε) *
                  (ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) * volume (E n)) := by rw [mul_assoc]
        calc ∫⁻ x in E n, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume
            ≤ ENNReal.ofReal (1 + ε) *
                (ENNReal.ofReal (Real.sqrt (1 + ‖Ln‖ ^ 2)) * volume (E n)) := hint2
          _ ≤ ENNReal.ofReal (1 + ε) * (ENNReal.ofReal ((1 + ε) ^ d) * μHE[d] (Φ '' E n)) :=
              mul_le_mul_right hGn_le_H _
          _ = ENNReal.ofReal ((1 + ε) ^ (d + 1)) * μHE[d] (Φ '' E n) := by
              rw [← mul_assoc, mul_comm (ENNReal.ofReal (1 + ε)), hpow]
    -- Sum over `n : ℕ` and combine with the null remainder!
    have hS_decomp : S = (⋃ n, E n) ∪ (S \ ⋃ n, E n) := by
      ext x; constructor
      · intro hx; by_cases h : x ∈ ⋃ n, E n
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      · rintro (hx | hx)
        · rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩; exact hE_sub_S n hn
        · exact hx.1
    have hH_sum : μHE[d] (Φ '' S) = ∑' n, μHE[d] (Φ '' E n) := by
      have h1 : Φ '' S = (⋃ n, Φ '' E n) ∪ (Φ '' (S \ ⋃ n, E n)) := by
        conv_lhs => rw [hS_decomp]
        rw [Set.image_union, Set.image_iUnion]
      have hdisj_img : Pairwise fun i j => Disjoint (Φ '' E i) (Φ '' E j) := fun i j hij =>
        Set.disjoint_image_of_injective hΦ_inj (hE_disj hij)
      have hmeas_img : ∀ n, MeasurableSet (Φ '' E n) := fun n =>
        measurableSet_graph_image hφ.continuousOn ((hE_sub_S n).trans hS_sub) (hE_meas n)
      have hU_eq : μHE[d] (⋃ n, Φ '' E n) = ∑' n, μHE[d] (Φ '' E n) :=
        measure_iUnion hdisj_img hmeas_img
      rw [h1, ← hU_eq]
      exact le_antisymm
        (le_trans (measure_union_le _ _) (by rw [hrem_H0, add_zero]))
        (measure_mono Set.subset_union_left)
    have hI_sum : ∫⁻ x in S, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume =
        ∑' n, ∫⁻ x in E n, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume := by
      have h1 : volume.restrict S = volume.restrict (⋃ n, E n) := by
        have hsubU : (⋃ n, E n) ⊆ S := Set.iUnion_subset hE_sub_S
        have hae_eq : (S : Set (Rn d)) =ᵐ[volume] (⋃ n, E n : Set (Rn d)) := by
          rw [ae_eq_set]
          exact ⟨hrem_null, measure_mono_null (Set.diff_eq_empty.mpr hsubU ▸ Set.Subset.refl _) measure_empty⟩
        exact Measure.restrict_congr_set hae_eq
      rw [h1, lintegral_iUnion hE_meas hE_disj]
    rw [hH_sum, hI_sum]
    constructor
    · rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun n => (hpiece n).1
    · rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun n => (hpiece n).2
  -- Both sides are finite, so let `ε = 1 / (k + 2) → 0`!
  set M_H := μHE[d] (Φ '' S)
  set I_g := ∫⁻ x in S, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume
  have hM_fin : M_H ≠ ⊤ := by
    have hle := lipschitzOnWith_euclideanHausdorffMeasure_image_le (d := d) (hΦ_lip.mono hS_sub)
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume d] at hle
    have hvol_fin : volume S < ⊤ :=
      lt_of_le_of_lt (measure_mono hS_sub) measure_ball_lt_top
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hvol_fin)).ne
  have hI_fin : I_g ≠ ⊤ := by
    have hfd_le : ∀ᵐ x ∂(volume.restrict S),
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ≤
          ENNReal.ofReal (Real.sqrt (1 + (L : ℝ) ^ 2)) := by
      filter_upwards [ae_restrict_mem hS_meas] with x hxS
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      have h1 : ‖fderiv ℝ φ x‖ ≤ (L : ℝ) :=
        norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball hφ (hS_sub hxS)
      nlinarith [norm_nonneg (fderiv ℝ φ x)]
    have hle : I_g ≤ ENNReal.ofReal (Real.sqrt (1 + (L : ℝ) ^ 2)) * volume S := by
      calc I_g ≤ ∫⁻ _ in S, ENNReal.ofReal (Real.sqrt (1 + (L : ℝ) ^ 2)) ∂volume :=
            lintegral_mono_ae hfd_le
        _ = ENNReal.ofReal (Real.sqrt (1 + (L : ℝ) ^ 2)) * volume S := by
            rw [setLIntegral_const]
    have hvol_fin : volume S < ⊤ :=
      lt_of_le_of_lt (measure_mono hS_sub) measure_ball_lt_top
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_fin)).ne
  have htend_fac : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 + (1 : ℝ) / ((k : ℝ) + 2)) ^ (d + 1)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (1 + (1 : ℝ) / ((k : ℝ) + 2)) ^ (d + 1)) atTop (𝓝 ((1 + 0) ^ (d + 1))) := by
      refine Tendsto.pow ?_ (d + 1)
      refine tendsto_const_nhds.add ?_
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [add_zero, one_pow] at h1
    have h2 := (ENNReal.continuous_ofReal.tendsto 1).comp h1
    simpa [Function.comp_def, ENNReal.ofReal_one] using h2
  refine le_antisymm ?_ ?_
  · have htend1 : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 + (1 : ℝ) / ((k : ℝ) + 2)) ^ (d + 1)) * I_g)
        atTop (𝓝 (1 * I_g)) :=
      ENNReal.Tendsto.mul_const htend_fac (Or.inr hI_fin)
    rw [one_mul] at htend1
    exact ge_of_tendsto htend1 (Filter.Eventually.of_forall fun k =>
      (hε_bounds (1 / ((k : ℝ) + 2)) (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith)).1)
  · have htend2 : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 + (1 : ℝ) / ((k : ℝ) + 2)) ^ (d + 1)) * M_H)
        atTop (𝓝 (1 * M_H)) :=
      ENNReal.Tendsto.mul_const htend_fac (Or.inr hM_fin)
    rw [one_mul] at htend2
    exact ge_of_tendsto htend2 (Filter.Eventually.of_forall fun k =>
      (hε_bounds (1 / ((k : ℝ) + 2)) (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith)).2)

/-- Measure identity: pushing forward `(volume.restrict S).withDensity √(1 + ‖∇φ‖^2)` along the
extended graph map `x ↦ (x, 1_{B(0, r)}(x) φ(x))` equals `(μHE[d]).restrict (graph '' S)`. -/
lemma measure_graph_eq_map_withDensity {d : ℕ} {r : ℝ} (hr : 0 < r) {L : ℝ≥0}
    {φ : Rn d → ℝ} (hφ : LipschitzOnWith L φ (Metric.ball 0 r))
    {S : Set (Rn d)} (hS_sub : S ⊆ Metric.ball 0 r) (hS_meas : MeasurableSet S) :
    (μHE[d]).restrict ((fun x => mkPoint d x (φ x)) '' S) =
      Measure.map (fun x => mkPoint d x (Set.indicator (Metric.ball 0 r) φ x))
        ((volume.restrict S).withDensity
          (fun x => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)))) := by
  set Φext : Rn d → Rn (d + 1) := fun x => mkPoint d x (Set.indicator (Metric.ball 0 r) φ x)
  have hΦext_meas : Measurable Φext := by
    have h1 : Measurable (Set.indicator (Metric.ball 0 r) φ) :=
      measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball hφ.continuousOn
    exact (continuous_mkPoint d).measurable.comp (measurable_id.prodMk h1)
  have hΦext_eq : ∀ x ∈ Metric.ball 0 r, Φext x = mkPoint d x (φ x) := fun x hx => by
    simp [Φext, Set.indicator_of_mem hx]
  ext T hT
  rw [Measure.restrict_apply hT, Measure.map_apply hΦext_meas hT,
    withDensity_apply _ (hΦext_meas hT)]
  set A : Set (Rn d) := S ∩ Φext ⁻¹' T
  have hA_sub : A ⊆ Metric.ball 0 r := Set.inter_subset_left.trans hS_sub
  have hA_meas : MeasurableSet A := hS_meas.inter (hΦext_meas hT)
  have hset_eq : T ∩ (fun x => mkPoint d x (φ x)) '' S = (fun x => mkPoint d x (φ x)) '' A := by
    ext y
    constructor
    · rintro ⟨hyT, x, hxS, rfl⟩
      refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
      show Φext x ∈ T
      rwa [hΦext_eq x (hS_sub hxS)]
    · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
      refine ⟨?_, x, hxS, rfl⟩
      have : Φext x ∈ T := hxT
      rwa [hΦext_eq x (hS_sub hxS)] at this
  rw [hset_eq, hausdorffMeasure_graph_eq_lintegral hr hφ hA_sub hA_meas,
    Measure.restrict_restrict (hΦext_meas hT), Set.inter_comm]

/-- Pushforward of `μHE[d]` along a chart graph map `x ↦ A⁻¹ (x, φ x)`! -/
lemma measure_chartGraph_eq_map_withDensity {d : ℕ} (Z : CoordCylinder d) {L : ℝ≥0}
    {φ : Rn d → ℝ} (hφ : LipschitzOnWith L φ (Metric.ball 0 Z.r))
    {S : Set (Rn d)} (hS_sub : S ⊆ Metric.ball 0 Z.r) (hS_meas : MeasurableSet S) :
    (μHE[d]).restrict ((fun x => Z.A.symm (mkPoint d x (φ x))) '' S) =
      Measure.map (fun x => Z.A.symm (mkPoint d x (Set.indicator (Metric.ball 0 Z.r) φ x)))
        ((volume.restrict S).withDensity
          (fun x => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)))) := by
  have h1 := measure_graph_eq_map_withDensity Z.hr hφ hS_sub hS_meas
  set Φext : Rn d → Rn (d + 1) := fun x => mkPoint d x (Set.indicator (Metric.ball 0 Z.r) φ x)
  have hΦext_meas : Measurable Φext :=
    (continuous_mkPoint d).measurable.comp
      (measurable_id.prodMk (measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball hφ.continuousOn))
  have hA_meas : Measurable Z.A.symm := Z.A.symm.continuous.measurable
  have hcomp_meas : Measurable (fun x => Z.A.symm (mkPoint d x (Set.indicator (Metric.ball 0 Z.r) φ x))) :=
    hA_meas.comp hΦext_meas
  ext T hT
  rw [Measure.restrict_apply hT, Measure.map_apply hcomp_meas hT]
  have hpre : Z.A.symm ⁻¹' (T ∩ (fun x => Z.A.symm (mkPoint d x (φ x))) '' S) =
      (Z.A.symm ⁻¹' T) ∩ (fun x => mkPoint d x (φ x)) '' S := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
    constructor
    · rintro ⟨hyT, x, hxS, hxy⟩
      exact ⟨hyT, x, hxS, Z.A.symm.injective hxy⟩
    · rintro ⟨hyT, x, hxS, rfl⟩
      exact ⟨hyT, x, hxS, rfl⟩
  have hleft : μHE[d] (T ∩ (fun x => Z.A.symm (mkPoint d x (φ x))) '' S) =
      ((μHE[d]).restrict ((fun x => mkPoint d x (φ x)) '' S)) (Z.A.symm ⁻¹' T) := by
    have himg : Z.A.symm '' (Z.A.symm ⁻¹' (T ∩ (fun x => Z.A.symm (mkPoint d x (φ x))) '' S)) =
        T ∩ (fun x => Z.A.symm (mkPoint d x (φ x))) '' S :=
      Set.image_preimage_eq _ Z.A.symm.surjective
    calc μHE[d] (T ∩ (fun x => Z.A.symm (mkPoint d x (φ x))) '' S)
        = μHE[d] (Z.A.symm '' (Z.A.symm ⁻¹' (T ∩ (fun x => Z.A.symm (mkPoint d x (φ x))) '' S))) := by
          rw [himg]
      _ = μHE[d] (Z.A.symm ⁻¹' (T ∩ (fun x => Z.A.symm (mkPoint d x (φ x))) '' S)) :=
          Z.A.symm.isometry.euclideanHausdorffMeasure_image _
      _ = ((μHE[d]).restrict ((fun x => mkPoint d x (φ x)) '' S)) (Z.A.symm ⁻¹' T) := by
          rw [Measure.restrict_apply (hA_meas hT), ← hpre]
  rw [hleft, h1, Measure.map_apply hΦext_meas (hA_meas hT)]
  rfl

/-- `μHE[d] (frontier D) < ⊤` for any bounded Lipschitz domain covered by `CoverData`. -/
lemma hausdorffMeasure_frontier_lt_top {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) :
    μHE[d] (frontier D) < ⊤ := by
  have hsub : frontier D ⊆ ⋃ k : Fin C.N,
      (fun x => (C.Z k).A.symm (mkPoint d x (C.φ k x))) '' Metric.ball 0 (C.Zstar k).r := by
    intro Q hQ
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (C.hcover hQ)
    refine Set.mem_iUnion.mpr ⟨k, projBase d ((C.Z k).A Q), ?_, ?_⟩
    · rw [mem_coordCylinder_iff, C.hA k] at hk; exact hk.1
    · have hkZ : Q ∈ (C.Z k).set := C.hball_Zstar k Q hk (Metric.mem_ball_self (by linarith [C.hδ₀]))
      have hlast : C.φ k (projBase d ((C.Z k).A Q)) = projLast d ((C.Z k).A Q) :=
        (chart_mem_frontier_iff hD (C.hchart k) hkZ).mp hQ
      dsimp only
      rw [hlast, mkPoint_projBase_projLast, AffineIsometryEquiv.symm_apply_apply]
  refine lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt (measure_iUnion_fintype_le _ _) ?_)
  rw [ENNReal.sum_lt_top]
  intro k _
  rw [show (fun x => (C.Z k).A.symm (mkPoint d x (C.φ k x))) '' Metric.ball 0 (C.Zstar k).r =
      (C.Z k).A.symm '' ((fun x => mkPoint d x (C.φ k x)) '' Metric.ball 0 (C.Zstar k).r) by
    rw [Set.image_image]]
  rw [(C.Z k).A.symm.isometry.euclideanHausdorffMeasure_image]
  have hsub_r : Metric.ball (0 : Rn d) (C.Zstar k).r ⊆ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr])
  rw [hausdorffMeasure_graph_eq_lintegral (C.Z k).hr (C.hLip k) hsub_r Metric.isOpen_ball.measurableSet]
  have hfd_le : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 (C.Zstar k).r)),
      ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2)) ≤
        ENNReal.ofReal (Real.sqrt (1 + (C.L : ℝ) ^ 2)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have h1 := norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (C.hLip k) (hsub_r hx)
    nlinarith [norm_nonneg (fderiv ℝ (C.φ k) x)]
  refine lt_of_le_of_lt (lintegral_mono_ae hfd_le) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-- Pushforward of `lintegral` along a Lipschitz chart graph map. -/
lemma lintegral_chartGraph_eq {d : ℕ} (Z : CoordCylinder d) {L : ℝ≥0}
    {φ : Rn d → ℝ} (hφ : LipschitzOnWith L φ (Metric.ball 0 Z.r))
    {S : Set (Rn d)} (hS_sub : S ⊆ Metric.ball 0 Z.r) (hS_meas : MeasurableSet S)
    {f : Rn (d + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Q in (fun x => Z.A.symm (mkPoint d x (φ x))) '' S, f Q ∂(μHE[d]) =
      ∫⁻ x in S, f (Z.A.symm (mkPoint d x (φ x))) *
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ∂volume := by
  set Φext : Rn d → Rn (d + 1) :=
    fun x => Z.A.symm (mkPoint d x (Set.indicator (Metric.ball 0 Z.r) φ x))
  have hΦext_meas : Measurable Φext :=
    Z.A.symm.continuous.measurable.comp
      ((continuous_mkPoint d).measurable.comp
        (measurable_id.prodMk (measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball hφ.continuousOn)))
  set g : Rn d → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2))
  have hg_meas : Measurable g :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp
        (measurable_const.add ((measurable_fderiv ℝ φ).norm.pow_const 2)))
  rw [measure_chartGraph_eq_map_withDensity Z hφ hS_sub hS_meas,
    lintegral_map hf hΦext_meas]
  change ∫⁻ x, (f ∘ Φext) x ∂((volume.restrict S).withDensity g) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hg_meas (hf.comp hΦext_meas)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hS_meas] with x hxS
  have hxB : x ∈ Metric.ball (0 : Rn d) Z.r := hS_sub hxS
  simp only [Pi.mul_apply, Function.comp_apply, Φext, Set.indicator_of_mem hxB, g]
  ring

/-- Transfer an a.e. property from `volume.restrict S` to `(μHE[d]).restrict (chartGraph '' S)`. -/
lemma ae_chartGraph_of_ae_volume {d : ℕ} (Z : CoordCylinder d) {L : ℝ≥0}
    {φ : Rn d → ℝ} (hφ : LipschitzOnWith L φ (Metric.ball 0 Z.r))
    {S : Set (Rn d)} (hS_sub : S ⊆ Metric.ball 0 Z.r) (hS_meas : MeasurableSet S)
    {P : Rn (d + 1) → Prop}
    (hP : ∀ᵐ x ∂(volume.restrict S), P (Z.A.symm (mkPoint d x (φ x)))) :
    ∀ᵐ Q ∂((μHE[d]).restrict ((fun x => Z.A.symm (mkPoint d x (φ x))) '' S)), P Q := by
  have hnull : volume { x ∈ S | ¬ P (Z.A.symm (mkPoint d x (φ x))) } = 0 := by
    have h1 := (ae_restrict_iff' hS_meas).mp hP
    rw [ae_iff] at h1
    refine measure_mono_null (fun x hx => ?_) h1
    simp only [Set.mem_setOf_eq, Classical.not_imp]
    exact hx
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hnull
  set A : Set (Rn d) := S ∩ N
  have hA_sub : A ⊆ Metric.ball 0 Z.r := Set.inter_subset_left.trans hS_sub
  have hA_meas : MeasurableSet A := hS_meas.inter hN_meas
  have hA_vol : volume A = 0 := measure_mono_null Set.inter_subset_right hN_vol
  have hH_A : μHE[d] ((fun x => Z.A.symm (mkPoint d x (φ x))) '' A) = 0 := by
    rw [show (fun x => Z.A.symm (mkPoint d x (φ x))) '' A =
        Z.A.symm '' ((fun x => mkPoint d x (φ x)) '' A) by rw [Set.image_image],
      Z.A.symm.isometry.euclideanHausdorffMeasure_image,
      hausdorffMeasure_graph_eq_lintegral Z.hr hφ hA_sub hA_meas,
      Measure.restrict_eq_zero.mpr hA_vol, lintegral_zero_measure]
  have himg_meas : MeasurableSet ((fun x => Z.A.symm (mkPoint d x (φ x))) '' S) := by
    have heq : (fun x => Z.A.symm (mkPoint d x (φ x))) '' S =
        Z.A ⁻¹' ((fun x => mkPoint d x (φ x)) '' S) := by
      ext Q
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp⟩
      · rintro ⟨x, hx, hQ⟩
        exact ⟨x, hx, by rw [hQ, AffineIsometryEquiv.symm_apply_apply]⟩
    rw [heq]
    exact (measurableSet_graph_image hφ.continuousOn hS_sub hS_meas).preimage Z.A.continuous.measurable
  rw [ae_iff, Measure.restrict_apply' himg_meas]
  refine measure_mono_null ?_ hH_A
  rintro Q ⟨hnotP, x, hxS, rfl⟩
  exact ⟨x, ⟨hxS, hN_sub ⟨hxS, hnotP⟩⟩, rfl⟩

/-- `chartGraph` is `C.L`-Lipschitz on `Metric.ball 0 (C.Zstar k).r`. -/
lemma lipschitzOnWith_chartGraph {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεm : ε < C.epsMax hN) :
    LipschitzOnWith C.L (chartGraph hD C hN k hε hεm) (Metric.ball 0 (C.Zstar k).r) := by
  have hcd := (contDiffOn_and_fderiv_chartGraph hD C hN k hε hεm).1
  refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun x hx => ?_) (fun x hx => ?_)
    (convex_ball 0 (C.Zstar k).r)
  · exact (hcd x hx).differentiableWithinAt (by simp) |>.differentiableAt
      (Metric.isOpen_ball.mem_nhds hx)
  · have h1 := norm_fderiv_chartGraph_le hD C hN k hε hεm hx
    have h2 : eLpNorm (fun y => fderiv ℝ (C.φ k) y) ⊤ (volume.restrict (Metric.ball 0 (C.Z k).r)) ≤
        ENNReal.ofReal (C.L : ℝ) := by
      refine eLpNormEssSup_le_of_ae_bound (C := (C.L : ℝ)) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      exact norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (C.hLip k) hy
    have h3 : ENNReal.ofReal ‖fderiv ℝ (chartGraph hD C hN k hε hεm) x‖ ≤ ENNReal.ofReal (C.L : ℝ) :=
      le_trans h1 h2
    have h4 : ‖fderiv ℝ (chartGraph hD C hN k hε hεm) x‖ ≤ (C.L : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff C.L.2).mp h3
    exact_mod_cast h4

/-- Boundary graph parametrization `x ↦ A_k⁻¹(x, φ_k(x))` in chart `k`. -/
noncomputable def chartGraphPt {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (k : Fin C.N) (x : Rn d) : Rn (d + 1) :=
  (C.Z k).A.symm (mkPoint d x (C.φ k x))

/-- Open horizontal domain `U_k = { x ∈ B(0, r_k^*) | 0 < ψ_k(Φ_k(x)) }`. -/
def chartOpen {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N) : Set (Rn d) :=
  { x ∈ Metric.ball 0 (C.Zstar k).r | 0 < C.ψ k (chartGraphPt C k x) }

lemma chartGraphPt_lipschitzOnWith {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N) :
    LipschitzOnWith (1 + C.L) (chartGraphPt C k) (Metric.ball 0 (C.Z k).r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  simp only [chartGraphPt, (C.Z k).A.symm.dist_map, dist_eq_norm, ← mkPoint_sub, norm_mkPoint]
  have h1 : |C.φ k x - C.φ k y| ≤ (C.L : ℝ) * ‖x - y‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using (C.hLip k).dist_le_mul x hx y hy
  have h2 : ‖x - y‖ ^ 2 + (C.φ k x - C.φ k y) ^ 2 ≤ ((1 + (C.L : ℝ)) * ‖x - y‖) ^ 2 := by
    have hsq : (C.φ k x - C.φ k y) ^ 2 ≤ ((C.L : ℝ) * ‖x - y‖) ^ 2 := by
      rw [← sq_abs (C.φ k x - C.φ k y)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [norm_nonneg (x - y), C.L.2]
  calc Real.sqrt (‖x - y‖ ^ 2 + (C.φ k x - C.φ k y) ^ 2)
      ≤ Real.sqrt (((1 + (C.L : ℝ)) * ‖x - y‖) ^ 2) := Real.sqrt_le_sqrt h2
    _ = (1 + (C.L : ℝ)) * ‖x - y‖ := Real.sqrt_sq (by positivity)
    _ = ((1 + C.L : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring

lemma isOpen_chartOpen {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N) :
    IsOpen (chartOpen C k) := by
  have hsub : Metric.ball (0 : Rn d) (C.Zstar k).r ⊆ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr])
  have hcont : ContinuousOn (fun x => C.ψ k (chartGraphPt C k x)) (Metric.ball 0 (C.Zstar k).r) :=
    (C.hψ_smooth k).continuous.continuousOn.comp
      ((chartGraphPt_lipschitzOnWith C k).continuousOn.mono hsub) (fun _ _ => Set.mem_univ _)
  exact hcont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi

lemma chartGraphPt_mem_Zstar {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N)
    {x : Rn d} (hx : x ∈ Metric.ball 0 (C.Zstar k).r) :
    chartGraphPt C k x ∈ (C.Zstar k).set := by
  have hsub : Metric.ball (0 : Rn d) (C.Zstar k).r ⊆ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr])
  rw [mem_coordCylinder_iff, C.hA k, chartGraphPt, AffineIsometryEquiv.apply_symm_apply,
    projBase_mkPoint, projLast_mkPoint]
  exact ⟨hx, lt_trans (C.hφbound k x (hsub hx)) (by rw [C.hh k]; linarith [(C.Z k).hh])⟩

lemma chartGraphPt_mem_frontier {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (k : Fin C.N) {x : Rn d} (hx : x ∈ Metric.ball 0 (C.Z k).r) :
    chartGraphPt C k x ∈ frontier D := by
  have hZ : chartGraphPt C k x ∈ (C.Z k).set := by
    rw [mem_coordCylinder_iff, chartGraphPt, AffineIsometryEquiv.apply_symm_apply,
      projBase_mkPoint, projLast_mkPoint]
    exact ⟨hx, lt_trans (C.hφbound k x hx) (by linarith [(C.Z k).hh])⟩
  rw [chart_mem_frontier_iff hD (C.hchart k) hZ]
  simp [chartGraphPt]

/-- Transverse vector field `h` expressed in chart `k` coordinates along `∂D`. -/
noncomputable def localVec {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (k : Fin C.N) (x : Rn d) : Rn (d + 1) :=
  (C.Z k).A.linearIsometryEquiv (C.hvec (chartGraphPt C k x))

noncomputable def localVecBase {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (k : Fin C.N) (x : Rn d) : Rn d :=
  projBase d (localVec C k x)

noncomputable def localVecLast {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (k : Fin C.N) (x : Rn d) : ℝ :=
  projLast d (localVec C k x)

lemma localVec_lipschitzOnWith {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N) :
    LipschitzOnWith (C.M_h * (1 + C.L)) (localVec C k) (Metric.ball 0 (C.Z k).r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  change dist ((C.Z k).A.linearIsometryEquiv (C.hvec (chartGraphPt C k x)))
      ((C.Z k).A.linearIsometryEquiv (C.hvec (chartGraphPt C k y))) ≤ _
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm, dist_eq_norm]
  have h1 := C.hvec_dist_le (chartGraphPt C k x) (chartGraphPt C k y)
  have h2 := (chartGraphPt_lipschitzOnWith C k).dist_le_mul x hx y hy
  rw [dist_eq_norm, dist_eq_norm] at h2
  calc ‖C.hvec (chartGraphPt C k x) - C.hvec (chartGraphPt C k y)‖
      ≤ (C.M_h : ℝ) * ‖chartGraphPt C k x - chartGraphPt C k y‖ := h1
    _ ≤ (C.M_h : ℝ) * (((1 + C.L : ℝ≥0) : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left h2 C.M_h.2
    _ = ((C.M_h * (1 + C.L) : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring

lemma localVecBase_lipschitzOnWith {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N) :
    LipschitzOnWith (C.M_h * (1 + C.L)) (localVecBase C k) (Metric.ball 0 (C.Z k).r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have h1 := (localVec_lipschitzOnWith C k).dist_le_mul x hx y hy
  rw [dist_eq_norm, dist_eq_norm] at h1 ⊢
  calc ‖localVecBase C k x - localVecBase C k y‖
      = ‖projBase d (localVec C k x - localVec C k y)‖ := by
        rw [show localVecBase C k x - localVecBase C k y =
          projBaseCLM d (localVec C k x) - projBaseCLM d (localVec C k y) from rfl, ← map_sub]; rfl
    _ ≤ ‖localVec C k x - localVec C k y‖ := norm_projBase_le d _
    _ ≤ _ := h1

lemma localVecLast_lipschitzOnWith {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N) :
    LipschitzOnWith (C.M_h * (1 + C.L)) (localVecLast C k) (Metric.ball 0 (C.Z k).r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have h1 := (localVec_lipschitzOnWith C k).dist_le_mul x hx y hy
  rw [dist_eq_norm] at h1
  rw [Real.dist_eq, dist_eq_norm]
  calc |localVecLast C k x - localVecLast C k y|
      = |projLast d (localVec C k x - localVec C k y)| := by
        rw [show localVecLast C k x - localVecLast C k y =
          projLastCLM d (localVec C k x) - projLastCLM d (localVec C k y) from rfl, ← map_sub]; rfl
    _ ≤ ‖localVec C k x - localVec C k y‖ := abs_projLast_le d _
    _ ≤ _ := h1

lemma norm_localVec_le_one {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (k : Fin C.N) {x : Rn d} (hx : x ∈ Metric.ball 0 (C.Z k).r) :
    ‖localVec C k x‖ ≤ 1 := by
  rw [localVec, LinearIsometryEquiv.norm_map]
  exact C.norm_hvec_le_one ⟨chartGraphPt C k x, chartGraphPt_mem_frontier hD C k hx, by simp [C.hδ₀]⟩

/-- Uniform transversality of `localVec C k x` against `fderiv ℝ (C.φ k) z` for all `z` near `x`. -/
lemma localVec_transverse_phi {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (k : Fin C.N) {x z : Rn d} (hx : x ∈ chartOpen C k)
    (hz : z ∈ Metric.ball 0 (C.Z k).r) (hxz : ‖z - x‖ < C.δ₀ / (1 + (C.L : ℝ)))
    (hdiff : DifferentiableAt ℝ (C.φ k) z) :
    C.cCone ≤ localVecLast C k x - fderiv ℝ (C.φ k) z (localVecBase C k x) := by
  have hxZ : x ∈ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1
  set Qx := chartGraphPt C k x
  set Qz := chartGraphPt C k z
  have hQx_fr : Qx ∈ frontier D := chartGraphPt_mem_frontier hD C k hxZ
  have hQz_fr : Qz ∈ frontier D := chartGraphPt_mem_frontier hD C k hz
  have hdist_Q : dist Qz Qx < C.δ₀ := by
    have h1 := (chartGraphPt_lipschitzOnWith C k).dist_le_mul z hz x hxZ
    rw [dist_eq_norm] at h1
    have hpos : (0 : ℝ) < 1 + (C.L : ℝ) := by positivity
    have h2 : (1 + (C.L : ℝ)) * ‖z - x‖ < C.δ₀ := by
      rwa [lt_div_iff₀' hpos] at hxz
    have h1' : dist Qz Qx ≤ (1 + (C.L : ℝ)) * ‖z - x‖ := by
      change dist (chartGraphPt C k z) (chartGraphPt C k x) ≤ _
      exact le_trans h1 (by push_cast; rfl)
    exact lt_of_le_of_lt h1' h2
  have hQx_near : ∃ Q' ∈ frontier D, dist Qx Q' < C.δ₀ := ⟨Qx, hQx_fr, by simp [C.hδ₀]⟩
  -- For small `s > 0`, `Qz + s • h(Qx) - t • A_k⁻¹(eLast) ∈ D` for all `0 < t < cCone * s`
  have hQzZ : Qz ∈ (C.Z k).set := by
    dsimp only [Qz, chartGraphPt]
    rw [mem_coordCylinder_iff, AffineIsometryEquiv.apply_symm_apply,
      projBase_mkPoint, projLast_mkPoint]
    exact ⟨hz, lt_trans (C.hφbound k z hz) (by linarith [(C.Z k).hh])⟩
  have hball_Qz : ∀ j : Fin C.N, 0 < C.ψ j Qx → Metric.ball Qz (2 * C.δ₀) ⊆ (C.Z j).set := by
    intro j hj y hy
    have hdist_yQx : dist y Qx < 4 * C.δ₀ := by
      calc dist y Qx ≤ dist y Qz + dist Qz Qx := dist_triangle y Qz Qx
        _ < 2 * C.δ₀ + C.δ₀ := add_lt_add (Metric.mem_ball.mp hy) hdist_Q
        _ < 4 * C.δ₀ := by linarith [C.hδ₀]
    have hyZstar : y ∈ (C.Zstar j).set := C.hψ_supp j Qx hj (Metric.mem_ball.mpr hdist_yQx)
    exact C.hball_Zstar j y hyZstar (Metric.mem_ball_self (by linarith [C.hδ₀]))
  have hslope_le : ∀ᶠ s : ℝ in 𝓝[>] 0,
      s⁻¹ * (C.φ k (z + s • localVecBase C k x) - C.φ k z) ≤ localVecLast C k x - C.cCone := by
    have hopenZ : IsOpen (C.Z k).set := isOpen_coordCylinder_set (C.Z k)
    obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.isOpen_iff.mp hopenZ Qz hQzZ
    have hδ_pos : 0 < min C.δ₀ (ρ / 3) := lt_min C.hδ₀ (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
    have hs_pos : 0 < s := hs.1
    have hs_lt_δ : s < C.δ₀ := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hs_lt_ρ : s < ρ / 3 := lt_of_lt_of_le hs.2 (min_le_right _ _)
    -- Show `φ k (z + s • vBase) ≤ φ k z + s * (vLast - cCone)` by testing all `t < cCone * s`
    have hstep : C.φ k (z + s • localVecBase C k x) ≤ C.φ k z + s * (localVecLast C k x - C.cCone) := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      set t := max 0 (C.cCone * s - η)
      have ht_lt : t < C.cCone * s := max_lt (mul_pos C.cCone_pos hs_pos) (by linarith)
      set w := (C.Z k).A.linearIsometryEquiv.symm (mkPoint d 0 (-t))
      have hw_norm : ‖w‖ = t := by
        dsimp only [w]
        rw [LinearIsometryEquiv.norm_map, norm_mkPoint]
        have ht_nn : 0 ≤ t := le_max_left _ _
        simp [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nn]
      have hw_lt : ‖w‖ < s / Real.sqrt (1 + (C.L : ℝ) ^ 2) := by
        rw [hw_norm]
        have h1 : C.cCone * s = s / Real.sqrt (1 + (C.L : ℝ) ^ 2) := by
          rw [CoverData.cCone, one_div, inv_mul_eq_div]
        rwa [← h1]
      have hmemD : Qz + s • C.hvec Qx + w ∈ D :=
        convex_cone_in (δ := C.δ₀) hD C.hchart C.hLip hs_pos hs_lt_δ hQz_fr.1
          (fun j => C.hψ_nn j Qx) (C.hψ_sum Qx hQx_near) hball_Qz hw_lt
      have hmemZ : Qz + s • C.hvec Qx + w ∈ (C.Z k).set := by
        refine hball_ρ ?_
        rw [Metric.mem_ball, dist_eq_norm, show (Qz + s • C.hvec Qx + w) - Qz = s • C.hvec Qx + w by abel]
        have hnorm_h : ‖C.hvec Qx‖ ≤ 1 := C.norm_hvec_le_one hQx_near
        have h1 : ‖s • C.hvec Qx‖ ≤ s := by
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le]; nlinarith
        have h2 : ‖w‖ < s := by
          rw [hw_norm]; exact lt_of_lt_of_le ht_lt (by nlinarith [C.cCone_le_one])
        exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
      have hchart_lt := ((C.hchart k).2.2 _ hmemZ).mp hmemD
      have hA_pt : (C.Z k).A (Qz + s • C.hvec Qx + w) =
          mkPoint d (z + s • localVecBase C k x) (C.φ k z + s * localVecLast C k x - t) := by
        have h1 : (C.Z k).A (Qz + s • C.hvec Qx + w) =
            (C.Z k).A Qz + s • (C.Z k).A.linearIsometryEquiv (C.hvec Qx) +
            (C.Z k).A.linearIsometryEquiv w := by
          rw [show Qz + s • C.hvec Qx + w = (s • C.hvec Qx + w) +ᵥ Qz by rw [vadd_eq_add]; abel,
            AffineIsometryEquiv.map_vadd, map_add, map_smul, vadd_eq_add]
          abel
        rw [h1]
        have hAQz : (C.Z k).A Qz = mkPoint d z (C.φ k z) := by
          simp [Qz, chartGraphPt]
        have hAw : (C.Z k).A.linearIsometryEquiv w = mkPoint d 0 (-t) := by
          simp [w]
        have hAh : (C.Z k).A.linearIsometryEquiv (C.hvec Qx) =
            mkPoint d (localVecBase C k x) (localVecLast C k x) :=
          (mkPoint_projBase_projLast d (localVec C k x)).symm
        rw [hAQz, hAw, hAh, ← mkPoint_smul, ← mkPoint_add, ← mkPoint_add, add_zero, sub_eq_add_neg]
      rw [hA_pt, projBase_mkPoint, projLast_mkPoint] at hchart_lt
      have ht_ge : C.cCone * s - η ≤ t := le_max_right _ _
      linarith
    have hmul : s⁻¹ * (C.φ k (z + s • localVecBase C k x) - C.φ k z) ≤
        s⁻¹ * (s * (localVecLast C k x - C.cCone)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hs_pos.le)
    have hsimp : s⁻¹ * (s * (localVecLast C k x - C.cCone)) = localVecLast C k x - C.cCone := by
      field_simp [hs_pos.ne']
    linarith
  have hderiv : HasDerivAt (fun s : ℝ => C.φ k (z + s • localVecBase C k x))
      (fderiv ℝ (C.φ k) z (localVecBase C k x)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => z + s • localVecBase C k x) (localVecBase C k x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (localVecBase C k x) |>.const_add z
    have h0 : z + (0 : ℝ) • localVecBase C k x = z := by simp
    have h2 : HasFDerivAt (C.φ k) (fderiv ℝ (C.φ k) z) (z + (0 : ℝ) • localVecBase C k x) := by
      rw [h0]; exact hdiff.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have htend : Tendsto (fun s : ℝ => s⁻¹ * (C.φ k (z + s • localVecBase C k x) - C.φ k z))
      (𝓝[>] 0) (𝓝 (fderiv ℝ (C.φ k) z (localVecBase C k x))) := by
    refine hderiv.tendsto_slope_zero_right.congr' (Filter.Eventually.of_forall fun s => ?_)
    simp [slope_def_field, div_eq_inv_mul]
  have hle := le_of_tendsto htend hslope_le
  linarith

/-- Uniform transversality of `localVec C k x` against `fderiv ℝ (chartGraph ...) y` for `y` near `x`! -/
lemma localVec_transverse_chartGraph {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεm : ε < C.epsMax hN) (hε_tr : ε < C.δ₀ / (2 * (1 + (C.L : ℝ))))
    {x y : Rn d} (hx : x ∈ chartOpen C k) (hy : y ∈ Metric.ball 0 (C.Zstar k).r)
    (hxy : ‖y - x‖ < C.δ₀ / (2 * (1 + (C.L : ℝ)))) :
    C.cCone ≤ localVecLast C k x -
      fderiv ℝ (chartGraph hD C hN k hε hεm) y (localVecBase C k x) := by
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  obtain ⟨_, hfd_all⟩ := contDiffOn_and_fderiv_chartGraph hD C hN k hε hεm
  obtain ⟨hdenom_pos, hfd_eq⟩ := hfd_all y hy
  set s := chartGraph hD C hN k hε hεm y
  obtain ⟨hs_abs, _⟩ := chartGraph_spec hD C hN k hε hεm hy
  set denom := ∫ w' : Rn d, moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε))
  have hmaps : ∀ w' ∈ Metric.ball (0 : Rn d) 1, y - ε • w' ∈ Metric.ball 0 (C.Z k).r := by
    intro w' hw'
    have hyZstar : (C.Z k).A.symm (mkPoint d y s) ∈ (C.Zstar k).set := by
      rw [mem_coordCylinder_iff, C.hA k, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint,
        projLast_mkPoint]
      exact ⟨hy, hs_abs⟩
    have hballZ : Metric.ball ((C.Z k).A.symm (mkPoint d y s)) ε ⊆ (C.Z k).set :=
      (Metric.ball_subset_ball (by linarith [C.hδ₀])).trans (C.hball_Zstar k _ hyZstar)
    have hwB : (C.Z k).A.symm (mkPoint d (y - ε • w') s) ∈ Metric.ball ((C.Z k).A.symm (mkPoint d y s)) ε := by
      rw [Metric.mem_ball, (C.Z k).A.symm.dist_map, dist_eq_norm, ← mkPoint_sub, sub_self,
        sub_sub_cancel_left, norm_mkPoint]
      simp only [norm_neg, norm_smul, Real.norm_of_nonneg hε.le, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (mul_nonneg hε.le (norm_nonneg w'))]
      have : ‖w'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw'
      have hmul := mul_lt_mul_of_pos_left this hε
      linarith
    exact (mem_coordCylinder_mkPoint (C.Z k) _ _).mp (hballZ hwB) |>.1
  set v' := localVecBase C k x
  set vLast := localVecLast C k x
  have hint_denom : Integrable (fun w' : Rn d =>
      moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε))) volume := by
    have heq : (fun w' : Rn d => moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε))) =
        Set.indicator (Metric.ball (0 : Rn d) 1)
          (fun w' => moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε))) := by
      ext w'
      by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
      · rw [Set.indicator_of_mem hw']
      · rw [Set.indicator_of_notMem hw']
        have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
        exact moll_mkPoint_zero_of_one_le_norm d (Or.inl hge)
    have hcont : ContinuousOn (fun w' : Rn d => moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)))
        (Metric.ball 0 1) :=
      (contDiff_moll d).continuous.continuousOn.comp
        ((continuous_mkPoint d).continuousOn.comp
          (continuousOn_id.prodMk ((continuousOn_const.sub ((C.hLip k).continuousOn.comp
            (continuous_const.sub (continuous_const_smul ε)).continuousOn hmaps)).div_const ε))
          (fun _ _ => Set.mem_univ _))
        (fun _ _ => Set.mem_univ _)
    have hmeas_d : AEStronglyMeasurable (fun w' : Rn d =>
        moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε))) volume := by
      rw [heq]
      exact (measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball hcont).aestronglyMeasurable
    refine Integrable.mono'
      ((integrableOn_const (μ := (volume : Measure (Rn d))) (s := Metric.ball (0 : Rn d) 1)
        (C := mollMax d) (hs := measure_ball_lt_top.ne)).integrable_indicator Metric.isOpen_ball.measurableSet)
      hmeas_d (Filter.Eventually.of_forall fun w' => ?_)
    rw [Real.norm_of_nonneg (moll_nonneg d _)]
    by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
    · rw [Set.indicator_of_mem hw']; exact moll_le_mollMax d _
    · rw [Set.indicator_of_notMem hw']
      have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
      rw [moll_mkPoint_zero_of_one_le_norm d (Or.inl hge)]
  have hint_num : Integrable (fun w' : Rn d =>
      moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) • fderiv ℝ (C.φ k) (y - ε • w')) volume := by
    have hmeas_fd : Measurable (fun w' : Rn d => fderiv ℝ (C.φ k) (y - ε • w')) :=
      (measurable_fderiv ℝ (C.φ k)).comp (continuous_const.sub (continuous_const_smul ε)).measurable
    refine Integrable.mono' (hint_denom.const_mul (C.L : ℝ))
      (hint_denom.aestronglyMeasurable.smul hmeas_fd.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w' => ?_)
    rw [norm_smul, Real.norm_of_nonneg (moll_nonneg d _)]
    by_cases hw' : w' ∈ Metric.ball (0 : Rn d) 1
    · have hfd := norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (C.hLip k) (hmaps w' hw')
      calc moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) * ‖fderiv ℝ (C.φ k) (y - ε • w')‖
          ≤ moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) * (C.L : ℝ) :=
            mul_le_mul_of_nonneg_left hfd (moll_nonneg d _)
        _ = (C.L : ℝ) * moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) := mul_comm _ _
    · have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
      rw [moll_mkPoint_zero_of_one_le_norm d (Or.inl hge), zero_mul, mul_zero]
  -- Evaluate `fderiv ℝ (chartGraph ...) y v'` by commuting `eval v'` with the Bochner integral
  set eval_v : (Rn d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v'
  have heval : fderiv ℝ (chartGraph hD C hN k hε hεm) y v' =
      denom⁻¹ * ∫ w' : Rn d,
        moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) * fderiv ℝ (C.φ k) (y - ε • w') v' := by
    rw [hfd_eq]
    change denom⁻¹ * eval_v (∫ w' : Rn d,
      moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) • fderiv ℝ (C.φ k) (y - ε • w')) = _
    rw [← eval_v.integral_comp_comm hint_num]
    rfl
  -- A.e. `w'`, `moll(...) * fderiv φ (y - ε•w') v' ≤ moll(...) * (vLast - cCone)`!
  have hmp_aff : Measure.QuasiMeasurePreserving (fun w' : Rn d => y - ε • w') volume volume := by
    have h1 := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure (Rn d))) (neg_ne_zero.mpr hε.ne')
    have h2 := (MeasureTheory.measurePreserving_add_left (volume : Measure (Rn d)) y).quasiMeasurePreserving
    have heq : (fun w' : Rn d => y - ε • w') = (fun z => y + z) ∘ (fun w' => (-ε) • w') := by
      ext w'; simp [sub_eq_add_neg]
    rw [heq]; exact h2.comp h1
  have hae_diff_w : ∀ᵐ w' ∂volume, y - ε • w' ∈ Metric.ball 0 (C.Z k).r →
      DifferentiableAt ℝ (C.φ k) (y - ε • w') := by
    have h1 := (C.hLip k).ae_differentiableWithinAt_of_mem (μ := volume)
    have h2 : ∀ᵐ z ∂volume, z ∈ Metric.ball 0 (C.Z k).r → DifferentiableAt ℝ (C.φ k) z := by
      filter_upwards [h1] with z hz hzm
      exact (hz hzm).differentiableAt (Metric.isOpen_ball.mem_nhds hzm)
    exact hmp_aff.ae h2
  have hae_le : ∀ᵐ w' ∂volume,
      moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) * fderiv ℝ (C.φ k) (y - ε • w') v' ≤
      moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) * (vLast - C.cCone) := by
    filter_upwards [hae_diff_w] with w' hwdiff
    by_cases hw1 : w' ∈ Metric.ball (0 : Rn d) 1
    · have hzB : y - ε • w' ∈ Metric.ball 0 (C.Z k).r := hmaps w' hw1
      have hdist_zx : ‖(y - ε • w') - x‖ < C.δ₀ / (1 + (C.L : ℝ)) := by
        have htri : ‖(y - ε • w') - x‖ ≤ ‖y - x‖ + ‖ε • w'‖ := by
          have : (y - ε • w') - x = (y - x) - ε • w' := by abel
          rw [this]; exact norm_sub_le _ _
        rw [norm_smul, Real.norm_of_nonneg hε.le] at htri
        have hw1' : ‖w'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw1
        have hmul : ε * ‖w'‖ < ε := by nlinarith
        have hsum : C.δ₀ / (2 * (1 + (C.L : ℝ))) + C.δ₀ / (2 * (1 + (C.L : ℝ))) =
            C.δ₀ / (1 + (C.L : ℝ)) := by field_simp; ring
        linarith
      have htr := localVec_transverse_phi hD C k hx hzB hdist_zx (hwdiff hzB)
      exact mul_le_mul_of_nonneg_left (by linarith) (moll_nonneg d _)
    · have hge : 1 ≤ ‖w'‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw1
      rw [moll_mkPoint_zero_of_one_le_norm d (Or.inl hge), zero_mul, zero_mul]
  have hint_lhs : Integrable (fun w' : Rn d =>
      moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) * fderiv ℝ (C.φ k) (y - ε • w') v') volume :=
    eval_v.integrable_comp hint_num
  have hint_rhs : Integrable (fun w' : Rn d =>
      moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) * (vLast - C.cCone)) volume :=
    hint_denom.mul_const _
  have hint_le := integral_mono_ae hint_lhs hint_rhs hae_le
  rw [integral_mul_const] at hint_le
  rw [heval]
  have h1 : denom⁻¹ * ∫ w' : Rn d,
        moll d (mkPoint d w' ((s - C.φ k (y - ε • w')) / ε)) * fderiv ℝ (C.φ k) (y - ε • w') v' ≤
      denom⁻¹ * (denom * (vLast - C.cCone)) :=
    mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hdenom_pos.le)
  have h2 : denom⁻¹ * (denom * (vLast - C.cCone)) = vLast - C.cCone := by
    field_simp [hdenom_pos.ne']
  linarith

/-! #### Section 5.3b: Local Ray Projection, Rank-1 Determinant Bounds, and Global Weights `ω_j` -/

noncomputable def CoverData.M_v {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : ℝ :=
  (C.M_h : ℝ) * (1 + (C.L : ℝ))

lemma CoverData.M_v_nonneg {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : 0 ≤ C.M_v :=
  mul_nonneg C.M_h.2 (by positivity)

noncomputable def CoverData.r0 {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : ℝ :=
  C.δ₀ / (8 * (1 + (C.L : ℝ)))

lemma CoverData.r0_pos {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : 0 < C.r0 :=
  div_pos C.hδ₀ (by positivity)

noncomputable def CoverData.K_tau {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : ℝ :=
  max 1 ((3 * (C.L : ℝ) + 1) / C.cCone)

lemma CoverData.one_le_K_tau {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : 1 ≤ C.K_tau :=
  le_max_left _ _

noncomputable def CoverData.R_mat {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : ℝ :=
  C.K_tau + 2

noncomputable def CoverData.c_rank1 {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : ℝ :=
  C.cCone / (2 * (1 + (C.L : ℝ)))

lemma CoverData.c_rank1_pos {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : 0 < C.c_rank1 :=
  div_pos C.cCone_pos (by positivity)

lemma exists_det_unif_on_ball (d : ℕ) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ A B : Rn d →L[ℝ] Rn d,
      ‖A‖ ≤ R → ‖B‖ ≤ R → ‖A - B‖ < δ → |A.det - B.det| < η := by
  have hcomp : IsCompact (Metric.closedBall (0 : Rn d →L[ℝ] Rn d) R) := isCompact_closedBall 0 R
  have hunif : UniformContinuousOn (fun A : Rn d →L[ℝ] Rn d => A.det)
      (Metric.closedBall (0 : Rn d →L[ℝ] Rn d) R) :=
    hcomp.uniformContinuousOn_of_continuous ContinuousLinearMap.continuous_det.continuousOn
  obtain ⟨δ, hδ, hbound⟩ := Metric.uniformContinuousOn_iff.mp hunif η hη
  refine ⟨δ, hδ, fun A B hA hB hAB => ?_⟩
  have hA' : A ∈ Metric.closedBall (0 : Rn d →L[ℝ] Rn d) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hA
  have hB' : B ∈ Metric.closedBall (0 : Rn d →L[ℝ] Rn d) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hB
  simpa [Real.dist_eq, dist_eq_norm] using hbound A hA' B hB' (by simpa [dist_eq_norm] using hAB)

lemma exists_det_bound_on_ball (d : ℕ) (R : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ A : Rn d →L[ℝ] Rn d, ‖A‖ ≤ R → |A.det| ≤ M := by
  have hcomp : IsCompact (Metric.closedBall (0 : Rn d →L[ℝ] Rn d) R) := isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (f := fun A : Rn d →L[ℝ] Rn d => A.det) ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨max 1 M, le_max_left _ _, fun A hA => ?_⟩
  have hA' : A ∈ Metric.closedBall (0 : Rn d →L[ℝ] Rn d) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hA
  have h1 : |A.det| ≤ M := by simpa [Real.norm_eq_abs] using hM A hA'
  exact le_trans h1 (le_max_right _ _)

noncomputable def CoverData.etaDet {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : ℝ :=
  (exists_det_unif_on_ball d C.R_mat (half_pos C.c_rank1_pos)).choose

lemma CoverData.etaDet_pos {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : 0 < C.etaDet :=
  (exists_det_unif_on_ball d C.R_mat (half_pos C.c_rank1_pos)).choose_spec.1

lemma CoverData.etaDet_spec {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    {A B : Rn d →L[ℝ] Rn d} (hA : ‖A‖ ≤ C.R_mat) (hB : ‖B‖ ≤ C.R_mat) (hAB : ‖A - B‖ < C.etaDet) :
    |A.det - B.det| < C.c_rank1 / 2 :=
  (exists_det_unif_on_ball d C.R_mat (half_pos C.c_rank1_pos)).choose_spec.2 A B hA hB hAB

noncomputable def CoverData.M_det {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : ℝ :=
  (exists_det_bound_on_ball d C.R_mat).choose

lemma CoverData.one_le_M_det {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : 1 ≤ C.M_det :=
  (exists_det_bound_on_ball d C.R_mat).choose_spec.1

lemma CoverData.M_det_spec {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    {A : Rn d →L[ℝ] Rn d} (hA : ‖A‖ ≤ C.R_mat) : |A.det| ≤ C.M_det :=
  (exists_det_bound_on_ball d C.R_mat).choose_spec.2 A hA

/-- Unified smallness threshold `epsJac` ensuring smooth graphs, boundary homeomorphisms,
uniform Lipschitzness of `τ_{k,ε}`, and uniform positive bounds on `|det DΨ_{k,ε}|`. -/
noncomputable def CoverData.epsJac {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (hN : 0 < C.N) : ℝ :=
  min (C.epsHomeo hN)
    (min (C.cCone * C.r0 / 2)
      (min (C.cCone / (2 * (C.M_v + 1)))
        (min (C.cCone ^ 2 / (4 * ((C.L : ℝ) + 1) * (C.M_v + 1)))
          (C.cCone * C.etaDet / (2 * (C.M_v + 1))))))

lemma CoverData.epsJac_pos {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (hN : 0 < C.N) :
    0 < C.epsJac hN := by
  have hc := C.cCone_pos
  have hr := C.r0_pos
  have hMv := C.M_v_nonneg
  have heta := C.etaDet_pos
  exact lt_min (C.epsHomeo_pos hN)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))

lemma CoverData.epsJac_le_epsHomeo {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (hN : 0 < C.N) : C.epsJac hN ≤ C.epsHomeo hN := min_le_left _ _

lemma CoverData.T_lt_r0 {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (hN : 0 < C.N)
    {ε : ℝ} (hεj : ε < C.epsJac hN) : 2 * ε / C.cCone < C.r0 := by
  have h1 : ε < C.cCone * C.r0 / 2 :=
    lt_of_lt_of_le hεj (le_trans (min_le_right _ _) (min_le_left _ _))
  rw [div_lt_iff₀ C.cCone_pos]
  linarith

lemma CoverData.T_mul_Mv_lt_one {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (hN : 0 < C.N)
    {ε : ℝ} (hε : 0 < ε) (hεj : ε < C.epsJac hN) : (2 * ε / C.cCone) * C.M_v < 1 := by
  have h1 : ε < C.cCone / (2 * (C.M_v + 1)) :=
    lt_of_lt_of_le hεj (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hMv : 0 < C.M_v + 1 := by linarith [C.M_v_nonneg]
  have h2 : 2 * ε * (C.M_v + 1) < C.cCone := by
    have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 * (C.M_v + 1) by positivity)
    have hcalc : 2 * (C.M_v + 1) * (C.cCone / (2 * (C.M_v + 1))) = C.cCone := by
      field_simp [hMv.ne']
    linarith
  have h3 : (2 * ε / C.cCone) * (C.M_v + 1) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one C.cCone_pos]; linarith
  have hT_pos : 0 < 2 * ε / C.cCone := div_pos (by linarith) C.cCone_pos
  nlinarith

lemma CoverData.T_mul_LMv_lt_half_cCone {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεj : ε < C.epsJac hN) :
    (2 * ε / C.cCone) * (((C.L : ℝ) + 1) * C.M_v) < C.cCone / 2 := by
  have h1 : ε < C.cCone ^ 2 / (4 * ((C.L : ℝ) + 1) * (C.M_v + 1)) :=
    lt_of_lt_of_le hεj (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hden : 0 < 4 * ((C.L : ℝ) + 1) * (C.M_v + 1) := by
    have := C.M_v_nonneg; positivity
  have h2 : 4 * ((C.L : ℝ) + 1) * (C.M_v + 1) * ε < C.cCone ^ 2 := by
    have := mul_lt_mul_of_pos_left h1 hden
    have hcalc : 4 * ((C.L : ℝ) + 1) * (C.M_v + 1) *
        (C.cCone ^ 2 / (4 * ((C.L : ℝ) + 1) * (C.M_v + 1))) = C.cCone ^ 2 :=
      mul_div_cancel₀ _ hden.ne'
    linarith
  have h3 : (2 * ε / C.cCone) * (((C.L : ℝ) + 1) * (C.M_v + 1)) < C.cCone / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ C.cCone_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hT_pos : 0 < 2 * ε / C.cCone := div_pos (by linarith) C.cCone_pos
  have hL_pos : 0 < (C.L : ℝ) + 1 := by positivity
  nlinarith

lemma CoverData.T_mul_Mv_lt_etaDet {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεj : ε < C.epsJac hN) :
    (2 * ε / C.cCone) * C.M_v < C.etaDet := by
  have h1 : ε < C.cCone * C.etaDet / (2 * (C.M_v + 1)) :=
    lt_of_lt_of_le hεj (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hMv : 0 < C.M_v + 1 := by linarith [C.M_v_nonneg]
  have h2 : 2 * (C.M_v + 1) * ε < C.cCone * C.etaDet := by
    have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 * (C.M_v + 1) by positivity)
    have hcalc : 2 * (C.M_v + 1) * (C.cCone * C.etaDet / (2 * (C.M_v + 1))) =
        C.cCone * C.etaDet := by field_simp [hMv.ne']
    linarith
  have h3 : (2 * ε / C.cCone) * (C.M_v + 1) < C.etaDet := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ C.cCone_pos]; linarith
  have hT_pos : 0 < 2 * ε / C.cCone := div_pos (by linarith) C.cCone_pos
  nlinarith

/-- Local ray time `τ_{k, ε}(x)` on `chartOpen C k` (0 outside). -/
noncomputable def localRayTime {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεh : ε < C.epsHomeo hN) (x : Rn d) : ℝ :=
  if hx : x ∈ chartOpen C k then
    rayTime hD C hN hε hεh ⟨chartGraphPt C k x,
      chartGraphPt_mem_frontier hD C k (Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1)⟩
  else 0

/-- Local horizontal ray projection `Ψ_{k, ε}(x) = x + τ_{k, ε}(x) • vBase_k(x)`. -/
noncomputable def localRayProj {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεh : ε < C.epsHomeo hN) (x : Rn d) : Rn d :=
  x + localRayTime hD C hN k hε hεh x • localVecBase C k x

lemma localRayTime_mem_Icc {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεh : ε < C.epsHomeo hN) {x : Rn d} (hx : x ∈ chartOpen C k) :
    localRayTime hD C hN k hε hεh x ∈ Set.Icc 0 (2 * ε / C.cCone) := by
  simp only [localRayTime, dif_pos hx]
  exact (rayTime_spec hD C hN hε hεh _).1

lemma localRayProj_mem_and_chartGraph_eq {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεh : ε < C.epsHomeo hN) {x : Rn d} (hx : x ∈ chartOpen C k) :
    let hεm := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
    localRayProj hD C hN k hε hεh x ∈ Metric.ball 0 (C.Zstar k).r ∧
    chartGraph hD C hN k hε hεm (localRayProj hD C hN k hε hεh x) =
      C.φ k x + localRayTime hD C hN k hε hεh x * localVecLast C k x ∧
    chartGraphPt C k x + localRayTime hD C hN k hε hεh x • C.hvec (chartGraphPt C k x) =
      (C.Z k).A.symm (mkPoint d (localRayProj hD C hN k hε hεh x)
        (chartGraph hD C hN k hε hεm (localRayProj hD C hN k hε hεh x))) := by
  have hεm : ε < C.epsMax hN := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  have hxZ : x ∈ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1
  set Q : Rn (d + 1) := chartGraphPt C k x
  have hQfr : Q ∈ frontier D := chartGraphPt_mem_frontier hD C k hxZ
  set t := localRayTime hD C hN k hε hεh x
  have ht_eq : t = rayTime hD C hN hε hεh ⟨Q, hQfr⟩ := by simp [t, localRayTime, dif_pos hx, Q]
  have ht_Icc : t ∈ Set.Icc 0 (2 * ε / C.cCone) := localRayTime_mem_Icc hD C hN k hε hεh hx
  set P : Rn (d + 1) := Q + t • C.hvec Q
  have hPfr : P ∈ frontier (approxDomain C ε) := by
    rw [show P = (rayMap hD C hN hε hεh ⟨Q, hQfr⟩).1 by simp [P, rayMap, ht_eq]]
    exact (rayMap hD C hN hε hεh ⟨Q, hQfr⟩).2
  -- `dist P Q ≤ 2 * ε / C.cCone < 4 * C.δ₀`, so by `C.hψ_supp`, `P ∈ (C.Zstar k).set`!
  have hP_Zstar : P ∈ (C.Zstar k).set := by
    refine C.hψ_supp k Q hx.2 ?_
    rw [Metric.mem_ball, dist_eq_norm, show P - Q = t • C.hvec Q by simp [P], norm_smul,
      Real.norm_of_nonneg ht_Icc.1]
    have hnormQ : ‖C.hvec Q‖ ≤ 1 := C.norm_hvec_le_one ⟨Q, hQfr, by simp [C.hδ₀]⟩
    have hT_lt : 2 * ε / C.cCone < C.δ₀ / 4 := by
      have h1 : ε < C.cCone * C.δ₀ / 8 :=
        lt_of_lt_of_le hεh (le_trans (min_le_right _ _) (min_le_left _ _))
      rw [div_lt_iff₀ C.cCone_pos]; linarith
    nlinarith [ht_Icc.1, ht_Icc.2, C.hδ₀]
  have hAP : (C.Z k).A P = mkPoint d (localRayProj hD C hN k hε hεh x)
      (C.φ k x + t * localVecLast C k x) := by
    have h1 : (C.Z k).A P = (C.Z k).A Q + t • (C.Z k).A.linearIsometryEquiv (C.hvec Q) := by
      have hv : (C.Z k).A ((t • C.hvec Q) +ᵥ Q) =
          (C.Z k).A.linearIsometryEquiv (t • C.hvec Q) +ᵥ (C.Z k).A Q :=
        AffineIsometryEquiv.map_vadd (C.Z k).A Q (t • C.hvec Q)
      rw [vadd_eq_add, vadd_eq_add, map_smul, add_comm (t • C.hvec Q) Q] at hv
      have : Q + t • C.hvec Q = P := rfl
      rw [this] at hv
      rw [hv]; abel
    rw [h1]
    have hAQ : (C.Z k).A Q = mkPoint d x (C.φ k x) := by simp [Q, chartGraphPt]
    have hAh : (C.Z k).A.linearIsometryEquiv (C.hvec Q) =
        mkPoint d (localVecBase C k x) (localVecLast C k x) :=
      (mkPoint_projBase_projLast d (localVec C k x)).symm
    rw [hAQ, hAh, ← mkPoint_smul, ← mkPoint_add]
    rfl
  have hmem_ball : localRayProj hD C hN k hε hεh x ∈ Metric.ball 0 (C.Zstar k).r := by
    rw [mem_coordCylinder_iff, C.hA k, hAP, projBase_mkPoint] at hP_Zstar
    exact hP_Zstar.1
  have hchart_eq : chartGraph hD C hN k hε hεm (localRayProj hD C hN k hε hεh x) =
      C.φ k x + t * localVecLast C k x := by
    have hch : IsLipschitzChart (approxDomain C ε) (C.Zstar k) (chartGraph hD C hN k hε hεm) :=
      ⟨⟨C.L, lipschitzOnWith_chartGraph hD C hN k hε hεm⟩,
        fun y hy => (chartGraph_spec hD C hN k hε hεm hy).1,
        fun y hy => chartGraph_mem_approxDomain_iff hD C hN k hε hεm hy⟩
    have hfr := (chart_mem_frontier_iff (isOpen_approxDomain hD C hε) hch hP_Zstar).mp hPfr
    rw [C.hA k, hAP, projBase_mkPoint, projLast_mkPoint] at hfr
    exact hfr
  refine ⟨hmem_ball, hchart_eq, ?_⟩
  show P = (C.Z k).A.symm (mkPoint d (localRayProj hD C hN k hε hεh x)
    (chartGraph hD C hN k hε hεm (localRayProj hD C hN k hε hεh x)))
  rw [hchart_eq, ← hAP, AffineIsometryEquiv.symm_apply_apply]

lemma localRayProj_injOn {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεh : ε < C.epsHomeo hN) :
    Set.InjOn (localRayProj hD C hN k hε hεh) (chartOpen C k) := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hx₁Z : x₁ ∈ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx₁.1
  have hx₂Z : x₂ ∈ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx₂.1
  have h1 := (localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh hx₁).2.2
  have h2 := (localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh hx₂).2.2
  have hPeq : chartGraphPt C k x₁ + localRayTime hD C hN k hε hεh x₁ • C.hvec (chartGraphPt C k x₁) =
      chartGraphPt C k x₂ + localRayTime hD C hN k hε hεh x₂ • C.hvec (chartGraphPt C k x₂) := by
    rw [h1, h2, heq]
  have hQeq := (ray_pair_injective hD C hN hε hεh
    (chartGraphPt_mem_frontier hD C k hx₁Z) (chartGraphPt_mem_frontier hD C k hx₂Z)
    (localRayTime_mem_Icc hD C hN k hε hεh hx₁) (localRayTime_mem_Icc hD C hN k hε hεh hx₂) hPeq).1
  have := congrArg (fun y => projBase d ((C.Z k).A y)) hQeq
  simpa [chartGraphPt] using this

/-- Uniform Lipschitz bound `C.K_tau` for `localRayTime` on `chartOpen C k` (independent of `ε`)! -/
lemma localRayTime_lipschitzOnWith {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεj : ε < C.epsJac hN) :
    LipschitzOnWith ⟨C.K_tau, by linarith [C.one_le_K_tau]⟩
      (localRayTime hD C hN k hε (lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN))) (chartOpen C k) := by
  have hεh : ε < C.epsHomeo hN := lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN)
  have hεm : ε < C.epsMax hN := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  have hT_r0 : 2 * ε / C.cCone < C.r0 := C.T_lt_r0 hN hεj
  have hT_Mv : (2 * ε / C.cCone) * C.M_v < 1 := C.T_mul_Mv_lt_one hN hε hεj
  have hε_tr : ε < C.δ₀ / (2 * (1 + (C.L : ℝ))) := by
    have h1 : ε < 2 * ε / C.cCone := by
      have hc1 := C.cCone_le_one
      rw [lt_div_iff₀ C.cCone_pos]; nlinarith
    have h2 : C.r0 < C.δ₀ / (2 * (1 + (C.L : ℝ))) := by
      dsimp only [CoverData.r0]
      have hpos : 0 < 1 + (C.L : ℝ) := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [C.hδ₀]
    linarith
  set τ := localRayTime hD C hN k hε hεh
  set Ψ := localRayProj hD C hN k hε hεh
  set φε := chartGraph hD C hN k hε hεm
  have hφε_lip : LipschitzOnWith C.L φε (Metric.ball 0 (C.Zstar k).r) :=
    lipschitzOnWith_chartGraph hD C hN k hε hεm
  have hφε_cd : ContDiffOn ℝ (⊤ : ℕ∞) φε (Metric.ball 0 (C.Zstar k).r) :=
    (contDiffOn_and_fderiv_chartGraph hD C hN k hε hεm).1
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ => ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |τ x₁ - τ x₂| ≤ C.K_tau * ‖x₁ - x₂‖
  set t₁ := τ x₁
  set t₂ := τ x₂
  have ht₁ := localRayTime_mem_Icc hD C hN k hε hεh hx₁
  have ht₂ := localRayTime_mem_Icc hD C hN k hε hεh hx₂
  by_cases hfar : C.r0 ≤ ‖x₁ - x₂‖
  · have habs : |t₁ - t₂| ≤ 2 * ε / C.cCone := by
      rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    have h1 : |t₁ - t₂| ≤ 1 * ‖x₁ - x₂‖ := by linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right C.one_le_K_tau (norm_nonneg _))
  · push Not at hfar
    by_cases hteq : t₁ = t₂
    · rw [hteq, sub_self, abs_zero]
      exact mul_nonneg (by linarith [C.one_le_K_tau]) (norm_nonneg _)
    · have hx₁Z : x₁ ∈ Metric.ball 0 (C.Z k).r :=
        Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx₁.1
      have hx₂Z : x₂ ∈ Metric.ball 0 (C.Z k).r :=
        Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx₂.1
      obtain ⟨hy₁_mem, heq₁, _⟩ := localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh hx₁
      obtain ⟨hy₂_mem, heq₂, _⟩ := localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh hx₂
      -- For every `s ∈ [0, 2ε/c]`, `x₁ + s • vBase x₁ ∈ ball 0 (Zstar k).r` and within `r0` of `x₁`!
      have hseg_mem : ∀ s ∈ Set.Icc 0 (2 * ε / C.cCone),
          x₁ + s • localVecBase C k x₁ ∈ Metric.ball 0 (C.Zstar k).r ∧
          ‖(x₁ + s • localVecBase C k x₁) - x₁‖ < C.δ₀ / (2 * (1 + (C.L : ℝ))) := by
        intro s hs
        have hv1 : ‖localVecBase C k x₁‖ ≤ 1 :=
          le_trans (norm_projBase_le d _) (norm_localVec_le_one hD C k hx₁Z)
        have hnorm_s : ‖s • localVecBase C k x₁‖ ≤ 2 * ε / C.cCone := by
          rw [norm_smul, Real.norm_of_nonneg hs.1]; nlinarith [hs.1, hs.2, norm_nonneg (localVecBase C k x₁)]
        have hdist_Q : dist ((C.Z k).A.symm (mkPoint d (x₁ + s • localVecBase C k x₁) (C.φ k x₁)))
            (chartGraphPt C k x₁) < 4 * C.δ₀ := by
          rw [chartGraphPt, (C.Z k).A.symm.dist_map, dist_eq_norm, ← mkPoint_sub, sub_self,
            add_sub_cancel_left, norm_mkPoint]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
            Real.sqrt_sq (norm_nonneg _)]
          have hr0_lt : C.r0 < 4 * C.δ₀ := by
            dsimp only [CoverData.r0]
            rw [div_lt_iff₀ (by positivity)]; nlinarith [C.hδ₀, C.L.2]
          linarith
        have hZstar := C.hψ_supp k (chartGraphPt C k x₁) hx₁.2 (Metric.mem_ball.mpr hdist_Q)
        rw [mem_coordCylinder_iff, C.hA k, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint] at hZstar
        refine ⟨hZstar.1, ?_⟩
        rw [add_sub_cancel_left]
        have hr0_lt : C.r0 < C.δ₀ / (2 * (1 + (C.L : ℝ))) := by
          dsimp only [CoverData.r0]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [C.hδ₀, C.L.2]
        linarith
      -- Apply MVT to `f(s) = φε (x₁ + s • vBase x₁)` between `min t₁ t₂` and `max t₁ t₂`!
      set f : ℝ → ℝ := fun s => φε (x₁ + s • localVecBase C k x₁)
      set f' : ℝ → ℝ := fun s =>
        fderiv ℝ φε (x₁ + s • localVecBase C k x₁) (localVecBase C k x₁)
      have hf_deriv : ∀ s ∈ Set.Icc (min t₁ t₂) (max t₁ t₂), HasDerivAt f (f' s) s := by
        intro s hs
        have hsI : s ∈ Set.Icc 0 (2 * ε / C.cCone) :=
          ⟨le_trans (le_min ht₁.1 ht₂.1) hs.1, le_trans hs.2 (max_le ht₁.2 ht₂.2)⟩
        have hmem := (hseg_mem s hsI).1
        have hdiff : DifferentiableAt ℝ φε (x₁ + s • localVecBase C k x₁) :=
          (hφε_cd _ hmem).differentiableWithinAt (by simp) |>.differentiableAt
            (Metric.isOpen_ball.mem_nhds hmem)
        have hlin : HasDerivAt (fun u : ℝ => x₁ + u • localVecBase C k x₁) (localVecBase C k x₁) s := by
          simpa using (hasDerivAt_id s).smul_const (localVecBase C k x₁) |>.const_add x₁
        exact hdiff.hasFDerivAt.comp_hasDerivAt s hlin
      have hmin_lt_max : min t₁ t₂ < max t₁ t₂ := by
        rcases lt_or_gt_of_ne hteq with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      have hf_cont : ContinuousOn f (Set.Icc (min t₁ t₂) (max t₁ t₂)) := fun s hs =>
        (hf_deriv s hs).continuousAt.continuousWithinAt
      obtain ⟨s₀, hs₀, hslope⟩ := exists_hasDerivAt_eq_slope f f' hmin_lt_max hf_cont
        (fun s hs => hf_deriv s (Set.Ioo_subset_Icc_self hs))
      have hs₀I : s₀ ∈ Set.Icc 0 (2 * ε / C.cCone) :=
        ⟨le_trans (le_min ht₁.1 ht₂.1) hs₀.1.le, le_trans hs₀.2.le (max_le ht₁.2 ht₂.2)⟩
      have htr : C.cCone ≤ localVecLast C k x₁ - f' s₀ :=
        localVec_transverse_chartGraph hD C hN k hε hεm hε_tr hx₁ (hseg_mem s₀ hs₀I).1 (hseg_mem s₀ hs₀I).2
      have hmvt : f t₁ - f t₂ = (t₁ - t₂) * f' s₀ := by
        have hne : max t₁ t₂ - min t₁ t₂ ≠ 0 := sub_ne_zero.mpr hmin_lt_max.ne'
        have h1 : f (max t₁ t₂) - f (min t₁ t₂) = (max t₁ t₂ - min t₁ t₂) * f' s₀ := by
          rw [hslope]; field_simp [hne]
        rcases lt_or_gt_of_ne hteq with h | h
        · rw [min_eq_left h.le, max_eq_right h.le] at h1; linarith
        · rw [min_eq_right h.le, max_eq_left h.le] at h1; linarith
      set y_mid := x₁ + t₂ • localVecBase C k x₁
      have hymid_mem : y_mid ∈ Metric.ball 0 (C.Zstar k).r := (hseg_mem t₂ ht₂).1
      -- Algebraic identity: `(t₁ - t₂) * (vLast x₁ - f' s₀) = (φε y_mid - φε (Ψ x₂)) - (φ x₁ - φ x₂) - t₂ * (vLast x₁ - vLast x₂)`
      have halg : (t₁ - t₂) * (localVecLast C k x₁ - f' s₀) =
          (φε y_mid - φε (Ψ x₂)) - (C.φ k x₁ - C.φ k x₂) -
          t₂ * (localVecLast C k x₁ - localVecLast C k x₂) := by
        have hf1 : f t₁ = C.φ k x₁ + t₁ * localVecLast C k x₁ := heq₁
        have hf2 : f t₂ = φε y_mid := rfl
        have h2' : φε (Ψ x₂) = C.φ k x₂ + t₂ * localVecLast C k x₂ := heq₂
        linarith
      -- Bound RHS!
      have hdist_mid : ‖y_mid - Ψ x₂‖ ≤ 2 * ‖x₁ - x₂‖ := by
        have hdiff : y_mid - Ψ x₂ = (x₁ - x₂) + t₂ • (localVecBase C k x₁ - localVecBase C k x₂) := by
          dsimp only [y_mid, Ψ, localRayProj, t₂, τ]
          rw [smul_sub]; abel
        have hlip_v := (localVecBase_lipschitzOnWith C k).dist_le_mul x₁ hx₁Z x₂ hx₂Z
        rw [dist_eq_norm, dist_eq_norm] at hlip_v
        calc ‖y_mid - Ψ x₂‖
            = ‖(x₁ - x₂) + t₂ • (localVecBase C k x₁ - localVecBase C k x₂)‖ := by rw [hdiff]
          _ ≤ ‖x₁ - x₂‖ + ‖t₂ • (localVecBase C k x₁ - localVecBase C k x₂)‖ := norm_add_le _ _
          _ = ‖x₁ - x₂‖ + t₂ * ‖localVecBase C k x₁ - localVecBase C k x₂‖ := by
              rw [norm_smul, Real.norm_of_nonneg ht₂.1]
          _ ≤ ‖x₁ - x₂‖ + t₂ * (C.M_v * ‖x₁ - x₂‖) := by
              refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ ht₂.1) _
              simpa [CoverData.M_v] using hlip_v
          _ = (1 + t₂ * C.M_v) * ‖x₁ - x₂‖ := by ring
          _ ≤ 2 * ‖x₁ - x₂‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have : t₂ * C.M_v ≤ (2 * ε / C.cCone) * C.M_v :=
                mul_le_mul_of_nonneg_right ht₂.2 C.M_v_nonneg
              linarith
      have hterm1 : |φε y_mid - φε (Ψ x₂)| ≤ (C.L : ℝ) * (2 * ‖x₁ - x₂‖) := by
        have h1 := hφε_lip.dist_le_mul y_mid hymid_mem (Ψ x₂) hy₂_mem
        rw [Real.dist_eq, dist_eq_norm] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left hdist_mid C.L.2)
      have hterm2 : |C.φ k x₁ - C.φ k x₂| ≤ (C.L : ℝ) * ‖x₁ - x₂‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using (C.hLip k).dist_le_mul x₁ hx₁Z x₂ hx₂Z
      have hterm3 : |t₂ * (localVecLast C k x₁ - localVecLast C k x₂)| ≤ 1 * ‖x₁ - x₂‖ := by
        rw [abs_mul, abs_of_nonneg ht₂.1]
        have hlip_l := (localVecLast_lipschitzOnWith C k).dist_le_mul x₁ hx₁Z x₂ hx₂Z
        rw [Real.dist_eq, dist_eq_norm] at hlip_l
        have h1 : t₂ * |localVecLast C k x₁ - localVecLast C k x₂| ≤ t₂ * (C.M_v * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (by simpa [CoverData.M_v] using hlip_l) ht₂.1
        have h2 : t₂ * C.M_v ≤ 1 := le_trans (mul_le_mul_of_nonneg_right ht₂.2 C.M_v_nonneg) hT_Mv.le
        nlinarith [norm_nonneg (x₁ - x₂)]
      have hLHS_ge : C.cCone * |t₁ - t₂| ≤ |(t₁ - t₂) * (localVecLast C k x₁ - f' s₀)| := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le C.cCone_pos htr), mul_comm |t₁ - t₂|]
        exact mul_le_mul_of_nonneg_right htr (abs_nonneg _)
      have hRHS_le : |(φε y_mid - φε (Ψ x₂)) - (C.φ k x₁ - C.φ k x₂) -
          t₂ * (localVecLast C k x₁ - localVecLast C k x₂)| ≤ (3 * (C.L : ℝ) + 1) * ‖x₁ - x₂‖ := by
        have htri1 := abs_sub ((φε y_mid - φε (Ψ x₂)) - (C.φ k x₁ - C.φ k x₂))
          (t₂ * (localVecLast C k x₁ - localVecLast C k x₂))
        have htri2 := abs_sub (φε y_mid - φε (Ψ x₂)) (C.φ k x₁ - C.φ k x₂)
        linarith
      have hmain : |t₁ - t₂| ≤ ((3 * (C.L : ℝ) + 1) / C.cCone) * ‖x₁ - x₂‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ C.cCone_pos, mul_comm]
        rw [halg] at hLHS_ge
        exact le_trans hLHS_ge hRHS_le
      exact le_trans hmain (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Uniform Lipschitz bound `C.K_tau + 2` for `localRayProj` on `chartOpen C k`. -/
lemma localRayProj_lipschitzOnWith {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεj : ε < C.epsJac hN) :
    LipschitzOnWith ⟨C.K_tau + 2, by linarith [C.one_le_K_tau]⟩
      (localRayProj hD C hN k hε (lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN))) (chartOpen C k) := by
  have hεh : ε < C.epsHomeo hN := lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN)
  have hT_Mv := C.T_mul_Mv_lt_one hN hε hεj
  have hτ_lip := localRayTime_lipschitzOnWith hD C hN k hε hεj
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hx₁Z : x₁ ∈ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx₁.1
  have hx₂Z : x₂ ∈ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx₂.1
  have ht₂ := localRayTime_mem_Icc hD C hN k hε hεh hx₂
  have hv₁ : ‖localVecBase C k x₁‖ ≤ 1 :=
    le_trans (norm_projBase_le d _) (norm_localVec_le_one hD C k hx₁Z)
  have hdiff : localRayProj hD C hN k hε hεh x₁ - localRayProj hD C hN k hε hεh x₂ =
      (x₁ - x₂) + (localRayTime hD C hN k hε hεh x₁ - localRayTime hD C hN k hε hεh x₂) •
        localVecBase C k x₁ +
      localRayTime hD C hN k hε hεh x₂ • (localVecBase C k x₁ - localVecBase C k x₂) := by
    simp only [localRayProj, sub_smul, smul_sub]; abel
  have h1 : |localRayTime hD C hN k hε hεh x₁ - localRayTime hD C hN k hε hεh x₂| ≤
      C.K_tau * ‖x₁ - x₂‖ := by
    have h := hτ_lip.dist_le_mul x₁ hx₁ x₂ hx₂
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h
  have h2 : ‖localVecBase C k x₁ - localVecBase C k x₂‖ ≤ C.M_v * ‖x₁ - x₂‖ := by
    simpa [CoverData.M_v, dist_eq_norm] using
      (localVecBase_lipschitzOnWith C k).dist_le_mul x₁ hx₁Z x₂ hx₂Z
  have htri1 := norm_add_le ((x₁ - x₂) + (localRayTime hD C hN k hε hεh x₁ -
      localRayTime hD C hN k hε hεh x₂) • localVecBase C k x₁)
    (localRayTime hD C hN k hε hεh x₂ • (localVecBase C k x₁ - localVecBase C k x₂))
  have htri2 := norm_add_le (x₁ - x₂) ((localRayTime hD C hN k hε hεh x₁ -
      localRayTime hD C hN k hε hεh x₂) • localVecBase C k x₁)
  rw [hdiff]
  have hsm1 : ‖(localRayTime hD C hN k hε hεh x₁ - localRayTime hD C hN k hε hεh x₂) •
      localVecBase C k x₁‖ ≤ C.K_tau * ‖x₁ - x₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |localRayTime hD C hN k hε hεh x₁ - localRayTime hD C hN k hε hεh x₂| * ‖localVecBase C k x₁‖
        ≤ (C.K_tau * ‖x₁ - x₂‖) * 1 :=
          mul_le_mul h1 hv₁ (norm_nonneg _) (mul_nonneg (by linarith [C.one_le_K_tau]) (norm_nonneg _))
      _ = C.K_tau * ‖x₁ - x₂‖ := mul_one _
  have hsm2 : ‖localRayTime hD C hN k hε hεh x₂ • (localVecBase C k x₁ - localVecBase C k x₂)‖ ≤
      1 * ‖x₁ - x₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht₂.1]
    have hle1 : localRayTime hD C hN k hε hεh x₂ * C.M_v ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right ht₂.2 C.M_v_nonneg) hT_Mv.le
    calc localRayTime hD C hN k hε hεh x₂ * ‖localVecBase C k x₁ - localVecBase C k x₂‖
        ≤ localRayTime hD C hN k hε hεh x₂ * (C.M_v * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left h2 ht₂.1
      _ = (localRayTime hD C hN k hε hεh x₂ * C.M_v) * ‖x₁ - x₂‖ := by ring
      _ ≤ 1 * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
  change ‖_‖ ≤ (C.K_tau + 2) * ‖x₁ - x₂‖
  linarith

/-- Differentiability of `localVecBase` and `localVecLast` at every differentiability point of `φ_k`. -/
lemma differentiableAt_localVec {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N)
    {x : Rn d} (hdiff : DifferentiableAt ℝ (C.φ k) x) :
    DifferentiableAt ℝ (localVecBase C k) x ∧ DifferentiableAt ℝ (localVecLast C k) x := by
  have h1 : DifferentiableAt ℝ (fun y : Rn d => mkPoint d y (C.φ k y)) x :=
    (mkPointCLM d).differentiableAt.comp x (differentiableAt_id.prodMk hdiff)
  have hAsymm_diff : Differentiable ℝ (C.Z k).A.symm := by
    have heq : ((C.Z k).A.symm : Rn (d + 1) → Rn (d + 1)) =
        fun y => (C.Z k).A.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y +
          (C.Z k).A.symm 0 := by
      funext y
      have h := AffineIsometryEquiv.map_vadd (C.Z k).A.symm 0 y
      rw [vadd_eq_add, vadd_eq_add, add_zero] at h
      exact h
    rw [heq]
    exact (C.Z k).A.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.add
      (differentiable_const _)
  have h2 : DifferentiableAt ℝ (chartGraphPt C k) x :=
    (hAsymm_diff _).comp x h1
  have h3 : DifferentiableAt ℝ (fun y => C.hvec (chartGraphPt C k y)) x :=
    (C.hvec_smooth.differentiable (by simp)).differentiableAt.comp x h2
  have h4 : DifferentiableAt ℝ (localVec C k) x :=
    (C.Z k).A.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x h3
  exact ⟨(projBaseCLM d).differentiableAt.comp x h4, (projLastCLM d).differentiableAt.comp x h4⟩

/-- Exact derivatives of `localRayTime` and `localRayProj`, plus uniform positive lower and upper
bounds on `|(fderiv ℝ localRayProj x).det|` at every joint differentiability point `x ∈ chartOpen C k`! -/
lemma fderiv_localRayProj_and_det_bounds {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεj : ε < C.epsJac hN) {x : Rn d} (hx : x ∈ chartOpen C k)
    (hdiff_φ : DifferentiableAt ℝ (C.φ k) x)
    (hdiff_τ : DifferentiableAt ℝ
      (localRayTime hD C hN k hε (lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN))) x) :
    let hεh := lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN)
    let hεm := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
    let τ := localRayTime hD C hN k hε hεh
    let Ψ := localRayProj hD C hN k hε hεh
    let φε := chartGraph hD C hN k hε hεm
    let α := localVecLast C k x - fderiv ℝ φε (Ψ x) (localVecBase C k x)
    DifferentiableAt ℝ Ψ x ∧
    C.cCone ≤ α ∧
    fderiv ℝ τ x = α⁻¹ • ((fderiv ℝ φε (Ψ x) - fderiv ℝ (C.φ k) x) +
      τ x • ((fderiv ℝ φε (Ψ x)).comp (fderiv ℝ (localVecBase C k) x) -
        fderiv ℝ (localVecLast C k) x)) ∧
    fderiv ℝ Ψ x = ContinuousLinearMap.id ℝ (Rn d) +
      (fderiv ℝ τ x).smulRight (localVecBase C k x) +
      τ x • fderiv ℝ (localVecBase C k) x ∧
    C.c_rank1 / 2 ≤ |(fderiv ℝ Ψ x).det| ∧
    |(fderiv ℝ Ψ x).det| ≤ C.M_det := by
  have hεh : ε < C.epsHomeo hN := lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN)
  have hεm : ε < C.epsMax hN := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  set τ := localRayTime hD C hN k hε hεh
  set Ψ := localRayProj hD C hN k hε hεh
  set φε := chartGraph hD C hN k hε hεm
  have hxZ : x ∈ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1
  obtain ⟨hdiff_vB, hdiff_vL⟩ := differentiableAt_localVec C k hdiff_φ
  have hdiff_Ψ : DifferentiableAt ℝ Ψ x :=
    differentiableAt_id.add (hdiff_τ.smul hdiff_vB)
  have hΨ_fd : HasFDerivAt Ψ
      (ContinuousLinearMap.id ℝ (Rn d) +
        (fderiv ℝ τ x).smulRight (localVecBase C k x) +
        τ x • fderiv ℝ (localVecBase C k) x) x := by
    have hsm := hdiff_τ.hasFDerivAt.smul hdiff_vB.hasFDerivAt
    have h1 := (hasFDerivAt_id x).add hsm
    have heq : ContinuousLinearMap.id ℝ (Rn d) +
        (fderiv ℝ τ x).smulRight (localVecBase C k x) +
        τ x • fderiv ℝ (localVecBase C k) x =
        ContinuousLinearMap.id ℝ (Rn d) +
        (τ x • fderiv ℝ (localVecBase C k) x +
          (fderiv ℝ τ x).smulRight (localVecBase C k x)) := by
      ext v; simp [add_assoc, add_comm, add_left_comm]
    rw [heq]
    exact h1
  have hΨ_fderiv_eq : fderiv ℝ Ψ x = ContinuousLinearMap.id ℝ (Rn d) +
      (fderiv ℝ τ x).smulRight (localVecBase C k x) +
      τ x • fderiv ℝ (localVecBase C k) x := hΨ_fd.fderiv
  -- Differentiate `φε (Ψ y) = φ k y + τ y * localVecLast C k y` on the open neighborhood `chartOpen C k`!
  obtain ⟨hΨx_mem, _, _⟩ := localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh hx
  have hdiff_φε : DifferentiableAt ℝ φε (Ψ x) :=
    ((contDiffOn_and_fderiv_chartGraph hD C hN k hε hεm).1 _ hΨx_mem).differentiableWithinAt (by simp)
      |>.differentiableAt (Metric.isOpen_ball.mem_nhds hΨx_mem)
  have hev_eq : (fun y => φε (Ψ y)) =ᶠ[𝓝 x] (fun y => C.φ k y + τ y * localVecLast C k y) := by
    filter_upwards [(isOpen_chartOpen C k).mem_nhds hx] with y hy
    exact (localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh hy).2.1
  have hLHS_fd : HasFDerivAt (fun y => φε (Ψ y))
      ((fderiv ℝ φε (Ψ x)).comp (fderiv ℝ Ψ x)) x :=
    hdiff_φε.hasFDerivAt.comp x hdiff_Ψ.hasFDerivAt
  have hRHS_fd : HasFDerivAt (fun y => C.φ k y + τ y * localVecLast C k y)
      (fderiv ℝ (C.φ k) x + (localVecLast C k x • fderiv ℝ τ x + τ x • fderiv ℝ (localVecLast C k) x)) x := by
    have hmul := hdiff_τ.hasFDerivAt.mul hdiff_vL.hasFDerivAt
    have h1 := hdiff_φ.hasFDerivAt.add hmul
    have heq : fderiv ℝ (C.φ k) x +
        (localVecLast C k x • fderiv ℝ τ x + τ x • fderiv ℝ (localVecLast C k) x) =
        fderiv ℝ (C.φ k) x +
        (τ x • fderiv ℝ (localVecLast C k) x + localVecLast C k x • fderiv ℝ τ x) := by
      ext v; simp [smul_eq_mul, add_comm]
    rw [heq]
    exact h1
  have hfd_eq := (hLHS_fd.congr_of_eventuallyEq hev_eq.symm).unique hRHS_fd
  -- Transversality `C.cCone ≤ α`!
  set α := localVecLast C k x - fderiv ℝ φε (Ψ x) (localVecBase C k x)
  have hε_tr : ε < C.δ₀ / (2 * (1 + (C.L : ℝ))) := by
    have h1 : ε < 2 * ε / C.cCone := by
      have hc1 := C.cCone_le_one
      rw [lt_div_iff₀ C.cCone_pos]; nlinarith
    have h2 : C.r0 < C.δ₀ / (2 * (1 + (C.L : ℝ))) := by
      dsimp only [CoverData.r0]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [C.hδ₀, C.L.2]
    linarith [C.T_lt_r0 hN hεj]
  have hΨx_near : ‖Ψ x - x‖ < C.δ₀ / (2 * (1 + (C.L : ℝ))) := by
    have ht := localRayTime_mem_Icc hD C hN k hε hεh hx
    have hv1 : ‖localVecBase C k x‖ ≤ 1 :=
      le_trans (norm_projBase_le d _) (norm_localVec_le_one hD C k hxZ)
    rw [show Ψ x - x = τ x • localVecBase C k x by dsimp only [Ψ, localRayProj]; abel,
      norm_smul, Real.norm_of_nonneg ht.1]
    have h1 : τ x * ‖localVecBase C k x‖ ≤ 2 * ε / C.cCone := by nlinarith [ht.1, ht.2, norm_nonneg (localVecBase C k x)]
    have h2 : C.r0 < C.δ₀ / (2 * (1 + (C.L : ℝ))) := by
      dsimp only [CoverData.r0]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [C.hδ₀, C.L.2]
    linarith [C.T_lt_r0 hN hεj]
  have hα_ge : C.cCone ≤ α :=
    localVec_transverse_chartGraph hD C hN k hε hεm hε_tr hx hΨx_mem hΨx_near
  have hα_pos : 0 < α := lt_of_lt_of_le C.cCone_pos hα_ge
  -- Solve for `fderiv ℝ τ x`!
  have hτ_fd : fderiv ℝ τ x = α⁻¹ • ((fderiv ℝ φε (Ψ x) - fderiv ℝ (C.φ k) x) +
      τ x • ((fderiv ℝ φε (Ψ x)).comp (fderiv ℝ (localVecBase C k) x) -
        fderiv ℝ (localVecLast C k) x)) := by
    ext v
    have hv := congrArg (fun L : Rn d →L[ℝ] ℝ => L v) hfd_eq
    rw [hΨ_fderiv_eq] at hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
      ContinuousLinearMap.sub_apply] at hv ⊢
    have h1 : α * fderiv ℝ τ x v =
        (fderiv ℝ φε (Ψ x) v - fderiv ℝ (C.φ k) x v) +
        τ x * (fderiv ℝ φε (Ψ x) (fderiv ℝ (localVecBase C k) x v) -
          fderiv ℝ (localVecLast C k) x v) := by
      dsimp only [α]; linarith
    rw [← h1, inv_mul_cancel_left₀ hα_pos.ne']
  -- Uniform determinant bounds!
  set A₁ : Rn d →L[ℝ] Rn d := ContinuousLinearMap.id ℝ (Rn d) +
    (fderiv ℝ τ x).smulRight (localVecBase C k x)
  have hA₁_det : A₁.det = α⁻¹ * ((localVecLast C k x - fderiv ℝ (C.φ k) x (localVecBase C k x)) +
      τ x * (fderiv ℝ φε (Ψ x) (fderiv ℝ (localVecBase C k) x (localVecBase C k x)) -
        fderiv ℝ (localVecLast C k) x (localVecBase C k x))) := by
    have hrank1 : A₁.det = 1 + fderiv ℝ τ x (localVecBase C k x) := by
      have hlin : A₁.toLinearMap =
          LinearMap.id + (fderiv ℝ τ x).toLinearMap.smulRight (localVecBase C k x) := by
        apply LinearMap.ext; intro v; rfl
      change A₁.toLinearMap.det = _
      rw [hlin]
      exact det_id_add_smulRight (fderiv ℝ τ x).toLinearMap (localVecBase C k x)
    rw [hrank1, hτ_fd]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hne : α ≠ 0 := hα_pos.ne'
    dsimp only [α] at hne ⊢
    field_simp [hne]
    ring
  have ht_Icc := localRayTime_mem_Icc hD C hN k hε hεh hx
  have hvB_le : ‖localVecBase C k x‖ ≤ 1 :=
    le_trans (norm_projBase_le d _) (norm_localVec_le_one hD C k hxZ)
  have hvL_le : |localVecLast C k x| ≤ 1 :=
    le_trans (abs_projLast_le d _) (norm_localVec_le_one hD C k hxZ)
  have hDφε_le : ‖fderiv ℝ φε (Ψ x)‖ ≤ (C.L : ℝ) :=
    norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (lipschitzOnWith_chartGraph hD C hN k hε hεm) hΨx_mem
  have hDvB_le : ‖fderiv ℝ (localVecBase C k) x‖ ≤ C.M_v := by
    have h := norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (localVecBase_lipschitzOnWith C k) hxZ
    simpa [CoverData.M_v] using h
  have hDvL_le : ‖fderiv ℝ (localVecLast C k) x‖ ≤ C.M_v := by
    have h := norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (localVecLast_lipschitzOnWith C k) hxZ
    simpa [CoverData.M_v] using h
  have hDτ_le : ‖fderiv ℝ τ x‖ ≤ C.K_tau := by
    exact norm_fderiv_le_of_lipschitzOnWith (isOpen_chartOpen C k)
      (localRayTime_lipschitzOnWith hD C hN k hε hεj) hx
  have hα_le : α ≤ 1 + (C.L : ℝ) := by
    have h1 : |fderiv ℝ φε (Ψ x) (localVecBase C k x)| ≤ (C.L : ℝ) := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ φε (Ψ x) (localVecBase C k x)‖
          ≤ ‖fderiv ℝ φε (Ψ x)‖ * ‖localVecBase C k x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C.L : ℝ) * 1 := mul_le_mul hDφε_le hvB_le (norm_nonneg _) C.L.2
        _ = (C.L : ℝ) := mul_one _
    have := (abs_le.mp hvL_le).2
    have := (abs_le.mp h1).1
    dsimp only [α]; linarith
  have hφ_tr : C.cCone ≤ localVecLast C k x - fderiv ℝ (C.φ k) x (localVecBase C k x) :=
    localVec_transverse_phi hD C k hx hxZ
      (by rw [sub_self, norm_zero]; exact div_pos C.hδ₀ (by positivity)) hdiff_φ
  have hcorr_le : |τ x * (fderiv ℝ φε (Ψ x) (fderiv ℝ (localVecBase C k) x (localVecBase C k x)) -
      fderiv ℝ (localVecLast C k) x (localVecBase C k x))| < C.cCone / 2 := by
    rw [abs_mul, abs_of_nonneg ht_Icc.1]
    have h1 : |fderiv ℝ φε (Ψ x) (fderiv ℝ (localVecBase C k) x (localVecBase C k x))| ≤
        (C.L : ℝ) * C.M_v := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ φε (Ψ x) (fderiv ℝ (localVecBase C k) x (localVecBase C k x))‖
          ≤ ‖fderiv ℝ φε (Ψ x)‖ * ‖fderiv ℝ (localVecBase C k) x (localVecBase C k x)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C.L : ℝ) * (‖fderiv ℝ (localVecBase C k) x‖ * ‖localVecBase C k x‖) :=
            mul_le_mul hDφε_le (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) C.L.2
        _ ≤ (C.L : ℝ) * (C.M_v * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hDvB_le hvB_le (norm_nonneg _) C.M_v_nonneg) C.L.2
        _ = (C.L : ℝ) * C.M_v := by ring
    have h2 : |fderiv ℝ (localVecLast C k) x (localVecBase C k x)| ≤ C.M_v := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (localVecLast C k) x (localVecBase C k x)‖
          ≤ ‖fderiv ℝ (localVecLast C k) x‖ * ‖localVecBase C k x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C.M_v * 1 := mul_le_mul hDvL_le hvB_le (norm_nonneg _) C.M_v_nonneg
        _ = C.M_v := mul_one _
    have htri : |fderiv ℝ φε (Ψ x) (fderiv ℝ (localVecBase C k) x (localVecBase C k x)) -
        fderiv ℝ (localVecLast C k) x (localVecBase C k x)| ≤ ((C.L : ℝ) + 1) * C.M_v := by
      have := abs_sub (fderiv ℝ φε (Ψ x) (fderiv ℝ (localVecBase C k) x (localVecBase C k x)))
        (fderiv ℝ (localVecLast C k) x (localVecBase C k x))
      linarith
    calc τ x * |fderiv ℝ φε (Ψ x) (fderiv ℝ (localVecBase C k) x (localVecBase C k x)) -
          fderiv ℝ (localVecLast C k) x (localVecBase C k x)|
        ≤ (2 * ε / C.cCone) * (((C.L : ℝ) + 1) * C.M_v) :=
          mul_le_mul ht_Icc.2 htri (abs_nonneg _) (div_nonneg (by linarith) C.cCone_pos.le)
      _ < C.cCone / 2 := C.T_mul_LMv_lt_half_cCone hN hε hεj
  have hA₁_ge : C.c_rank1 ≤ A₁.det := by
    rw [hA₁_det]
    have hnum : C.cCone / 2 ≤ (localVecLast C k x - fderiv ℝ (C.φ k) x (localVecBase C k x)) +
        τ x * (fderiv ℝ φε (Ψ x) (fderiv ℝ (localVecBase C k) x (localVecBase C k x)) -
          fderiv ℝ (localVecLast C k) x (localVecBase C k x)) := by
      have := (abs_lt.mp hcorr_le).1
      linarith
    have hinv : (1 + (C.L : ℝ))⁻¹ ≤ α⁻¹ := inv_anti₀ hα_pos hα_le
    calc C.c_rank1 = (1 + (C.L : ℝ))⁻¹ * (C.cCone / 2) := by
          dsimp only [CoverData.c_rank1]; field_simp
      _ ≤ α⁻¹ * (C.cCone / 2) := mul_le_mul_of_nonneg_right hinv (by linarith [C.cCone_pos])
      _ ≤ α⁻¹ * _ := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hα_pos.le)
  have hA₁_norm : ‖A₁‖ ≤ C.R_mat := by
    have hsm : ‖(fderiv ℝ τ x).smulRight (localVecBase C k x)‖ ≤ C.K_tau := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [C.one_le_K_tau]) fun v => ?_
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      calc |fderiv ℝ τ x v| * ‖localVecBase C k x‖
          ≤ (‖fderiv ℝ τ x‖ * ‖v‖) * 1 :=
            mul_le_mul (by simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ τ x) v)
              hvB_le (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ C.K_tau * ‖v‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hDτ_le (norm_nonneg _)
    have hid : ‖ContinuousLinearMap.id ℝ (Rn d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have := norm_add_le (ContinuousLinearMap.id ℝ (Rn d)) ((fderiv ℝ τ x).smulRight (localVecBase C k x))
    dsimp only [CoverData.R_mat]; linarith
  have hdiff_norm : ‖fderiv ℝ Ψ x - A₁‖ < C.etaDet := by
    rw [show fderiv ℝ Ψ x - A₁ = τ x • fderiv ℝ (localVecBase C k) x by rw [hΨ_fderiv_eq]; abel,
      norm_smul, Real.norm_of_nonneg ht_Icc.1]
    calc τ x * ‖fderiv ℝ (localVecBase C k) x‖
        ≤ (2 * ε / C.cCone) * C.M_v :=
          mul_le_mul ht_Icc.2 hDvB_le (norm_nonneg _) (div_nonneg (by linarith) C.cCone_pos.le)
      _ < C.etaDet := C.T_mul_Mv_lt_etaDet hN hε hεj
  have hΨ_norm : ‖fderiv ℝ Ψ x‖ ≤ C.R_mat := by
    have hpert : ‖τ x • fderiv ℝ (localVecBase C k) x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_Icc.1]
      exact le_trans (mul_le_mul ht_Icc.2 hDvB_le (norm_nonneg _)
        (div_nonneg (by linarith) C.cCone_pos.le)) (C.T_mul_Mv_lt_one hN hε hεj).le
    have htri := norm_add_le A₁ (τ x • fderiv ℝ (localVecBase C k) x)
    have hsm : ‖(fderiv ℝ τ x).smulRight (localVecBase C k x)‖ ≤ C.K_tau := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [C.one_le_K_tau]) fun v => ?_
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      calc |fderiv ℝ τ x v| * ‖localVecBase C k x‖
          ≤ (‖fderiv ℝ τ x‖ * ‖v‖) * 1 :=
            mul_le_mul (by simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ τ x) v)
              hvB_le (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ C.K_tau * ‖v‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hDτ_le (norm_nonneg _)
    have hid : ‖ContinuousLinearMap.id ℝ (Rn d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hA₁_le' : ‖A₁‖ ≤ 1 + C.K_tau :=
      le_trans (norm_add_le _ _) (add_le_add hid hsm)
    rw [hΨ_fderiv_eq]
    dsimp only [CoverData.R_mat]
    linarith
  have hdet_close : |(fderiv ℝ Ψ x).det - A₁.det| < C.c_rank1 / 2 :=
    C.etaDet_spec hΨ_norm hA₁_norm hdiff_norm
  have hdet_ge : C.c_rank1 / 2 ≤ |(fderiv ℝ Ψ x).det| := by
    have h1 := (abs_lt.mp hdet_close).1
    have hpos : C.c_rank1 / 2 ≤ (fderiv ℝ Ψ x).det := by linarith
    exact le_trans hpos (le_abs_self _)
  have hdet_le : |(fderiv ℝ Ψ x).det| ≤ C.M_det := C.M_det_spec hΨ_norm
  exact ⟨hdiff_Ψ, hα_ge, hτ_fd, hΨ_fderiv_eq, hdet_ge, hdet_le⟩

/-! #### Section 5.4: Local & Global Surface Measure Weights `ω_j` and Part (iv) -/

noncomputable def CoverData.mWeight {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : ℝ :=
  min 1 ((C.c_rank1 / 2) / Real.sqrt (1 + (C.L : ℝ) ^ 2))

noncomputable def CoverData.MWeight {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : ℝ :=
  max 1 (C.M_det * Real.sqrt (1 + (C.L : ℝ) ^ 2))

lemma CoverData.mWeight_pos {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : 0 < C.mWeight :=
  lt_min zero_lt_one (div_pos (half_pos C.c_rank1_pos) (Real.sqrt_pos.mpr (by positivity)))

lemma CoverData.mWeight_le_one {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : C.mWeight ≤ 1 :=
  min_le_left _ _

lemma CoverData.one_le_MWeight {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) : 1 ≤ C.MWeight :=
  le_max_left _ _

lemma CoverData.mWeight_le_MWeight {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) :
    C.mWeight ≤ C.MWeight := le_trans C.mWeight_le_one C.one_le_MWeight

noncomputable def localWeightRaw {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεj : ε < C.epsJac hN) (x : Rn d) : ℝ :=
  let hεh := lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN)
  let hεm := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  |(fderiv ℝ (localRayProj hD C hN k hε hεh) x).det| *
    Real.sqrt (1 + ‖fderiv ℝ (chartGraph hD C hN k hε hεm)
      (localRayProj hD C hN k hε hεh x)‖ ^ 2) /
    Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2)

noncomputable def localWeight {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεj : ε < C.epsJac hN) (x : Rn d) : ℝ :=
  max C.mWeight (min C.MWeight (localWeightRaw hD C hN k hε hεj x))

lemma localWeight_bounds {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεj : ε < C.epsJac hN) (x : Rn d) :
    C.mWeight ≤ localWeight hD C hN k hε hεj x ∧ localWeight hD C hN k hε hεj x ≤ C.MWeight :=
  ⟨le_max_left _ _, max_le C.mWeight_le_MWeight (min_le_left _ _)⟩

lemma measurable_localRayProj {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεj : ε < C.epsJac hN) :
    Measurable (localRayProj hD C hN k hε (lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN))) := by
  have hεh := lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN)
  have heq : localRayProj hD C hN k hε hεh =
      fun x => x + Set.indicator (chartOpen C k)
        (fun y => localRayTime hD C hN k hε hεh y • localVecBase C k y) x := by
    ext x
    by_cases hx : x ∈ chartOpen C k
    · simp [localRayProj, Set.indicator_of_mem hx]
    · simp [localRayProj, localRayTime, dif_neg hx, Set.indicator_of_notMem hx]
  rw [heq]
  have hsub : chartOpen C k ⊆ Metric.ball 0 (C.Z k).r := fun x hx =>
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1
  have hcont : ContinuousOn (fun y => localRayTime hD C hN k hε hεh y • localVecBase C k y)
      (chartOpen C k) :=
    (localRayTime_lipschitzOnWith hD C hN k hε hεj).continuousOn.smul
      ((localVecBase_lipschitzOnWith C k).continuousOn.mono hsub)
  exact measurable_id.add
    (measurable_indicator_of_continuousOn_isOpen (isOpen_chartOpen C k) hcont)

lemma measurable_localWeight {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεj : ε < C.epsJac hN) :
    Measurable (localWeight hD C hN k hε hεj) := by
  have hεh := lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN)
  have hεm := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  have hΨ_meas := measurable_localRayProj hD C hN k hε hεj
  have h1 : Measurable (fun x => |(fderiv ℝ (localRayProj hD C hN k hε hεh) x).det|) :=
    continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _))
  have h2 : Measurable (fun x => Real.sqrt (1 + ‖fderiv ℝ (chartGraph hD C hN k hε hεm)
      (localRayProj hD C hN k hε hεh x)‖ ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.add (((measurable_fderiv ℝ _).comp hΨ_meas).norm.pow_const 2))
  have h3 : Measurable (fun x => Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.add ((measurable_fderiv ℝ (C.φ k)).norm.pow_const 2))
  have hraw : Measurable (localWeightRaw hD C hN k hε hεj) := (h1.mul h2).div h3
  exact measurable_const.max (measurable_const.min hraw)

lemma localWeight_eq_raw_of_diff {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N) {ε : ℝ} (hε : 0 < ε)
    (hεj : ε < C.epsJac hN) {x : Rn d} (hx : x ∈ chartOpen C k)
    (hdiff_φ : DifferentiableAt ℝ (C.φ k) x)
    (hdiff_τ : DifferentiableAt ℝ
      (localRayTime hD C hN k hε (lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN))) x) :
    localWeight hD C hN k hε hεj x = localWeightRaw hD C hN k hε hεj x := by
  have hεh := lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN)
  have hεm := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  obtain ⟨_, _, _, _, hdet_ge, hdet_le⟩ :=
    fderiv_localRayProj_and_det_bounds hD C hN k hε hεj hx hdiff_φ hdiff_τ
  have hxZ : x ∈ Metric.ball 0 (C.Z k).r :=
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1
  have hΨx_mem := (localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh hx).1
  have hDφ_le : ‖fderiv ℝ (C.φ k) x‖ ≤ (C.L : ℝ) :=
    norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (C.hLip k) hxZ
  have hDφε_le : ‖fderiv ℝ (chartGraph hD C hN k hε hεm) (localRayProj hD C hN k hε hεh x)‖ ≤ (C.L : ℝ) :=
    norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (lipschitzOnWith_chartGraph hD C hN k hε hεm) hΨx_mem
  have hsq_φ_ge : 1 ≤ Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hsq_φ_le : Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2) ≤ Real.sqrt (1 + (C.L : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (fderiv ℝ (C.φ k) x)])
  have hsq_φε_ge : 1 ≤ Real.sqrt (1 + ‖fderiv ℝ (chartGraph hD C hN k hε hεm)
      (localRayProj hD C hN k hε hεh x)‖ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hsq_φε_le : Real.sqrt (1 + ‖fderiv ℝ (chartGraph hD C hN k hε hεm)
      (localRayProj hD C hN k hε hεh x)‖ ^ 2) ≤ Real.sqrt (1 + (C.L : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (fderiv ℝ (chartGraph hD C hN k hε hεm)
      (localRayProj hD C hN k hε hεh x))])
  have hlow : C.mWeight ≤ localWeightRaw hD C hN k hε hεj x := by
    refine le_trans (min_le_right _ _) ?_
    dsimp only [localWeightRaw]
    have hnum : C.c_rank1 / 2 ≤ |(fderiv ℝ (localRayProj hD C hN k hε hεh) x).det| *
        Real.sqrt (1 + ‖fderiv ℝ (chartGraph hD C hN k hε hεm)
          (localRayProj hD C hN k hε hεh x)‖ ^ 2) := by
      have := mul_le_mul hdet_ge hsq_φε_ge zero_le_one (abs_nonneg _)
      linarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hsq_φ_le
  have hhigh : localWeightRaw hD C hN k hε hεj x ≤ C.MWeight := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp only [localWeightRaw]
    have hnum : |(fderiv ℝ (localRayProj hD C hN k hε hεh) x).det| *
        Real.sqrt (1 + ‖fderiv ℝ (chartGraph hD C hN k hε hεm)
          (localRayProj hD C hN k hε hεh x)‖ ^ 2) ≤
        C.M_det * Real.sqrt (1 + (C.L : ℝ) ^ 2) :=
      mul_le_mul hdet_le hsq_φε_le (Real.sqrt_nonneg _) (by linarith [C.one_le_M_det])
    calc _ ≤ (C.M_det * Real.sqrt (1 + (C.L : ℝ) ^ 2)) / 1 :=
          div_le_div₀ (mul_nonneg (by linarith [C.one_le_M_det]) (Real.sqrt_nonneg _)) hnum zero_lt_one hsq_φ_ge
      _ = C.M_det * Real.sqrt (1 + (C.L : ℝ) ^ 2) := div_one _
  simp only [localWeight, min_eq_right hhigh, max_eq_right hlow]

/-- Exact surface measure Jacobian identity on every measurable subset `A ⊆ chartOpen C k`! -/
lemma lintegral_localWeight_eq {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (hBdd : Bornology.IsBounded D) (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N)
    {ε : ℝ} (hε : 0 < ε) (hεj : ε < C.epsJac hN)
    {A : Set (Rn d)} (hA_sub : A ⊆ chartOpen C k) (hA_meas : MeasurableSet A) :
    let hεh := lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN)
    ∫⁻ Q in chartGraphPt C k '' A,
      ENNReal.ofReal (localWeight hD C hN k hε hεj (projBase d ((C.Z k).A Q))) ∂(μHE[d]) =
    μHE[d] ((liftHomeo (boundaryHomeo hD hBdd C hN hε hεh)) '' (chartGraphPt C k '' A)) := by
  have hεh : ε < C.epsHomeo hN := lt_of_lt_of_le hεj (C.epsJac_le_epsHomeo hN)
  have hεm : ε < C.epsMax hN := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  set τ := localRayTime hD C hN k hε hεh
  set Ψ := localRayProj hD C hN k hε hεh
  set φε := chartGraph hD C hN k hε hεm
  have hA_Z : A ⊆ Metric.ball 0 (C.Z k).r := fun x hx =>
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) (hA_sub hx).1
  -- Step 1: Pull back LHS to `A ⊆ Rn d` via `lintegral_chartGraph_eq`
  have hf_meas : Measurable (fun Q : Rn (d + 1) =>
      ENNReal.ofReal (localWeight hD C hN k hε hεj (projBase d ((C.Z k).A Q)))) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((measurable_localWeight hD C hN k hε hεj).comp
        ((continuous_projBase d).measurable.comp (C.Z k).A.continuous.measurable))
  have hLHS : ∫⁻ Q in chartGraphPt C k '' A,
      ENNReal.ofReal (localWeight hD C hN k hε hεj (projBase d ((C.Z k).A Q))) ∂(μHE[d]) =
      ∫⁻ x in A, ENNReal.ofReal (localWeight hD C hN k hε hεj x) *
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2)) ∂volume := by
    rw [show chartGraphPt C k '' A = (fun x => (C.Z k).A.symm (mkPoint d x (C.φ k x))) '' A from rfl,
      lintegral_chartGraph_eq (C.Z k) (C.hLip k) hA_Z hA_meas hf_meas]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint]
  -- Step 2: Remove a measurable null set `N` so every `x ∈ A' = A \ N` is differentiable for `φ` and `τ`
  have hae_both : ∀ᵐ x ∂(volume.restrict A),
      DifferentiableAt ℝ (C.φ k) x ∧ DifferentiableAt ℝ τ x := by
    have h1 := ae_restrict_of_ae (s := A) ((C.hLip k).ae_differentiableWithinAt_of_mem (μ := volume))
    have h2 := ae_restrict_of_ae (s := A)
      ((localRayTime_lipschitzOnWith hD C hN k hε hεj).ae_differentiableWithinAt_of_mem (μ := volume))
    filter_upwards [h1, h2, ae_restrict_mem hA_meas] with x hφx hτx hxA
    exact ⟨(hφx (hA_Z hxA)).differentiableAt (Metric.isOpen_ball.mem_nhds (hA_Z hxA)),
      (hτx (hA_sub hxA)).differentiableAt ((isOpen_chartOpen C k).mem_nhds (hA_sub hxA))⟩
  have hnull_bad : volume { x ∈ A | ¬ (DifferentiableAt ℝ (C.φ k) x ∧ DifferentiableAt ℝ τ x) } = 0 := by
    have h1 := (ae_restrict_iff' hA_meas).mp hae_both
    rw [ae_iff] at h1
    refine measure_mono_null (fun x hx => ?_) h1
    simp only [Set.mem_setOf_eq, Classical.not_imp]
    exact hx
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hnull_bad
  set A' : Set (Rn d) := A \ N
  have hA'_meas : MeasurableSet A' := hA_meas.diff hN_meas
  have hA'_sub : A' ⊆ A := Set.diff_subset
  have hA_diff_vol : volume (A \ A') = 0 := by
    refine measure_mono_null (fun x hx => ?_) hN_vol
    by_contra hxN
    exact hx.2 ⟨hx.1, hxN⟩
  have hA'_diff : ∀ x ∈ A', DifferentiableAt ℝ (C.φ k) x ∧ DifferentiableAt ℝ τ x := by
    intro x hx
    by_contra hbad
    exact hx.2 (hN_sub ⟨hx.1, hbad⟩)
  -- On `A'`, `LHS = ∫⁻ y in Ψ '' A', ENNReal.ofReal (√(1 + ‖Dφε y‖^2))` by Change of Variables!
  have hcov : ∫⁻ x in A, ENNReal.ofReal (localWeight hD C hN k hε hεj x) *
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2)) ∂volume =
      ∫⁻ y in Ψ '' A', ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φε y‖ ^ 2)) ∂volume := by
    have hrestr : volume.restrict A = volume.restrict A' := by
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      exact ⟨hA_diff_vol, measure_mono_null (Set.diff_eq_empty.mpr hA'_sub ▸ Set.Subset.refl _) measure_empty⟩
    rw [hrestr]
    have hcongr : ∫⁻ x in A', ENNReal.ofReal (localWeight hD C hN k hε hεj x) *
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2)) ∂volume =
        ∫⁻ x in A', ENNReal.ofReal |(fderiv ℝ Ψ x).det| *
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φε (Ψ x)‖ ^ 2)) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hA'_meas] with x hx
      obtain ⟨hdiff_φ, hdiff_τ⟩ := hA'_diff x hx
      rw [localWeight_eq_raw_of_diff hD C hN k hε hεj (hA_sub (hA'_sub hx)) hdiff_φ hdiff_τ]
      dsimp only [localWeightRaw]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      have hpos : Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      exact div_mul_cancel₀ _ hpos
    rw [hcongr]
    have hf' : ∀ x ∈ A', HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) A' x := fun x hx =>
      ((fderiv_localRayProj_and_det_bounds hD C hN k hε hεj (hA_sub (hA'_sub hx))
        (hA'_diff x hx).1 (hA'_diff x hx).2).1).hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn Ψ A' := (localRayProj_injOn hD C hN k hε hεh).mono (hA'_sub.trans hA_sub)
    exact (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA'_meas hf' hinj
      (fun y => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φε y‖ ^ 2)))).symm
  -- Step 3: Compare with `μHE[d] (liftHomeo Λ '' (chartGraphPt C k '' A))`!
  set Φε : Rn d → Rn (d + 1) := fun y => (C.Z k).A.symm (mkPoint d y (φε y))
  have himg_eq : ∀ S ⊆ chartOpen C k,
      (liftHomeo (boundaryHomeo hD hBdd C hN hε hεh)) '' (chartGraphPt C k '' S) =
        Φε '' (Ψ '' S) := by
    intro S hS
    ext P
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      refine ⟨x, hxS, ?_⟩
      have hxZ : x ∈ Metric.ball 0 (C.Z k).r :=
        Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) (hS hxS).1
      have hfr := chartGraphPt_mem_frontier hD C k hxZ
      rw [liftHomeo, dif_pos hfr, boundaryHomeo_apply]
      have hspec := (localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh (hS hxS)).2.2
      have ht_eq : rayTime hD C hN hε hεh ⟨chartGraphPt C k x, hfr⟩ = τ x := by
        simp [τ, localRayTime, dif_pos (hS hxS)]
      rw [ht_eq]
      exact hspec.symm
    · rintro ⟨x, hxS, rfl⟩
      refine ⟨x, hxS, ?_⟩
      have hxZ : x ∈ Metric.ball 0 (C.Z k).r :=
        Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) (hS hxS).1
      have hfr := chartGraphPt_mem_frontier hD C k hxZ
      rw [liftHomeo, dif_pos hfr, boundaryHomeo_apply]
      have hspec := (localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh (hS hxS)).2.2
      have ht_eq : rayTime hD C hN hε hεh ⟨chartGraphPt C k x, hfr⟩ = τ x := by
        simp [τ, localRayTime, dif_pos (hS hxS)]
      rw [ht_eq]
      exact hspec
  have hΨA'_sub : Ψ '' A' ⊆ Metric.ball 0 (C.Zstar k).r := by
    rintro _ ⟨x, hx, rfl⟩
    exact (localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh (hA_sub (hA'_sub hx))).1
  have hΨA'_meas : MeasurableSet (Ψ '' A') := by
    have hcont : ContinuousOn Ψ A' :=
      (localRayProj_lipschitzOnWith hD C hN k hε hεj).continuousOn.mono (hA'_sub.trans hA_sub)
    have hinj : Set.InjOn Ψ A' := (localRayProj_injOn hD C hN k hε hεh).mono (hA'_sub.trans hA_sub)
    have hme := hcont.measurableEmbedding hA'_meas hinj
    have hrange : Set.range (A'.domRestrict Ψ) = Ψ '' A' := by
      ext y; simp [Set.domRestrict]
    rw [← hrange]
    exact hme.measurableSet_range
  have hΦε_A' : μHE[d] (Φε '' (Ψ '' A')) =
      ∫⁻ y in Ψ '' A', ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φε y‖ ^ 2)) ∂volume := by
    rw [show Φε '' (Ψ '' A') = (C.Z k).A.symm '' ((fun y => mkPoint d y (φε y)) '' (Ψ '' A')) by
      simp [Set.image_image, Φε],
      (C.Z k).A.symm.isometry.euclideanHausdorffMeasure_image]
    exact hausdorffMeasure_graph_eq_lintegral (C.Zstar k).hr
      (lipschitzOnWith_chartGraph hD C hN k hε hεm) hΨA'_sub hΨA'_meas
  -- Nullity of `Φε '' (Ψ '' (A \ A'))`: both `Ψ` and `Φε` are Lipschitz!
  have hnull_img : μHE[d] (Φε '' (Ψ '' (A \ A'))) = 0 := by
    have hΨ_null : volume (Ψ '' (A \ A')) = 0 := by
      have hlip := (localRayProj_lipschitzOnWith hD C hN k hε hεj).mono
        ((Set.diff_subset (s := A) (t := A')).trans hA_sub)
      have hle := lipschitzOnWith_euclideanHausdorffMeasure_image_le (d := d) hlip
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume d, hA_diff_vol, mul_zero] at hle
      exact le_antisymm hle bot_le
    have hΦε_lip : LipschitzOnWith (1 + C.L) Φε (Metric.ball 0 (C.Zstar k).r) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      simp only [Φε, (C.Z k).A.symm.dist_map, dist_eq_norm, ← mkPoint_sub, norm_mkPoint]
      have h1 : |φε x - φε y| ≤ (C.L : ℝ) * ‖x - y‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using
          (lipschitzOnWith_chartGraph hD C hN k hε hεm).dist_le_mul x hx y hy
      have h2 : ‖x - y‖ ^ 2 + (φε x - φε y) ^ 2 ≤ ((1 + (C.L : ℝ)) * ‖x - y‖) ^ 2 := by
        have hsq : (φε x - φε y) ^ 2 ≤ ((C.L : ℝ) * ‖x - y‖) ^ 2 := by
          rw [← sq_abs (φε x - φε y)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith [norm_nonneg (x - y), C.L.2]
      calc Real.sqrt (‖x - y‖ ^ 2 + (φε x - φε y) ^ 2)
          ≤ Real.sqrt (((1 + (C.L : ℝ)) * ‖x - y‖) ^ 2) := Real.sqrt_le_sqrt h2
        _ = (1 + (C.L : ℝ)) * ‖x - y‖ := Real.sqrt_sq (by positivity)
        _ = ((1 + C.L : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
    have hsub_diff : Ψ '' (A \ A') ⊆ Metric.ball 0 (C.Zstar k).r := by
      rintro _ ⟨x, hx, rfl⟩
      exact (localRayProj_mem_and_chartGraph_eq hD C hN k hε hεh (hA_sub hx.1)).1
    have hle := lipschitzOnWith_euclideanHausdorffMeasure_image_le (d := d) (hΦε_lip.mono hsub_diff)
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume d, hΨ_null, mul_zero] at hle
    exact le_antisymm hle bot_le
  have hRHS : μHE[d] (Φε '' (Ψ '' A)) = μHE[d] (Φε '' (Ψ '' A')) := by
    have hdecomp : A = A' ∪ (A \ A') := by
      ext x; constructor
      · intro hx; by_cases h : x ∈ A'
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      · rintro (hx | hx)
        · exact hA'_sub hx
        · exact hx.1
    have himg_u : Φε '' (Ψ '' A) = (Φε '' (Ψ '' A')) ∪ (Φε '' (Ψ '' (A \ A'))) := by
      conv_lhs => rw [hdecomp]
      rw [Set.image_union, Set.image_union]
    rw [himg_u]
    exact le_antisymm
      (le_trans (measure_union_le _ _) (by rw [hnull_img, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [hLHS, hcov, ← hΦε_A', ← hRHS, ← himg_eq A hA_sub]

/-- Pointwise a.e. convergence `localWeight_j x → 1` on `chartOpen C k` as `ε j → 0`! -/
lemma tendsto_localWeight_ae {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) (k : Fin C.N)
    (ε : ℕ → ℝ) (hε_pos : ∀ j, 0 < ε j) (hε_j : ∀ j, ε j < C.epsJac hN)
    (hε_tend : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume.restrict (chartOpen C k)),
      Tendsto (fun j => localWeight hD C hN k (hε_pos j) (hε_j j) x) atTop (𝓝 1) := by
  have hε_h : ∀ j, ε j < C.epsHomeo hN := fun j => lt_of_lt_of_le (hε_j j) (C.epsJac_le_epsHomeo hN)
  have hε_m : ∀ j, ε j < C.epsMax hN := fun j => lt_of_lt_of_le (hε_h j) (C.epsHomeo_le_epsMax hN)
  have hU_meas : MeasurableSet (chartOpen C k) := (isOpen_chartOpen C k).measurableSet
  have hU_sub_Z : chartOpen C k ⊆ Metric.ball 0 (C.Z k).r := fun x hx =>
    Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1
  have hU_sub_Zstar : chartOpen C k ⊆ Metric.ball 0 (C.Zstar k).r := fun x hx => hx.1
  -- A.e. `x ∈ chartOpen C k`: `φ` is differentiable at `x`, `τ_j` is differentiable at `x` for all `j`,
  -- AND `fderiv (chartGraph_j) (Ψ_j x) → fderiv φ x`!
  have hae_φ : ∀ᵐ x ∂(volume.restrict (chartOpen C k)), DifferentiableAt ℝ (C.φ k) x := by
    have h1 := ae_restrict_of_ae (s := chartOpen C k)
      ((C.hLip k).ae_differentiableWithinAt_of_mem (μ := volume))
    filter_upwards [h1, ae_restrict_mem hU_meas] with x hx hxU
    exact (hx (hU_sub_Z hxU)).differentiableAt (Metric.isOpen_ball.mem_nhds (hU_sub_Z hxU))
  have hae_τ : ∀ᵐ x ∂(volume.restrict (chartOpen C k)),
      ∀ j, DifferentiableAt ℝ (localRayTime hD C hN k (hε_pos j) (hε_h j)) x := by
    rw [ae_all_iff]
    intro j
    have h1 := ae_restrict_of_ae (s := chartOpen C k)
      ((localRayTime_lipschitzOnWith hD C hN k (hε_pos j) (hε_j j)).ae_differentiableWithinAt_of_mem (μ := volume))
    filter_upwards [h1, ae_restrict_mem hU_meas] with x hx hxU
    exact (hx hxU).differentiableAt ((isOpen_chartOpen C k).mem_nhds hxU)
  have hae_grad : ∀ᵐ x ∂(volume.restrict (chartOpen C k)),
      Tendsto (fun j => fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
        (localRayProj hD C hN k (hε_pos j) (hε_h j) x)) atTop (𝓝 (fderiv ℝ (C.φ k) x)) := by
    have hnear := tendsto_fderiv_chartGraph_ae_near hD C hN k hε_pos hε_m hε_tend
      (K := 2 / C.cCone) (div_nonneg (by norm_num) C.cCone_pos.le)
    have h1 : ∀ᵐ x ∂(volume.restrict (chartOpen C k)),
        ∀ y : ℕ → Rn d, (∀ j, y j ∈ Metric.ball 0 (C.Zstar k).r) →
          (∀ j, ‖y j - x‖ ≤ (2 / C.cCone) * ε j) →
          Tendsto (fun j => fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j)) (y j))
            atTop (𝓝 (fderiv ℝ (C.φ k) x)) :=
      ae_mono (Measure.restrict_mono hU_sub_Zstar le_rfl) hnear
    filter_upwards [h1, ae_restrict_mem hU_meas] with x hx hxU
    refine hx (fun j => localRayProj hD C hN k (hε_pos j) (hε_h j) x) (fun j => ?_) (fun j => ?_)
    · exact (localRayProj_mem_and_chartGraph_eq hD C hN k (hε_pos j) (hε_h j) hxU).1
    · have ht := localRayTime_mem_Icc hD C hN k (hε_pos j) (hε_h j) hxU
      have hv1 : ‖localVecBase C k x‖ ≤ 1 :=
        le_trans (norm_projBase_le d _) (norm_localVec_le_one hD C k (hU_sub_Z hxU))
      rw [show localRayProj hD C hN k (hε_pos j) (hε_h j) x - x =
          localRayTime hD C hN k (hε_pos j) (hε_h j) x • localVecBase C k x by
        simp [localRayProj], norm_smul, Real.norm_of_nonneg ht.1]
      calc localRayTime hD C hN k (hε_pos j) (hε_h j) x * ‖localVecBase C k x‖
          ≤ (2 * ε j / C.cCone) * 1 := mul_le_mul ht.2 hv1 (norm_nonneg _)
            (div_nonneg (by linarith [hε_pos j]) C.cCone_pos.le)
        _ = (2 / C.cCone) * ε j := by ring
  filter_upwards [hae_φ, hae_τ, hae_grad, ae_restrict_mem hU_meas] with x hdiff_φ hdiff_τ hgrad hxU
  -- Show `τ_j x → 0`, `fderiv τ_j x → 0`, `fderiv Ψ_j x → id`, `|det DΨ_j x| → 1`, and `localWeight_j x → 1`!
  have hτ_tend : Tendsto (fun j => localRayTime hD C hN k (hε_pos j) (hε_h j) x) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (localRayTime_mem_Icc hD C hN k (hε_pos j) (hε_h j) hxU).1)
      (fun j => (localRayTime_mem_Icc hD C hN k (hε_pos j) (hε_h j) hxU).2) ?_
    have h1 : Tendsto (fun j => (2 / C.cCone) * ε j) atTop (𝓝 ((2 / C.cCone) * 0)) :=
      tendsto_const_nhds.mul hε_tend
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
  have hDτ_tend : Tendsto (fun j => fderiv ℝ (localRayTime hD C hN k (hε_pos j) (hε_h j)) x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_le : ∀ j, ‖fderiv ℝ (localRayTime hD C hN k (hε_pos j) (hε_h j)) x‖ ≤
        C.cCone⁻¹ * (‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
            (localRayProj hD C hN k (hε_pos j) (hε_h j) x) - fderiv ℝ (C.φ k) x‖ +
          localRayTime hD C hN k (hε_pos j) (hε_h j) x * (((C.L : ℝ) + 1) * C.M_v)) := by
      intro j
      obtain ⟨_, hα_ge, hτ_fd, _, _, _⟩ :=
        fderiv_localRayProj_and_det_bounds hD C hN k (hε_pos j) (hε_j j) hxU hdiff_φ (hdiff_τ j)
      set αj := localVecLast C k x - fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
        (localRayProj hD C hN k (hε_pos j) (hε_h j) x) (localVecBase C k x)
      have hαj_pos : 0 < αj := lt_of_lt_of_le C.cCone_pos hα_ge
      have ht_nn := (localRayTime_mem_Icc hD C hN k (hε_pos j) (hε_h j) hxU).1
      have hΨx_mem := (localRayProj_mem_and_chartGraph_eq hD C hN k (hε_pos j) (hε_h j) hxU).1
      have hDφε_le : ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
          (localRayProj hD C hN k (hε_pos j) (hε_h j) x)‖ ≤ (C.L : ℝ) :=
        norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball
          (lipschitzOnWith_chartGraph hD C hN k (hε_pos j) (hε_m j)) hΨx_mem
      have hDvB_le : ‖fderiv ℝ (localVecBase C k) x‖ ≤ C.M_v := by
        simpa [CoverData.M_v] using
          norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (localVecBase_lipschitzOnWith C k) (hU_sub_Z hxU)
      have hDvL_le : ‖fderiv ℝ (localVecLast C k) x‖ ≤ C.M_v := by
        simpa [CoverData.M_v] using
          norm_fderiv_le_of_lipschitzOnWith Metric.isOpen_ball (localVecLast_lipschitzOnWith C k) (hU_sub_Z hxU)
      rw [hτ_fd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hαj_pos.le)]
      have hinv : αj⁻¹ ≤ C.cCone⁻¹ := inv_anti₀ C.cCone_pos hα_ge
      have hcomp_le : ‖(fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
            (localRayProj hD C hN k (hε_pos j) (hε_h j) x)).comp (fderiv ℝ (localVecBase C k) x) -
          fderiv ℝ (localVecLast C k) x‖ ≤ ((C.L : ℝ) + 1) * C.M_v := by
        have h1 := norm_sub_le ((fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
            (localRayProj hD C hN k (hε_pos j) (hε_h j) x)).comp (fderiv ℝ (localVecBase C k) x))
          (fderiv ℝ (localVecLast C k) x)
        have h2 := ContinuousLinearMap.opNorm_comp_le
          (fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
            (localRayProj hD C hN k (hε_pos j) (hε_h j) x))
          (fderiv ℝ (localVecBase C k) x)
        have h3 : ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
              (localRayProj hD C hN k (hε_pos j) (hε_h j) x)‖ *
            ‖fderiv ℝ (localVecBase C k) x‖ ≤ (C.L : ℝ) * C.M_v :=
          mul_le_mul hDφε_le hDvB_le (norm_nonneg _) C.L.2
        linarith
      have hsum_le : ‖(fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
              (localRayProj hD C hN k (hε_pos j) (hε_h j) x) - fderiv ℝ (C.φ k) x) +
            localRayTime hD C hN k (hε_pos j) (hε_h j) x •
              ((fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
                (localRayProj hD C hN k (hε_pos j) (hε_h j) x)).comp (fderiv ℝ (localVecBase C k) x) -
                fderiv ℝ (localVecLast C k) x)‖ ≤
          ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
              (localRayProj hD C hN k (hε_pos j) (hε_h j) x) - fderiv ℝ (C.φ k) x‖ +
            localRayTime hD C hN k (hε_pos j) (hε_h j) x * (((C.L : ℝ) + 1) * C.M_v) := by
        refine le_trans (norm_add_le _ _) (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_of_nonneg ht_nn]
        exact mul_le_mul_of_nonneg_left hcomp_le ht_nn
      exact mul_le_mul hinv hsum_le (norm_nonneg _) (inv_nonneg.mpr C.cCone_pos.le)
    refine squeeze_zero (fun _ => norm_nonneg _) hnorm_le ?_
    have hsub_tend : Tendsto (fun j => ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
        (localRayProj hD C hN k (hε_pos j) (hε_h j) x) - fderiv ℝ (C.φ k) x‖) atTop (𝓝 0) := by
      have h1 := (hgrad.sub (tendsto_const_nhds (x := fderiv ℝ (C.φ k) x))).norm
      rwa [sub_self, norm_zero] at h1
    have h2 : Tendsto (fun j => C.cCone⁻¹ * (‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
          (localRayProj hD C hN k (hε_pos j) (hε_h j) x) - fderiv ℝ (C.φ k) x‖ +
        localRayTime hD C hN k (hε_pos j) (hε_h j) x * (((C.L : ℝ) + 1) * C.M_v)))
        atTop (𝓝 (C.cCone⁻¹ * (0 + 0 * (((C.L : ℝ) + 1) * C.M_v)))) :=
      tendsto_const_nhds.mul (hsub_tend.add (hτ_tend.mul tendsto_const_nhds))
    simpa using h2
  have hDΨ_tend : Tendsto (fun j => fderiv ℝ (localRayProj hD C hN k (hε_pos j) (hε_h j)) x)
      atTop (𝓝 (ContinuousLinearMap.id ℝ (Rn d))) := by
    have hsm_cont : Continuous (fun L : Rn d →L[ℝ] ℝ => L.smulRight (localVecBase C k x)) :=
      ((ContinuousLinearMap.smulRightL ℝ (Rn d) (Rn d)).flip (localVecBase C k x)).continuous
    have h1 : Tendsto (fun j => ContinuousLinearMap.id ℝ (Rn d) +
        (fderiv ℝ (localRayTime hD C hN k (hε_pos j) (hε_h j)) x).smulRight (localVecBase C k x) +
        localRayTime hD C hN k (hε_pos j) (hε_h j) x • fderiv ℝ (localVecBase C k) x)
        atTop (𝓝 (ContinuousLinearMap.id ℝ (Rn d) +
          (0 : Rn d →L[ℝ] ℝ).smulRight (localVecBase C k x) +
          (0 : ℝ) • fderiv ℝ (localVecBase C k) x)) :=
      (tendsto_const_nhds.add ((hsm_cont.tendsto 0).comp hDτ_tend)).add
        (hτ_tend.smul tendsto_const_nhds)
    have h1' : Tendsto (fun j => ContinuousLinearMap.id ℝ (Rn d) +
        (fderiv ℝ (localRayTime hD C hN k (hε_pos j) (hε_h j)) x).smulRight (localVecBase C k x) +
        localRayTime hD C hN k (hε_pos j) (hε_h j) x • fderiv ℝ (localVecBase C k) x)
        atTop (𝓝 (ContinuousLinearMap.id ℝ (Rn d))) := by
      have h0 : (0 : Rn d →L[ℝ] ℝ).smulRight (localVecBase C k x) = 0 := by ext v; simp
      have hlim : ContinuousLinearMap.id ℝ (Rn d) +
          (0 : Rn d →L[ℝ] ℝ).smulRight (localVecBase C k x) +
          (0 : ℝ) • fderiv ℝ (localVecBase C k) x = ContinuousLinearMap.id ℝ (Rn d) := by
        ext v; simp [h0]
      rwa [hlim] at h1
    refine h1'.congr fun j => ?_
    exact (fderiv_localRayProj_and_det_bounds hD C hN k (hε_pos j) (hε_j j) hxU hdiff_φ (hdiff_τ j)).2.2.2.1.symm
  have hdet_tend : Tendsto (fun j => |(fderiv ℝ (localRayProj hD C hN k (hε_pos j) (hε_h j)) x).det|)
      atTop (𝓝 1) := by
    have h1 := ((continuous_abs.comp ContinuousLinearMap.continuous_det).tendsto
      (ContinuousLinearMap.id ℝ (Rn d))).comp hDΨ_tend
    have hid_det : (abs ∘ ContinuousLinearMap.det) (ContinuousLinearMap.id ℝ (Rn d)) = 1 := by
      change |(LinearMap.id : Rn d →ₗ[ℝ] Rn d).det| = 1
      simp [LinearMap.det_id]
    rwa [hid_det] at h1
  have hsqrt_tend : Tendsto (fun j => Real.sqrt (1 + ‖fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
      (localRayProj hD C hN k (hε_pos j) (hε_h j) x)‖ ^ 2))
      atTop (𝓝 (Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add ((hgrad.norm).pow 2))
  have hraw_tend : Tendsto (fun j => localWeightRaw hD C hN k (hε_pos j) (hε_j j) x) atTop (𝓝 1) := by
    have hpos : Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 := (hdet_tend.mul hsqrt_tend).div_const (Real.sqrt (1 + ‖fderiv ℝ (C.φ k) x‖ ^ 2))
    simpa [localWeightRaw, hpos] using h1
  refine hraw_tend.congr fun j => ?_
  exact (localWeight_eq_raw_of_diff hD C hN k (hε_pos j) (hε_j j) hxU hdiff_φ (hdiff_τ j)).symm

/-- Disjoint Borel partition `piece C k` (`k : Fin C.N`) of `frontier D`. -/
def CoverData.piece {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N) :
    Set (Rn (d + 1)) :=
  { Q ∈ frontier D | 0 < C.ψ k Q ∧ ∀ i : Fin C.N, i.1 < k.1 → C.ψ i Q ≤ 0 }

lemma CoverData.measurableSet_piece {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N) :
    MeasurableSet (C.piece k) := by
  have heq : C.piece k = frontier D ∩ (C.ψ k ⁻¹' Set.Ioi 0) ∩
      ⋂ (i : Fin C.N) (_ : i.1 < k.1), C.ψ i ⁻¹' Set.Iic 0 := by
    ext Q
    simp only [CoverData.piece, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ioi, Set.mem_iInter, Set.mem_Iic, and_assoc]
  rw [heq]
  refine (isClosed_frontier.measurableSet.inter
    (isOpen_Ioi.measurableSet.preimage (C.hψ_smooth k).continuous.measurable)).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    isClosed_Iic.measurableSet.preimage (C.hψ_smooth i).continuous.measurable

lemma CoverData.pairwise_disjoint_piece {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) :
    Pairwise fun k₁ k₂ : Fin C.N => Disjoint (C.piece k₁) (C.piece k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro Q h₁ h₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · linarith [h₁.2.1, h₂.2.2 k₁ hlt]
  · linarith [h₂.2.1, h₁.2.2 k₂ hgt]

lemma CoverData.iUnion_piece {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) :
    ⋃ k : Fin C.N, C.piece k = frontier D := by
  ext Q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩; exact hk.1
  · intro hQ
    have hnear : ∃ Q' ∈ frontier D, dist Q Q' < C.δ₀ := ⟨Q, hQ, by simp [C.hδ₀]⟩
    have hsum := C.hψ_sum Q hnear
    have hex : ∃ n : ℕ, ∃ h : n < C.N, 0 < C.ψ ⟨n, h⟩ Q := by
      by_contra h
      push Not at h
      have h0 : ∑ k : Fin C.N, C.ψ k Q ≤ 0 :=
        Finset.sum_nonpos fun k _ => h k.1 k.2
      linarith
    set m := Nat.find hex
    obtain ⟨hm_lt, hm_pos⟩ := Nat.find_spec hex
    refine ⟨⟨m, hm_lt⟩, hQ, hm_pos, fun i hi => ?_⟩
    by_contra hpos
    push Not at hpos
    exact Nat.find_min hex hi ⟨i.2, hpos⟩

lemma CoverData.piece_subset_chartOpen {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (k : Fin C.N) :
    C.piece k ⊆ chartGraphPt C k '' chartOpen C k := by
  intro Q hQ
  have hQ_Zstar : Q ∈ (C.Zstar k).set := C.hψ_supp k Q hQ.2.1 (Metric.mem_ball_self (by linarith [C.hδ₀]))
  have hQ_Z : Q ∈ (C.Z k).set := C.hball_Zstar k Q hQ_Zstar (Metric.mem_ball_self (by linarith [C.hδ₀]))
  set x := projBase d ((C.Z k).A Q)
  have hx_ball : x ∈ Metric.ball 0 (C.Zstar k).r := by
    rw [mem_coordCylinder_iff, C.hA k] at hQ_Zstar; exact hQ_Zstar.1
  have hlast : C.φ k x = projLast d ((C.Z k).A Q) :=
    (chart_mem_frontier_iff hD (C.hchart k) hQ_Z).mp hQ.1
  have hQ_eq : chartGraphPt C k x = Q := by
    dsimp only [chartGraphPt]
    rw [hlast, mkPoint_projBase_projLast, AffineIsometryEquiv.symm_apply_apply]
  refine ⟨x, ⟨hx_ball, ?_⟩, hQ_eq⟩
  rw [hQ_eq]; exact hQ.2.1

/-- Global surface measure Jacobian weight `ω_ε` patched across the disjoint Borel cover `C.piece k`. -/
noncomputable def globalWeight {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεj : ε < C.epsJac hN)
    (Q : Rn (d + 1)) : ℝ :=
  ∑ k : Fin C.N, Set.indicator (C.piece k)
    (fun y => localWeight hD C hN k hε hεj (projBase d ((C.Z k).A y))) Q

lemma measurable_globalWeight {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεj : ε < C.epsJac hN) :
    Measurable (globalWeight hD C hN hε hεj) := by
  refine Finset.measurable_sum Finset.univ fun k _ => ?_
  exact ((measurable_localWeight hD C hN k hε hεj).comp
    ((continuous_projBase d).measurable.comp (C.Z k).A.continuous.measurable)).indicator
    (C.measurableSet_piece k)

lemma globalWeight_eq_on_piece {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεj : ε < C.epsJac hN)
    {k : Fin C.N} {Q : Rn (d + 1)} (hQ : Q ∈ C.piece k) :
    globalWeight hD C hN hε hεj Q =
      localWeight hD C hN k hε hεj (projBase d ((C.Z k).A Q)) := by
  unfold globalWeight
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hQ _
  · intro i _ hik
    have hnot : Q ∉ C.piece i := Set.disjoint_left.mp (C.pairwise_disjoint_piece hik.symm) hQ
    exact Set.indicator_of_notMem hnot _
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma globalWeight_bounds {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεj : ε < C.epsJac hN)
    {Q : Rn (d + 1)} (hQ : Q ∈ frontier D) :
    C.mWeight ≤ globalWeight hD C hN hε hεj Q ∧ globalWeight hD C hN hε hεj Q ≤ C.MWeight := by
  rw [← C.iUnion_piece] at hQ
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hQ
  rw [globalWeight_eq_on_piece hD C hN hε hεj hk]
  exact localWeight_bounds hD C hN k hε hεj _

/-- Complete proof of Part (iv): uniform bounds, exact surface measure Radon–Nikodym identity,
pointwise a.e. convergence `ω_j → 1`, and `L^q` convergence for every `1 ≤ q < ∞`! -/
lemma part_iv_weights {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (hBdd : Bornology.IsBounded D) (C : CoverData d D) (hN : 0 < C.N)
    (ε : ℕ → ℝ) (hε_pos : ∀ j, 0 < ε j) (hε_j : ∀ j, ε j < C.epsJac hN)
    (hε_tend : Tendsto ε atTop (𝓝 0)) :
    let hε_h := fun j => lt_of_lt_of_le (hε_j j) (C.epsJac_le_epsHomeo hN)
    let Λ := fun j => boundaryHomeo hD hBdd C hN (hε_pos j) (hε_h j)
    let ω := fun j => globalWeight hD C hN (hε_pos j) (hε_j j)
    0 < C.mWeight ∧ C.mWeight ≤ C.MWeight ∧
    (∀ j, ∀ Q ∈ frontier D, C.mWeight ≤ ω j Q ∧ ω j Q ≤ C.MWeight) ∧
    (∀ j, ∀ E ⊆ frontier D, MeasurableSet E →
      ∫⁻ Q in E, ENNReal.ofReal (ω j Q) ∂(μHE[d]) =
        (μHE[d]) ((liftHomeo (Λ j)) '' E)) ∧
    (∀ᵐ Q ∂((μHE[d]).restrict (frontier D)), Tendsto (fun j => ω j Q) atTop (𝓝 1)) ∧
    (∀ q : ℝ, 1 ≤ q →
      Tendsto (fun j => ∫ Q in frontier D, |ω j Q - 1| ^ q ∂(μHE[d])) atTop (𝓝 0)) := by
  have hε_h : ∀ j, ε j < C.epsHomeo hN := fun j => lt_of_lt_of_le (hε_j j) (C.epsJac_le_epsHomeo hN)
  set Λ := fun j => boundaryHomeo hD hBdd C hN (hε_pos j) (hε_h j)
  set ω := fun j => globalWeight hD C hN (hε_pos j) (hε_j j)
  -- Helper: `liftHomeo (Λ j)` is injective on `frontier D`
  have hΛ_inj : ∀ j, Set.InjOn (liftHomeo (Λ j)) (frontier D) := by
    intro j Q₁ hQ₁ Q₂ hQ₂ heq
    rw [liftHomeo, dif_pos hQ₁, liftHomeo, dif_pos hQ₂] at heq
    exact congrArg Subtype.val ((Λ j).injective (Subtype.ext heq))
  -- Exact integral identity on measurable `E ⊆ frontier D`
  have hint_id : ∀ j, ∀ E ⊆ frontier D, MeasurableSet E →
      ∫⁻ Q in E, ENNReal.ofReal (ω j Q) ∂(μHE[d]) = μHE[d] ((liftHomeo (Λ j)) '' E) := by
    intro j E hE_sub hE_meas
    set Ek : Fin C.N → Set (Rn (d + 1)) := fun k => E ∩ C.piece k
    have hEk_meas : ∀ k, MeasurableSet (Ek k) := fun k => hE_meas.inter (C.measurableSet_piece k)
    have hEk_disj : Pairwise fun k₁ k₂ => Disjoint (Ek k₁) (Ek k₂) := fun k₁ k₂ hne =>
      (C.pairwise_disjoint_piece hne).mono Set.inter_subset_right Set.inter_subset_right
    have hE_eq : E = ⋃ k : Fin C.N, Ek k := by
      ext Q; constructor
      · intro hQ
        have hfr := hE_sub hQ
        rw [← C.iUnion_piece] at hfr
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hfr
        exact Set.mem_iUnion.mpr ⟨k, hQ, hk⟩
      · intro hQ
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hQ
        exact hk.1
    -- For each `k`, `Ek k = chartGraphPt C k '' Ak` for measurable `Ak ⊆ chartOpen C k`!
    have hpiece_eq : ∀ k : Fin C.N,
        ∫⁻ Q in Ek k, ENNReal.ofReal (ω j Q) ∂(μHE[d]) = μHE[d] ((liftHomeo (Λ j)) '' Ek k) := by
      intro k
      set Ak : Set (Rn d) := chartOpen C k ∩ chartGraphPt C k ⁻¹' Ek k
      have hAk_sub : Ak ⊆ chartOpen C k := Set.inter_subset_left
      have hAk_meas : MeasurableSet Ak := by
        have hsub : chartOpen C k ⊆ Metric.ball 0 (C.Z k).r := fun x hx =>
          Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1
        have hΦext_meas : Measurable (fun x => (C.Z k).A.symm
            (mkPoint d x (Set.indicator (Metric.ball 0 (C.Z k).r) (C.φ k) x))) :=
          (C.Z k).A.symm.continuous.measurable.comp
            ((continuous_mkPoint d).measurable.comp
              (measurable_id.prodMk (measurable_indicator_of_continuousOn_isOpen
                Metric.isOpen_ball (C.hLip k).continuousOn)))
        have heq : Ak = chartOpen C k ∩
            (fun x => (C.Z k).A.symm (mkPoint d x (Set.indicator (Metric.ball 0 (C.Z k).r) (C.φ k) x))) ⁻¹'
              Ek k := by
          ext x; constructor
          · rintro ⟨hxU, hxE⟩
            refine ⟨hxU, ?_⟩
            show (C.Z k).A.symm (mkPoint d x (Set.indicator (Metric.ball 0 (C.Z k).r) (C.φ k) x)) ∈ Ek k
            rw [Set.indicator_of_mem (hsub hxU)]
            exact hxE
          · rintro ⟨hxU, hxE⟩
            refine ⟨hxU, ?_⟩
            have h1 : (C.Z k).A.symm (mkPoint d x (Set.indicator (Metric.ball 0 (C.Z k).r) (C.φ k) x)) ∈ Ek k := hxE
            rwa [Set.indicator_of_mem (hsub hxU)] at h1
        rw [heq]
        exact (isOpen_chartOpen C k).measurableSet.inter (hΦext_meas (hEk_meas k))
      have hEk_img : Ek k = chartGraphPt C k '' Ak := by
        ext Q; constructor
        · intro hQ
          obtain ⟨x, hxU, rfl⟩ := C.piece_subset_chartOpen hD k hQ.2
          exact ⟨x, ⟨hxU, hQ⟩, rfl⟩
        · rintro ⟨x, ⟨_, hxE⟩, rfl⟩; exact hxE
      rw [hEk_img]
      have hcongr : ∫⁻ Q in chartGraphPt C k '' Ak, ENNReal.ofReal (ω j Q) ∂(μHE[d]) =
          ∫⁻ Q in chartGraphPt C k '' Ak,
            ENNReal.ofReal (localWeight hD C hN k (hε_pos j) (hε_j j) (projBase d ((C.Z k).A Q))) ∂(μHE[d]) := by
        refine setLIntegral_congr_fun (by rw [← hEk_img]; exact hEk_meas k) fun Q hQ => ?_
        rw [← hEk_img] at hQ
        dsimp only [ω]
        rw [globalWeight_eq_on_piece hD C hN (hε_pos j) (hε_j j) hQ.2]
      rw [hcongr]
      exact lintegral_localWeight_eq hD hBdd C hN k (hε_pos j) (hε_j j) hAk_sub hAk_meas
    -- Sum over `k : Fin C.N`!
    have hLHS_sum : ∫⁻ Q in E, ENNReal.ofReal (ω j Q) ∂(μHE[d]) =
        ∑' k : Fin C.N, ∫⁻ Q in Ek k, ENNReal.ofReal (ω j Q) ∂(μHE[d]) := by
      conv_lhs => rw [hE_eq]
      exact lintegral_iUnion hEk_meas hEk_disj _
    have hRHS_sum : μHE[d] ((liftHomeo (Λ j)) '' E) =
        ∑' k : Fin C.N, μHE[d] ((liftHomeo (Λ j)) '' Ek k) := by
      conv_lhs => rw [hE_eq, Set.image_iUnion]
      have hdisj_img : Pairwise fun k₁ k₂ => Disjoint ((liftHomeo (Λ j)) '' Ek k₁) ((liftHomeo (Λ j)) '' Ek k₂) := by
        intro k₁ k₂ hne
        rw [Set.disjoint_left]
        rintro _ ⟨Q₁, hQ₁, rfl⟩ ⟨Q₂, hQ₂, hEq⟩
        have hQeq : Q₁ = Q₂ := hΛ_inj j (hE_sub hQ₁.1) (hE_sub hQ₂.1) hEq.symm
        exact Set.disjoint_left.mp (hEk_disj hne) hQ₁ (hQeq ▸ hQ₂)
      have hmeas_img : ∀ k : Fin C.N, MeasurableSet ((liftHomeo (Λ j)) '' Ek k) := by
        intro k
        have hcont_lift : ContinuousOn (liftHomeo (Λ j)) (frontier D) := by
          intro Q hQ
          have h1 : ContinuousAt (fun p : frontier D => ((Λ j p : frontier (approxDomain C (ε j))) : Rn (d + 1))) ⟨Q, hQ⟩ :=
            continuous_subtype_val.continuousAt.comp (Λ j).continuous.continuousAt
          rw [Metric.continuousWithinAt_iff]
          intro r hr
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h1 r hr
          refine ⟨δ, hδ, fun y hy hdy => ?_⟩
          rw [liftHomeo, dif_pos hy, liftHomeo, dif_pos hQ]
          exact hball (x := ⟨y, hy⟩) hdy
        have hme := (hcont_lift.mono (Set.inter_subset_left.trans hE_sub)).measurableEmbedding
          (hEk_meas k) ((hΛ_inj j).mono (Set.inter_subset_left.trans hE_sub))
        have hrange : Set.range ((Ek k).domRestrict (liftHomeo (Λ j))) = (liftHomeo (Λ j)) '' Ek k := by
          ext y; simp [Set.domRestrict]
        rw [← hrange]
        exact hme.measurableSet_range
      exact measure_iUnion hdisj_img hmeas_img
    rw [hLHS_sum, hRHS_sum]
    exact tsum_congr hpiece_eq
  -- Pointwise a.e. convergence `ω j Q → 1` on `frontier D`
  have hae_tend : ∀ᵐ Q ∂((μHE[d]).restrict (frontier D)),
      Tendsto (fun j => ω j Q) atTop (𝓝 1) := by
    have hae_piece : ∀ k : Fin C.N, ∀ᵐ Q ∂((μHE[d]).restrict (C.piece k)),
        Tendsto (fun j => ω j Q) atTop (𝓝 1) := by
      intro k
      have hloc := tendsto_localWeight_ae hD C hN k ε hε_pos hε_j hε_tend
      have hU_sub : chartOpen C k ⊆ Metric.ball 0 (C.Z k).r := fun x hx =>
        Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1
      have hgraph_ae := ae_chartGraph_of_ae_volume (C.Z k) (C.hLip k) hU_sub
        (isOpen_chartOpen C k).measurableSet
        (P := fun Q => Tendsto (fun j => localWeight hD C hN k (hε_pos j) (hε_j j)
          (projBase d ((C.Z k).A Q))) atTop (𝓝 1)) (by
          filter_upwards [hloc] with x hx
          simpa [AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint] using hx)
      have hpiece_ae : ∀ᵐ Q ∂((μHE[d]).restrict (C.piece k)),
          Tendsto (fun j => localWeight hD C hN k (hε_pos j) (hε_j j)
            (projBase d ((C.Z k).A Q))) atTop (𝓝 1) :=
        ae_mono (Measure.restrict_mono (C.piece_subset_chartOpen hD k) le_rfl) hgraph_ae
      filter_upwards [hpiece_ae, ae_restrict_mem (C.measurableSet_piece k)] with Q hQ hQk
      refine hQ.congr fun j => ?_
      exact (globalWeight_eq_on_piece hD C hN (hε_pos j) (hε_j j) hQk).symm
    rw [← C.iUnion_piece]
    rw [ae_iff, Measure.restrict_apply' (MeasurableSet.iUnion C.measurableSet_piece)]
    have hset : { Q | ¬ Tendsto (fun j => ω j Q) atTop (𝓝 1) } ∩ ⋃ k, C.piece k =
        ⋃ k, ({ Q | ¬ Tendsto (fun j => ω j Q) atTop (𝓝 1) } ∩ C.piece k) := Set.inter_iUnion _ _
    rw [hset]
    refine measure_iUnion_null fun k => ?_
    have hk := hae_piece k
    rw [ae_iff, Measure.restrict_apply' (C.measurableSet_piece k)] at hk
    exact hk
  -- `L^q` convergence via Dominated Convergence!
  have hLq : ∀ q : ℝ, 1 ≤ q →
      Tendsto (fun j => ∫ Q in frontier D, |ω j Q - 1| ^ q ∂(μHE[d])) atTop (𝓝 0) := by
    intro q hq
    have hfin_fr : μHE[d] (frontier D) < ⊤ := hausdorffMeasure_frontier_lt_top hD C
    haveI : IsFiniteMeasure ((μHE[d]).restrict (frontier D)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin_fr⟩
    have hzero : (0 : ℝ) = ∫ _ in frontier D, (0 : ℝ) ∂(μHE[d]) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => (C.MWeight + 1) ^ q)
      (fun j => ?_) (integrable_const _) (fun j => ?_) ?_
    · exact (((measurable_globalWeight hD C hN (hε_pos j) (hε_j j)).sub measurable_const).abs.pow_const q).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with Q hQ
      have hb := globalWeight_bounds hD C hN (hε_pos j) (hε_j j) hQ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
      have h1 : |ω j Q - 1| ≤ C.MWeight + 1 := by
        rw [abs_le]; constructor <;> linarith [C.mWeight_pos, C.one_le_MWeight]
      exact h1
    · filter_upwards [hae_tend] with Q hQ
      have h1 : Tendsto (fun j => |ω j Q - 1| ^ q) atTop (𝓝 (|(1 : ℝ) - 1| ^ q)) :=
        ((hQ.sub tendsto_const_nhds).abs).rpow_const (Or.inr (by linarith))
      simpa [Real.zero_rpow (by linarith : q ≠ 0)] using h1
  exact ⟨C.mWeight_pos, C.mWeight_le_MWeight,
    fun j Q hQ => globalWeight_bounds hD C hN (hε_pos j) (hε_j j) hQ,
    hint_id, hae_tend, hLq⟩

/-! ### Section 6: Outward Unit Normals & Part (v) -/

/-- Outward unit normal vector in a coordinate cylinder `Z` for a graph with gradient `L`. -/
noncomputable def chartNormal {d : ℕ} (Z : CoordCylinder d) (L : Rn d →L[ℝ] ℝ) : Rn (d + 1) :=
  Z.A.linearIsometryEquiv.symm
    ((Real.sqrt (1 + ‖L‖ ^ 2))⁻¹ • mkPoint d ((InnerProductSpace.toDual ℝ (Rn d)).symm L) (-1))

lemma continuous_chartNormal {d : ℕ} (Z : CoordCylinder d) :
    Continuous (chartNormal Z) := by
  unfold chartNormal
  refine Z.A.linearIsometryEquiv.symm.continuous.comp ?_
  have hf : Continuous (fun L : Rn d →L[ℝ] ℝ => (Real.sqrt (1 + ‖L‖ ^ 2))⁻¹) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
      (fun L => by dsimp; exact (Real.sqrt_pos.mpr (by positivity)).ne')
  have hg : Continuous (fun L : Rn d →L[ℝ] ℝ =>
      mkPoint d ((InnerProductSpace.toDual ℝ (Rn d)).symm L) (-1)) :=
    (continuous_mkPoint d).comp
      (((InnerProductSpace.toDual ℝ (Rn d)).symm.continuous).prodMk continuous_const)
  exact hf.smul hg

lemma norm_chartNormal {d : ℕ} (Z : CoordCylinder d) (L : Rn d →L[ℝ] ℝ) :
    ‖chartNormal Z L‖ = 1 := by
  unfold chartNormal
  rw [LinearIsometryEquiv.norm_map, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_mkPoint]
  have hg : ‖(InnerProductSpace.toDual ℝ (Rn d)).symm L‖ = ‖L‖ :=
    LinearIsometryEquiv.norm_map _ L
  rw [hg]
  have h1 : ‖L‖ ^ 2 + (-1 : ℝ) ^ 2 = 1 + ‖L‖ ^ 2 := by ring
  rw [h1]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- At any boundary point `Q ∈ Z.set ∩ frontier D` where `φ` is differentiable at `x₀ = projBase (Z.A Q)`,
`chartNormal Z (fderiv ℝ φ x₀)` satisfies `IsUnitOutwardNormal D Q`. -/
lemma isUnitOutwardNormal_chartNormal {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    {Z : CoordCylinder d} {φ : Rn d → ℝ} (hchart : IsLipschitzChart D Z φ)
    {Q : Rn (d + 1)} (hQZ : Q ∈ Z.set) (hQfr : Q ∈ frontier D)
    (hdiff : DifferentiableAt ℝ φ (projBase d (Z.A Q))) :
    IsUnitOutwardNormal D Q (chartNormal Z (fderiv ℝ φ (projBase d (Z.A Q)))) := by
  set x₀ := projBase d (Z.A Q)
  set L := fderiv ℝ φ x₀
  set g := (InnerProductSpace.toDual ℝ (Rn d)).symm L
  set ν := chartNormal Z L
  have hlast_Q : φ x₀ = projLast d (Z.A Q) := (chart_mem_frontier_iff hD hchart hQZ).mp hQfr
  refine ⟨norm_chartNormal Z L, fun ε hε => ?_⟩
  have hsq_pos : 0 < Real.sqrt (1 + ‖L‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set η := ε * Real.sqrt (1 + ‖L‖ ^ 2)
  have hη_pos : 0 < η := mul_pos hε hsq_pos
  -- From `HasFDerivAt φ L x₀`, get `δ₁ > 0`
  have hfd := hdiff.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfd
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.IsLittleO.bound hfd (half_pos hη_pos))
  -- From `IsOpen Z.set`, get `δ₂ > 0`
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp (isOpen_coordCylinder_set Z) Q hQZ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
  have hyZ : y ∈ Z.set := hball₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
  have hy_lt1 : ‖y - Q‖ < δ₁ := by
    have := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hy)
    rwa [dist_eq_norm] at this
  set x := projBase d (Z.A y)
  set t := projLast d (Z.A y)
  have hAy_sub : Z.A.linearIsometryEquiv (y - Q) = mkPoint d (x - x₀) (t - φ x₀) := by
    have h1 : Z.A y - Z.A Q = Z.A.linearIsometryEquiv (y - Q) := by
      have h2 := AffineIsometryEquiv.map_vadd Z.A Q (y - Q)
      rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h2
      rw [h2]; abel
    rw [← h1, hlast_Q]
    have h3 := mkPoint_projBase_projLast d (Z.A y)
    have h4 := mkPoint_projBase_projLast d (Z.A Q)
    conv_lhs => rw [← h3, ← h4, ← mkPoint_sub]
  have hx_sub_le : ‖x - x₀‖ ≤ ‖y - Q‖ := by
    have h1 : projBase d (Z.A.linearIsometryEquiv (y - Q)) = x - x₀ := by
      rw [hAy_sub, projBase_mkPoint]
    rw [← h1]
    exact le_trans (norm_projBase_le d _) (by rw [LinearIsometryEquiv.norm_map])
  have hrem : |φ x - φ x₀ - L (x - x₀)| ≤ (η / 2) * ‖y - Q‖ := by
    have hdx : dist (x - x₀) 0 < δ₁ := by rw [dist_zero_right]; exact lt_of_le_of_lt hx_sub_le hy_lt1
    have h1 := hball₁ hdx
    rw [add_sub_cancel, Real.norm_eq_abs] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hx_sub_le (by positivity))
  -- Exact inner product identity: `√(1 + ‖L‖^2) * ⟨y - Q, ν⟩ = (φ x - t) + (φ x₀ + L (x - x₀) - φ x)`
  have hinner : Real.sqrt (1 + ‖L‖ ^ 2) * inner ℝ (y - Q) ν =
      (φ x - t) + (φ x₀ + L (x - x₀) - φ x) := by
    have h1 : inner ℝ (y - Q) ν =
        inner ℝ (Z.A.linearIsometryEquiv (y - Q)) (Z.A.linearIsometryEquiv ν) :=
      (Z.A.linearIsometryEquiv.inner_map_map (y - Q) ν).symm
    have h2 : Z.A.linearIsometryEquiv ν =
        (Real.sqrt (1 + ‖L‖ ^ 2))⁻¹ • mkPoint d g (-1) := by
      simp [ν, chartNormal, g]
    rw [h1, h2, hAy_sub, inner_smul_right]
    have h3 : inner ℝ (mkPoint d (x - x₀) (t - φ x₀)) (mkPoint d g (-1)) =
        L (x - x₀) - (t - φ x₀) := by
      have hdot : inner ℝ (mkPoint d (x - x₀) (t - φ x₀)) (mkPoint d g (-1)) =
          inner ℝ (x - x₀) g + (t - φ x₀) * (-1) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_castSucc, mkPoint, WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last]
        congr 1; ring
      rw [hdot, real_inner_comm,
        InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Rn d) (y := L) (x := x - x₀)]
      ring
    rw [h3, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
    ring
  have hrem' : |φ x₀ + L (x - x₀) - φ x| ≤ (η / 2) * ‖y - Q‖ := by
    have : φ x₀ + L (x - x₀) - φ x = -(φ x - φ x₀ - L (x - x₀)) := by ring
    rwa [this, abs_neg]
  have hrem_lo := (abs_le.mp hrem').1
  have hrem_hi := (abs_le.mp hrem').2
  constructor
  · intro hlt
    have hmul : Real.sqrt (1 + ‖L‖ ^ 2) * inner ℝ (y - Q) ν < -η * ‖y - Q‖ := by
      have h1 := mul_lt_mul_of_pos_left hlt hsq_pos
      have : Real.sqrt (1 + ‖L‖ ^ 2) * (-ε * ‖y - Q‖) = -η * ‖y - Q‖ := by dsimp only [η]; ring
      linarith
    rw [hinner] at hmul
    have hφ_lt : φ x < t := by nlinarith [norm_nonneg (y - Q)]
    exact (hchart.2.2 y hyZ).mpr hφ_lt
  · intro hgt
    have hmul : η * ‖y - Q‖ < Real.sqrt (1 + ‖L‖ ^ 2) * inner ℝ (y - Q) ν := by
      have h1 := mul_lt_mul_of_pos_left hgt hsq_pos
      have : Real.sqrt (1 + ‖L‖ ^ 2) * (ε * ‖y - Q‖) = η * ‖y - Q‖ := by dsimp only [η]; ring
      linarith
    rw [hinner] at hmul
    have ht_lt : t < φ x := by nlinarith [norm_nonneg (y - Q)]
    intro hyD
    have := (hchart.2.2 y hyZ).mp hyD
    linarith

/-- Intrinsic uniqueness of the outward unit normal vector! -/
lemma isUnitOutwardNormal_unique {d : ℕ} {D : Set (Rn (d + 1))} {Q ν₁ ν₂ : Rn (d + 1)}
    (h₁ : IsUnitOutwardNormal D Q ν₁) (h₂ : IsUnitOutwardNormal D Q ν₂) :
    ν₁ = ν₂ := by
  by_contra hne
  set u := ν₂ - ν₁
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hsq : ‖u‖ ^ 2 = 2 - 2 * inner ℝ ν₁ ν₂ := by
    have h1 := norm_sub_sq_real ν₂ ν₁
    rw [h₁.1, h₂.1, real_inner_comm] at h1
    dsimp only [u]; linarith
  have hinner_lt : inner ℝ ν₁ ν₂ < 1 := by nlinarith
  set c := 1 - inner ℝ ν₁ ν₂
  have hc_pos : 0 < c := by linarith
  set ε := c / (2 * ‖u‖)
  have hε_pos : 0 < ε := div_pos hc_pos (by positivity)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := h₁.2 ε hε_pos
  obtain ⟨δ₂, hδ₂, hball₂⟩ := h₂.2 ε hε_pos
  set t := min δ₁ δ₂ / (2 * ‖u‖)
  have ht_pos : 0 < t := div_pos (lt_min hδ₁ hδ₂) (by positivity)
  set y := Q + t • u
  have hy_norm : ‖y - Q‖ = t * ‖u‖ := by
    rw [show y - Q = t • u by simp [y], norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hy₁ : y ∈ Metric.ball Q δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm, hy_norm]
    have h1 : t * ‖u‖ = min δ₁ δ₂ / 2 := by dsimp only [t]; field_simp [hu_pos.ne']
    have h2 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    linarith
  have hy₂ : y ∈ Metric.ball Q δ₂ := by
    rw [Metric.mem_ball, dist_eq_norm, hy_norm]
    have h1 : t * ‖u‖ = min δ₁ δ₂ / 2 := by dsimp only [t]; field_simp [hu_pos.ne']
    have h2 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    linarith
  have hεy : ε * ‖y - Q‖ = t * (c / 2) := by
    rw [hy_norm]; dsimp only [ε]; field_simp [hu_pos.ne']
  have hin1 : inner ℝ (y - Q) ν₁ < -ε * ‖y - Q‖ := by
    have h1 : inner ℝ (y - Q) ν₁ = t * (-c) := by
      rw [show y - Q = t • (ν₂ - ν₁) by simp [y, u], inner_smul_left, inner_sub_left,
        real_inner_self_eq_norm_sq, h₁.1, real_inner_comm]
      simp [c]
    rw [h1, show -ε * ‖y - Q‖ = -(ε * ‖y - Q‖) by ring, hεy]
    nlinarith
  have hin2 : inner ℝ (y - Q) ν₂ > ε * ‖y - Q‖ := by
    have h1 : inner ℝ (y - Q) ν₂ = t * c := by
      rw [show y - Q = t • (ν₂ - ν₁) by simp [y, u], inner_smul_left, inner_sub_left,
        real_inner_self_eq_norm_sq, h₂.1]
      simp [c]
    rw [h1, hεy]
    nlinarith
  exact (hball₂ y hy₂).2 hin2 ((hball₁ y hy₁).1 hin1)

/-- Global outward unit normal field `normD` on `frontier D`. -/
noncomputable def globalNormD {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    (Q : Rn (d + 1)) : Rn (d + 1) :=
  ∑ k : Fin C.N, Set.indicator (C.piece k)
    (fun y => chartNormal (C.Z k) (fderiv ℝ (C.φ k) (projBase d ((C.Z k).A y)))) Q

lemma measurable_globalNormD {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) :
    Measurable (globalNormD C) := by
  refine Finset.measurable_sum Finset.univ fun k _ => ?_
  refine ((continuous_chartNormal (C.Z k)).measurable.comp
    ((measurable_fderiv ℝ (C.φ k)).comp
      ((continuous_projBase d).measurable.comp (C.Z k).A.continuous.measurable))).indicator
    (C.measurableSet_piece k)

lemma globalNormD_eq_on_piece {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D)
    {k : Fin C.N} {Q : Rn (d + 1)} (hQ : Q ∈ C.piece k) :
    globalNormD C Q = chartNormal (C.Z k) (fderiv ℝ (C.φ k) (projBase d ((C.Z k).A Q))) := by
  unfold globalNormD
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hQ _
  · intro i _ hik
    have hnot : Q ∉ C.piece i := Set.disjoint_left.mp (C.pairwise_disjoint_piece hik.symm) hQ
    exact Set.indicator_of_notMem hnot _
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Disjoint Borel partition of `⋃ k, (C.Zstar k).set` (which covers `frontier (approxDomain C ε)`). -/
def CoverData.pieceΩ {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N) :
    Set (Rn (d + 1)) :=
  { P | P ∈ (C.Zstar k).set ∧ ∀ i : Fin C.N, i.1 < k.1 → P ∉ (C.Zstar i).set }

lemma CoverData.measurableSet_pieceΩ {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) (k : Fin C.N) :
    MeasurableSet (C.pieceΩ k) := by
  have heq : C.pieceΩ k = (C.Zstar k).set ∩ ⋂ (i : Fin C.N) (_ : i.1 < k.1), ((C.Zstar i).set)ᶜ := by
    ext P; simp only [CoverData.pieceΩ, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
  rw [heq]
  exact (isOpen_coordCylinder_set (C.Zstar k)).measurableSet.inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (isOpen_coordCylinder_set (C.Zstar i)).measurableSet.compl)

lemma CoverData.pairwise_disjoint_pieceΩ {d : ℕ} {D : Set (Rn (d + 1))} (C : CoverData d D) :
    Pairwise fun k₁ k₂ : Fin C.N => Disjoint (C.pieceΩ k₁) (C.pieceΩ k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro P h₁ h₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact h₂.2 k₁ hlt h₁.1
  · exact h₁.2 k₂ hgt h₂.1

/-- Global outward unit normal field `normΩ` on `frontier (approxDomain C ε)`. -/
noncomputable def globalNormΩ {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεm : ε < C.epsMax hN)
    (P : Rn (d + 1)) : Rn (d + 1) :=
  ∑ k : Fin C.N, Set.indicator (C.pieceΩ k)
    (fun y => chartNormal (C.Zstar k)
      (fderiv ℝ (chartGraph hD C hN k hε hεm) (projBase d ((C.Zstar k).A y)))) P

lemma measurable_globalNormΩ {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεm : ε < C.epsMax hN) :
    Measurable (globalNormΩ hD C hN hε hεm) := by
  refine Finset.measurable_sum Finset.univ fun k _ => ?_
  refine ((continuous_chartNormal (C.Zstar k)).measurable.comp
    ((measurable_fderiv ℝ (chartGraph hD C hN k hε hεm)).comp
      ((continuous_projBase d).measurable.comp (C.Zstar k).A.continuous.measurable))).indicator
    (C.measurableSet_pieceΩ k)

lemma globalNormΩ_eq_on_pieceΩ {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεm : ε < C.epsMax hN)
    {k : Fin C.N} {P : Rn (d + 1)} (hP : P ∈ C.pieceΩ k) :
    globalNormΩ hD C hN hε hεm P =
      chartNormal (C.Zstar k) (fderiv ℝ (chartGraph hD C hN k hε hεm) (projBase d ((C.Zstar k).A P))) := by
  unfold globalNormΩ
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hP _
  · intro i _ hik
    have hnot : P ∉ C.pieceΩ i := Set.disjoint_left.mp (C.pairwise_disjoint_pieceΩ hik.symm) hP
    exact Set.indicator_of_notMem hnot _
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma isUnitOutwardNormal_globalNormΩ {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (C : CoverData d D) (hN : 0 < C.N) {ε : ℝ} (hε : 0 < ε) (hεh : ε < C.epsHomeo hN)
    {P : Rn (d + 1)} (hP : P ∈ frontier (approxDomain C ε)) :
    IsUnitOutwardNormal (approxDomain C ε) P
      (globalNormΩ hD C hN hε (lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)) P) := by
  have hεm : ε < C.epsMax hN := lt_of_lt_of_le hεh (C.epsHomeo_le_epsMax hN)
  have hεδ : ε < C.δ₀ := lt_of_lt_of_le hεm (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
  obtain ⟨_, Q₀, hQ₀, hPQ₀⟩ := frontier_approxDomain_near_frontier hD C hε hεδ hP
  -- `Q₀ ∈ C.piece k₀`, so `0 < C.ψ k₀ Q₀` and `dist P Q₀ < ε < 4 * C.δ₀`, hence `P ∈ (C.Zstar k₀).set`!
  have hex : ∃ n : ℕ, ∃ h : n < C.N, P ∈ (C.Zstar ⟨n, h⟩).set := by
    have hQ₀' := hQ₀
    rw [← C.iUnion_piece] at hQ₀'
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hQ₀'
    refine ⟨k₀.1, k₀.2, C.hψ_supp k₀ Q₀ hk₀.2.1 ?_⟩
    rw [Metric.mem_ball]
    linarith [C.hδ₀]
  set m := Nat.find hex
  obtain ⟨hm_lt, hm_mem⟩ := Nat.find_spec hex
  set k : Fin C.N := ⟨m, hm_lt⟩
  have hPk : P ∈ C.pieceΩ k := by
    refine ⟨hm_mem, fun i hi => ?_⟩
    intro hmem
    exact Nat.find_min hex hi ⟨i.2, hmem⟩
  rw [globalNormΩ_eq_on_pieceΩ hD C hN hε hεm hPk]
  have hch : IsLipschitzChart (approxDomain C ε) (C.Zstar k) (chartGraph hD C hN k hε hεm) :=
    ⟨⟨C.L, lipschitzOnWith_chartGraph hD C hN k hε hεm⟩,
      fun y hy => (chartGraph_spec hD C hN k hε hεm hy).1,
      fun y hy => chartGraph_mem_approxDomain_iff hD C hN k hε hεm hy⟩
  have hx_mem : projBase d ((C.Zstar k).A P) ∈ Metric.ball 0 (C.Zstar k).r :=
    (mem_coordCylinder_iff (C.Zstar k) P).mp hm_mem |>.1
  have hdiff : DifferentiableAt ℝ (chartGraph hD C hN k hε hεm) (projBase d ((C.Zstar k).A P)) :=
    ((contDiffOn_and_fderiv_chartGraph hD C hN k hε hεm).1 _ hx_mem).differentiableWithinAt (by simp)
      |>.differentiableAt (Metric.isOpen_ball.mem_nhds hx_mem)
  exact isUnitOutwardNormal_chartNormal (isOpen_approxDomain hD C hε) hch hm_mem hP hdiff

/-- Complete proof of Part (v): outward unit normals `N` (a.e. on `∂D`) and `N_j` (everywhere on
`∂Ω_j`), with `N_j ∘ Λ_j → N` pointwise a.e. and in `L^q(∂D, μHE[d])` for every `1 ≤ q < ∞`! -/
lemma part_v_normals {d : ℕ} {D : Set (Rn (d + 1))} (hD : IsOpen D)
    (hBdd : Bornology.IsBounded D) (C : CoverData d D) (hN : 0 < C.N)
    (ε : ℕ → ℝ) (hε_pos : ∀ j, 0 < ε j) (hε_j : ∀ j, ε j < C.epsJac hN)
    (hε_tend : Tendsto ε atTop (𝓝 0)) :
    let hε_h := fun j => lt_of_lt_of_le (hε_j j) (C.epsJac_le_epsHomeo hN)
    let hε_m := fun j => lt_of_lt_of_le (hε_h j) (C.epsHomeo_le_epsMax hN)
    let Λ := fun j => boundaryHomeo hD hBdd C hN (hε_pos j) (hε_h j)
    let normD := globalNormD C
    let normΩ := fun j => globalNormΩ hD C hN (hε_pos j) (hε_m j)
    (∀ᵐ Q ∂((μHE[d]).restrict (frontier D)), IsUnitOutwardNormal D Q (normD Q)) ∧
    (∀ j, ∀ P ∈ frontier (approxDomain C (ε j)), IsUnitOutwardNormal (approxDomain C (ε j)) P (normΩ j P)) ∧
    (∀ᵐ Q ∂((μHE[d]).restrict (frontier D)),
      Tendsto (fun j => normΩ j (liftHomeo (Λ j) Q)) atTop (𝓝 (normD Q))) ∧
    (∀ q : ℝ, 1 ≤ q →
      Tendsto (fun j => ∫ Q in frontier D,
        ‖normΩ j (liftHomeo (Λ j) Q) - normD Q‖ ^ q ∂(μHE[d])) atTop (𝓝 0)) := by
  have hε_h : ∀ j, ε j < C.epsHomeo hN := fun j => lt_of_lt_of_le (hε_j j) (C.epsJac_le_epsHomeo hN)
  have hε_m : ∀ j, ε j < C.epsMax hN := fun j => lt_of_lt_of_le (hε_h j) (C.epsHomeo_le_epsMax hN)
  set Λ := fun j => boundaryHomeo hD hBdd C hN (hε_pos j) (hε_h j)
  set normD := globalNormD C
  set normΩ := fun j => globalNormΩ hD C hN (hε_pos j) (hε_m j)
  -- Clause 2: `normΩ j P` is outward unit normal everywhere on `frontier (approxDomain C (ε j))`
  have hnormΩ_all : ∀ j, ∀ P ∈ frontier (approxDomain C (ε j)),
      IsUnitOutwardNormal (approxDomain C (ε j)) P (normΩ j P) := fun j _ hP =>
    isUnitOutwardNormal_globalNormΩ hD C hN (hε_pos j) (hε_h j) hP
  -- Clause 1: `normD Q` is outward unit normal a.e. on `frontier D`
  have hnormD_ae : ∀ᵐ Q ∂((μHE[d]).restrict (frontier D)), IsUnitOutwardNormal D Q (normD Q) := by
    have hpiece : ∀ k : Fin C.N, ∀ᵐ Q ∂((μHE[d]).restrict (C.piece k)),
        IsUnitOutwardNormal D Q (normD Q) := by
      intro k
      have hU_sub : chartOpen C k ⊆ Metric.ball 0 (C.Z k).r := fun x hx =>
        Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1
      have hae_diff : ∀ᵐ x ∂(volume.restrict (chartOpen C k)), DifferentiableAt ℝ (C.φ k) x := by
        have h1 := ae_restrict_of_ae (s := chartOpen C k)
          ((C.hLip k).ae_differentiableWithinAt_of_mem (μ := volume))
        filter_upwards [h1, ae_restrict_mem (isOpen_chartOpen C k).measurableSet] with x hx hxU
        exact (hx (hU_sub hxU)).differentiableAt (Metric.isOpen_ball.mem_nhds (hU_sub hxU))
      have hgraph := ae_chartGraph_of_ae_volume (C.Z k) (C.hLip k) hU_sub
        (isOpen_chartOpen C k).measurableSet
        (P := fun Q => Q ∈ (C.Z k).set ∧ Q ∈ frontier D ∧
          DifferentiableAt ℝ (C.φ k) (projBase d ((C.Z k).A Q))) (by
          filter_upwards [hae_diff, ae_restrict_mem (isOpen_chartOpen C k).measurableSet] with x hx hxU
          have hZstar := chartGraphPt_mem_Zstar C k hxU.1
          have hZ := C.hball_Zstar k _ hZstar (Metric.mem_ball_self (by linarith [C.hδ₀]))
          have hfr := chartGraphPt_mem_frontier hD C k (hU_sub hxU)
          refine ⟨hZ, hfr, ?_⟩
          simpa [chartGraphPt, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint] using hx)
      have hpiece' := ae_mono (Measure.restrict_mono (C.piece_subset_chartOpen hD k) le_rfl) hgraph
      filter_upwards [hpiece', ae_restrict_mem (C.measurableSet_piece k)] with Q hQ hQk
      rw [show normD Q = chartNormal (C.Z k) (fderiv ℝ (C.φ k) (projBase d ((C.Z k).A Q))) from
        globalNormD_eq_on_piece C hQk]
      exact isUnitOutwardNormal_chartNormal hD (C.hchart k) hQ.1 hQ.2.1 hQ.2.2
    have hfr_eq : (μHE[d]).restrict (frontier D) = (μHE[d]).restrict (⋃ k, C.piece k) := by
      rw [C.iUnion_piece]
    rw [hfr_eq, ae_iff, Measure.restrict_apply' (MeasurableSet.iUnion C.measurableSet_piece)]
    have hset : { Q | ¬ IsUnitOutwardNormal D Q (normD Q) } ∩ ⋃ k, C.piece k =
        ⋃ k, ({ Q | ¬ IsUnitOutwardNormal D Q (normD Q) } ∩ C.piece k) := Set.inter_iUnion _ _
    rw [hset]
    refine measure_iUnion_null fun k => ?_
    have hk := hpiece k
    rw [ae_iff, Measure.restrict_apply' (C.measurableSet_piece k)] at hk
    exact hk
  -- Clause 3: pointwise a.e. convergence `normΩ j (liftHomeo (Λ j) Q) → normD Q`
  have hae_tend : ∀ᵐ Q ∂((μHE[d]).restrict (frontier D)),
      Tendsto (fun j => normΩ j (liftHomeo (Λ j) Q)) atTop (𝓝 (normD Q)) := by
    have hpiece : ∀ k : Fin C.N, ∀ᵐ Q ∂((μHE[d]).restrict (C.piece k)),
        Tendsto (fun j => normΩ j (liftHomeo (Λ j) Q)) atTop (𝓝 (normD Q)) := by
      intro k
      have hU_meas := (isOpen_chartOpen C k).measurableSet
      have hU_sub_Z : chartOpen C k ⊆ Metric.ball 0 (C.Z k).r := fun x hx =>
        Metric.ball_subset_ball (by rw [C.hr k]; linarith [(C.Z k).hr]) hx.1
      have hU_sub_Zstar : chartOpen C k ⊆ Metric.ball 0 (C.Zstar k).r := fun x hx => hx.1
      have hnear := tendsto_fderiv_chartGraph_ae_near hD C hN k hε_pos hε_m hε_tend
        (K := 2 / C.cCone) (div_nonneg (by norm_num) C.cCone_pos.le)
      have hae_grad : ∀ᵐ x ∂(volume.restrict (chartOpen C k)),
          Tendsto (fun j => fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
            (localRayProj hD C hN k (hε_pos j) (hε_h j) x)) atTop (𝓝 (fderiv ℝ (C.φ k) x)) := by
        have h1 := ae_mono (Measure.restrict_mono hU_sub_Zstar le_rfl) hnear
        filter_upwards [h1, ae_restrict_mem hU_meas] with x hx hxU
        refine hx (fun j => localRayProj hD C hN k (hε_pos j) (hε_h j) x) (fun j => ?_) (fun j => ?_)
        · exact (localRayProj_mem_and_chartGraph_eq hD C hN k (hε_pos j) (hε_h j) hxU).1
        · have ht := localRayTime_mem_Icc hD C hN k (hε_pos j) (hε_h j) hxU
          have hv1 : ‖localVecBase C k x‖ ≤ 1 :=
            le_trans (norm_projBase_le d _) (norm_localVec_le_one hD C k (hU_sub_Z hxU))
          rw [show localRayProj hD C hN k (hε_pos j) (hε_h j) x - x =
              localRayTime hD C hN k (hε_pos j) (hε_h j) x • localVecBase C k x by
            simp [localRayProj, add_sub_cancel_left], norm_smul, Real.norm_of_nonneg ht.1]
          calc localRayTime hD C hN k (hε_pos j) (hε_h j) x * ‖localVecBase C k x‖
              ≤ (2 * ε j / C.cCone) * 1 := mul_le_mul ht.2 hv1 (norm_nonneg _)
                (div_nonneg (by linarith [hε_pos j]) C.cCone_pos.le)
            _ = (2 / C.cCone) * ε j := by ring
      -- For every `x ∈ chartOpen C k` and every `j`, by uniqueness of `IsUnitOutwardNormal`:
      -- `normΩ j (liftHomeo (Λ j) (chartGraphPt C k x)) = chartNormal (C.Z k) (fderiv chartGraph_j (Ψ_j x))`!
      have heq_norm : ∀ x ∈ chartOpen C k, ∀ j,
          normΩ j (liftHomeo (Λ j) (chartGraphPt C k x)) =
            chartNormal (C.Z k) (fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
              (localRayProj hD C hN k (hε_pos j) (hε_h j) x)) := by
        intro x hxU j
        have hfr := chartGraphPt_mem_frontier hD C k (hU_sub_Z hxU)
        set P := liftHomeo (Λ j) (chartGraphPt C k x)
        have hP_fr : P ∈ frontier (approxDomain C (ε j)) := by
          dsimp only [P]
          rw [liftHomeo, dif_pos hfr]
          exact (Λ j ⟨chartGraphPt C k x, hfr⟩).2
        have hP_eq : P = (C.Z k).A.symm (mkPoint d (localRayProj hD C hN k (hε_pos j) (hε_h j) x)
            (chartGraph hD C hN k (hε_pos j) (hε_m j)
              (localRayProj hD C hN k (hε_pos j) (hε_h j) x))) := by
          dsimp only [P]
          rw [liftHomeo, dif_pos hfr, boundaryHomeo_apply]
          have ht_eq : rayTime hD C hN (hε_pos j) (hε_h j) ⟨chartGraphPt C k x, hfr⟩ =
              localRayTime hD C hN k (hε_pos j) (hε_h j) x := by
            simp [localRayTime, dif_pos hxU]
          rw [ht_eq]
          exact (localRayProj_mem_and_chartGraph_eq hD C hN k (hε_pos j) (hε_h j) hxU).2.2
        have hΨx_mem := (localRayProj_mem_and_chartGraph_eq hD C hN k (hε_pos j) (hε_h j) hxU).1
        have hP_Zstar : P ∈ (C.Zstar k).set := by
          rw [mem_coordCylinder_iff, C.hA k, hP_eq, AffineIsometryEquiv.apply_symm_apply,
            projBase_mkPoint, projLast_mkPoint]
          exact ⟨hΨx_mem, (chartGraph_spec hD C hN k (hε_pos j) (hε_m j) hΨx_mem).1⟩
        have hch : IsLipschitzChart (approxDomain C (ε j)) (C.Zstar k)
            (chartGraph hD C hN k (hε_pos j) (hε_m j)) :=
          ⟨⟨C.L, lipschitzOnWith_chartGraph hD C hN k (hε_pos j) (hε_m j)⟩,
            fun y hy => (chartGraph_spec hD C hN k (hε_pos j) (hε_m j) hy).1,
            fun y hy => chartGraph_mem_approxDomain_iff hD C hN k (hε_pos j) (hε_m j) hy⟩
        have hprojP : projBase d ((C.Zstar k).A P) = localRayProj hD C hN k (hε_pos j) (hε_h j) x := by
          rw [C.hA k, hP_eq, AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint]
        have hdiffP : DifferentiableAt ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
            (projBase d ((C.Zstar k).A P)) := by
          rw [hprojP]
          exact ((contDiffOn_and_fderiv_chartGraph hD C hN k (hε_pos j) (hε_m j)).1 _ hΨx_mem).differentiableWithinAt
            (by simp) |>.differentiableAt (Metric.isOpen_ball.mem_nhds hΨx_mem)
        have hnu2 := isUnitOutwardNormal_chartNormal (isOpen_approxDomain hD C (hε_pos j))
          hch hP_Zstar hP_fr hdiffP
        rw [hprojP] at hnu2
        have hcn_eq : chartNormal (C.Zstar k) (fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
            (localRayProj hD C hN k (hε_pos j) (hε_h j) x)) =
            chartNormal (C.Z k) (fderiv ℝ (chartGraph hD C hN k (hε_pos j) (hε_m j))
              (localRayProj hD C hN k (hε_pos j) (hε_h j) x)) := by
          simp [chartNormal, C.hA k]
        rw [hcn_eq] at hnu2
        exact isUnitOutwardNormal_unique (hnormΩ_all j P hP_fr) hnu2
      have hgraph := ae_chartGraph_of_ae_volume (C.Z k) (C.hLip k) hU_sub_Z hU_meas
        (P := fun Q => Tendsto (fun j => normΩ j (liftHomeo (Λ j) Q)) atTop
          (𝓝 (chartNormal (C.Z k) (fderiv ℝ (C.φ k) (projBase d ((C.Z k).A Q)))))) (by
          filter_upwards [hae_grad, ae_restrict_mem hU_meas] with x hgx hxU
          have h1 := ((continuous_chartNormal (C.Z k)).tendsto (fderiv ℝ (C.φ k) x)).comp hgx
          rw [AffineIsometryEquiv.apply_symm_apply, projBase_mkPoint]
          exact h1.congr fun j => (heq_norm x hxU j).symm)
      have hpiece' := ae_mono (Measure.restrict_mono (C.piece_subset_chartOpen hD k) le_rfl) hgraph
      filter_upwards [hpiece', ae_restrict_mem (C.measurableSet_piece k)] with Q hQ hQk
      rwa [show normD Q = chartNormal (C.Z k) (fderiv ℝ (C.φ k) (projBase d ((C.Z k).A Q))) from
        globalNormD_eq_on_piece C hQk]
    have hfr_eq : (μHE[d]).restrict (frontier D) = (μHE[d]).restrict (⋃ k, C.piece k) := by
      rw [C.iUnion_piece]
    rw [hfr_eq, ae_iff, Measure.restrict_apply' (MeasurableSet.iUnion C.measurableSet_piece)]
    have hset : { Q | ¬ Tendsto (fun j => normΩ j (liftHomeo (Λ j) Q)) atTop (𝓝 (normD Q)) } ∩
          ⋃ k, C.piece k =
        ⋃ k, ({ Q | ¬ Tendsto (fun j => normΩ j (liftHomeo (Λ j) Q)) atTop (𝓝 (normD Q)) } ∩
          C.piece k) := Set.inter_iUnion _ _
    rw [hset]
    refine measure_iUnion_null fun k => ?_
    have hk := hpiece k
    rw [ae_iff, Measure.restrict_apply' (C.measurableSet_piece k)] at hk
    exact hk
  -- Clause 4: `L^q` convergence via Dominated Convergence with bound `2^q`!
  have hLq : ∀ q : ℝ, 1 ≤ q →
      Tendsto (fun j => ∫ Q in frontier D, ‖normΩ j (liftHomeo (Λ j) Q) - normD Q‖ ^ q ∂(μHE[d]))
        atTop (𝓝 0) := by
    intro q hq
    have hfin_fr : μHE[d] (frontier D) < ⊤ := hausdorffMeasure_frontier_lt_top hD C
    haveI : IsFiniteMeasure ((μHE[d]).restrict (frontier D)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin_fr⟩
    have hzero : (0 : ℝ) = ∫ _ in frontier D, (0 : ℝ) ∂(μHE[d]) := by simp
    rw [hzero]
    have hcont_lift : ∀ j, ContinuousOn (liftHomeo (Λ j)) (frontier D) := by
      intro j Q hQ
      have h1 : ContinuousAt (fun p : frontier D =>
          ((Λ j p : frontier (approxDomain C (ε j))) : Rn (d + 1))) ⟨Q, hQ⟩ :=
        continuous_subtype_val.continuousAt.comp (Λ j).continuous.continuousAt
      rw [Metric.continuousWithinAt_iff]
      intro r hr
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h1 r hr
      refine ⟨δ, hδ, fun y hy hdy => ?_⟩
      rw [liftHomeo, dif_pos hy, liftHomeo, dif_pos hQ]
      exact hball (x := ⟨y, hy⟩) hdy
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ) ^ q)
      (fun j => ?_) (integrable_const _) (fun j => ?_) ?_
    · have hm1 : AEMeasurable (fun Q => normΩ j (liftHomeo (Λ j) Q)) ((μHE[d]).restrict (frontier D)) :=
        (measurable_globalNormΩ hD C hN (hε_pos j) (hε_m j)).comp_aemeasurable
          ((hcont_lift j).aemeasurable isClosed_frontier.measurableSet)
      have hm2 : AEMeasurable normD ((μHE[d]).restrict (frontier D)) :=
        (measurable_globalNormD C).aemeasurable
      exact ((hm1.sub hm2).norm.pow_const q).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with Q hQ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
      have h1 : ‖normΩ j (liftHomeo (Λ j) Q)‖ = 1 := by
        have hPfr : liftHomeo (Λ j) Q ∈ frontier (approxDomain C (ε j)) := by
          rw [liftHomeo, dif_pos hQ]; exact (Λ j ⟨Q, hQ⟩).2
        exact (hnormΩ_all j _ hPfr).1
      have h2 : ‖normD Q‖ = 1 := by
        have hQ' := hQ; rw [← C.iUnion_piece] at hQ'
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hQ'
        rw [show normD Q = chartNormal (C.Z k) (fderiv ℝ (C.φ k) (projBase d ((C.Z k).A Q))) from
          globalNormD_eq_on_piece C hk]
        exact norm_chartNormal (C.Z k) _
      calc ‖normΩ j (liftHomeo (Λ j) Q) - normD Q‖
          ≤ ‖normΩ j (liftHomeo (Λ j) Q)‖ + ‖normD Q‖ := norm_sub_le _ _
        _ = 2 := by rw [h1, h2]; norm_num
    · filter_upwards [hae_tend] with Q hQ
      have h1 : Tendsto (fun j => ‖normΩ j (liftHomeo (Λ j) Q) - normD Q‖ ^ q)
          atTop (𝓝 (‖normD Q - normD Q‖ ^ q)) :=
        ((hQ.sub tendsto_const_nhds).norm).rpow_const (Or.inr (by linarith))
      simpa [sub_self, norm_zero, Real.zero_rpow (by linarith : q ≠ 0)] using h1
  exact ⟨hnormD_ae, hnormΩ_all, hae_tend, hLq⟩

/-! ### Section 7: Empty-Frontier Case and Final Assembly (`verchota_approx`) -/

/-- A bounded open subset of `ℝ^{d+1}` with empty frontier is empty. -/
lemma eq_empty_of_isOpen_isBounded_frontier_empty {d : ℕ} {D : Set (Rn (d + 1))}
    (hD : IsOpen D) (hBdd : Bornology.IsBounded D) (hfr : frontier D = ∅) :
    D = ∅ := by
  have hcl : IsClosed D := by
    rw [← closure_eq_iff_isClosed]
    refine subset_antisymm (fun x hx => ?_) subset_closure
    by_contra hxD
    exact Set.notMem_empty x (hfr ▸ ⟨hx, by rwa [hD.interior_eq]⟩)
  have hclopen : IsClopen D := ⟨hcl, hD⟩
  rcases isClopen_iff.mp hclopen with h | h
  · exact h
  · exfalso
    obtain ⟨R, hR⟩ := hBdd.subset_closedBall 0
    have hmem : (|R| + 1) • eLast d ∈ Metric.closedBall (0 : Rn (d + 1)) R := hR (h ▸ Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_eLast, mul_one] at hmem
    linarith [le_abs_self R]

/-- Main theorem (Verchota's Theorem A.1) for all bounded Lipschitz domains `D ⊆ ℝ^{d+1}`. -/
lemma verchota_approx :
    ∀ (d : ℕ) (D : Set (Rn (d + 1))),
      IsLipschitzDomain D →
      Bornology.IsBounded D →
      (∃ (h : Rn (d + 1) → Rn (d + 1)) (c δ : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) h ∧ 0 < c ∧ 0 < δ ∧
        ∀ Q ∈ frontier D, c ≤ ‖h Q‖ ∧
          ∀ s ∈ Set.Ioo 0 δ, ∀ w : Rn (d + 1), ‖w‖ < c * s →
            Q + s • h Q + w ∈ D ∧ Q - s • h Q + w ∉ closure D) ∧
      ∃ (Ω : ℕ → Set (Rn (d + 1)))
        (Λ : ∀ j, frontier D ≃ₜ frontier (Ω j)),
        (∀ j, IsSmoothDomain (Ω j) ∧ Bornology.IsBounded (Ω j) ∧ closure (Ω j) ⊆ D) ∧
        (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ Q : frontier D,
          ‖(Q : Rn (d + 1)) - (Λ j Q : Rn (d + 1))‖ < ε) ∧
        (∃ (N : ℕ) (Z Zstar : Fin N → CoordCylinder d)
            (φ : Fin N → Rn d → ℝ) (φApprox : Fin N → ℕ → Rn d → ℝ),
          frontier D ⊆ ⋃ k : Fin N, (Zstar k).set ∧
          ∀ k : Fin N,
            (Zstar k).A = (Z k).A ∧
            (Zstar k).r < (Z k).r ∧
            (Zstar k).h < (Z k).h ∧
            IsLipschitzChart D (Z k) (φ k) ∧
            (∀ j : ℕ, IsSmoothChart (Ω j) (Zstar k) (φApprox k j)) ∧
            (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ Metric.ball 0 (Zstar k).r,
              |φApprox k j x - φ k x| < ε) ∧
            (∀ j : ℕ, ∀ x ∈ Metric.ball 0 (Zstar k).r,
              ENNReal.ofReal ‖fderiv ℝ (φApprox k j) x‖ ≤
                eLpNorm (fun y => fderiv ℝ (φ k) y) ⊤
                  (volume.restrict (Metric.ball 0 (Z k).r))) ∧
            (∀ᵐ x ∂(volume.restrict (Metric.ball 0 (Zstar k).r)),
              Tendsto (fun j => fderiv ℝ (φApprox k j) x) atTop (𝓝 (fderiv ℝ (φ k) x))) ∧
            (∀ q : ℝ, 1 ≤ q →
              Tendsto (fun j => ∫ x in Metric.ball 0 (Zstar k).r,
                ‖fderiv ℝ (φApprox k j) x - fderiv ℝ (φ k) x‖ ^ q) atTop (𝓝 0))) ∧
        (∃ (m M : ℝ) (ω : ℕ → Rn (d + 1) → ℝ),
          0 < m ∧ m ≤ M ∧
          (∀ j, ∀ Q ∈ frontier D, m ≤ ω j Q ∧ ω j Q ≤ M) ∧
          (∀ j, ∀ E ⊆ frontier D, MeasurableSet E →
            ∫⁻ Q in E, ENNReal.ofReal (ω j Q) ∂(μHE[d]) =
              (μHE[d]) ((liftHomeo (Λ j)) '' E)) ∧
          (∀ᵐ Q ∂((μHE[d]).restrict (frontier D)),
            Tendsto (fun j => ω j Q) atTop (𝓝 1)) ∧
          (∀ q : ℝ, 1 ≤ q →
            Tendsto (fun j => ∫ Q in frontier D, |ω j Q - 1| ^ q ∂(μHE[d]))
              atTop (𝓝 0))) ∧
        (∃ (normD : Rn (d + 1) → Rn (d + 1)) (normΩ : ℕ → Rn (d + 1) → Rn (d + 1)),
          (∀ᵐ Q ∂((μHE[d]).restrict (frontier D)), IsUnitOutwardNormal D Q (normD Q)) ∧
          (∀ j, ∀ P ∈ frontier (Ω j), IsUnitOutwardNormal (Ω j) P (normΩ j P)) ∧
          (∀ᵐ Q ∂((μHE[d]).restrict (frontier D)),
            Tendsto (fun j => normΩ j (liftHomeo (Λ j) Q)) atTop (𝓝 (normD Q))) ∧
          (∀ q : ℝ, 1 ≤ q →
            Tendsto (fun j => ∫ Q in frontier D,
              ‖normΩ j (liftHomeo (Λ j) Q) - normD Q‖ ^ q ∂(μHE[d]))
              atTop (𝓝 0))) := by
  intro d D hLip hBdd
  have hD : IsOpen D := hLip.1
  rcases Set.eq_empty_or_nonempty (frontier D) with hfr_empty | hfr_ne
  · -- Empty frontier case: `D = ∅`
    have hD_empty : D = ∅ := eq_empty_of_isOpen_isBounded_frontier_empty hD hBdd hfr_empty
    subst hD_empty
    refine ⟨⟨fun _ => 0, 1, 1, contDiff_const, zero_lt_one, zero_lt_one, fun Q hQ => by simp at hQ⟩,
      fun _ => ∅, fun _ => Homeomorph.refl _, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨⟨isOpen_empty, fun _ h => by simp at h⟩, Bornology.isBounded_empty, by simp⟩
    · intro ε hε; exact ⟨0, fun _ _ Q => by exfalso; simpa using Q.2⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, by simp, fun k => k.elim0⟩
    · refine ⟨1, 1, fun _ _ => 1, zero_lt_one, le_rfl,
        fun _ _ h => by simp at h,
        fun _ E hE _ => by
          have hE0 : E = ∅ := Set.subset_empty_iff.mp (by simpa using hE)
          simp [hE0],
        by simp, fun _ _ => by simp⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, by simp, fun _ _ h => by simp at h, by simp,
        fun _ _ => by simp⟩
  · -- Nonempty frontier case: full construction via `CoverData`
    obtain ⟨C⟩ := exists_coverData hLip hBdd hfr_ne
    have hN : 0 < C.N := by
      obtain ⟨Q, hQ⟩ := hfr_ne
      obtain ⟨k, _⟩ := Set.mem_iUnion.mp (C.hcover hQ)
      exact Nat.pos_of_ne_zero (Fin.pos k).ne'
    set ε : ℕ → ℝ := fun j => C.epsJac hN / ((j : ℝ) + 2)
    have hε_pos : ∀ j, 0 < ε j := fun j => div_pos (C.epsJac_pos hN) (by positivity)
    have hε_j : ∀ j, ε j < C.epsJac hN := fun j => by
      dsimp only [ε]
      rw [div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) < (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith [C.epsJac_pos hN]
    have hε_h : ∀ j, ε j < C.epsHomeo hN := fun j => lt_of_lt_of_le (hε_j j) (C.epsJac_le_epsHomeo hN)
    have hε_m : ∀ j, ε j < C.epsMax hN := fun j => lt_of_lt_of_le (hε_h j) (C.epsHomeo_le_epsMax hN)
    have hε_δ : ∀ j, ε j < C.δ₀ := fun j =>
      lt_of_lt_of_le (hε_m j) (le_trans (C.epsMax_le_half_delta hN) (by linarith [C.hδ₀]))
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    -- Part (i): Regular family of cones
    have hpart_i : ∃ (h : Rn (d + 1) → Rn (d + 1)) (c δ : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) h ∧ 0 < c ∧ 0 < δ ∧
        ∀ Q ∈ frontier D, c ≤ ‖h Q‖ ∧
          ∀ s ∈ Set.Ioo 0 δ, ∀ w : Rn (d + 1), ‖w‖ < c * s →
            Q + s • h Q + w ∈ D ∧ Q - s • h Q + w ∉ closure D := by
      refine ⟨C.hvec, C.cCone, C.δ₀, C.hvec_smooth, C.cCone_pos, C.hδ₀, fun Q hQ => ?_⟩
      have hQnear : ∃ Q' ∈ frontier D, dist Q Q' < C.δ₀ := ⟨Q, hQ, by simp [C.hδ₀]⟩
      refine ⟨C.cCone_le_norm_hvec hD hQ, fun s hs w hw => ?_⟩
      exact ⟨C.cone_in hD hQnear hQ.1 hs.1 hs.2 hw,
        C.cone_out hD hQnear (fun h => hQ.2 (hD.interior_eq.symm ▸ h)) hs.1 hs.2 hw⟩
    -- Parts (ii)–(v)
    set Ω : ℕ → Set (Rn (d + 1)) := fun j => approxDomain C (ε j)
    set Λ : ∀ j, frontier D ≃ₜ frontier (Ω j) :=
      fun j => boundaryHomeo hD hBdd C hN (hε_pos j) (hε_h j)
    refine ⟨hpart_i, Ω, Λ, ?_, ?_, ?_, ?_, ?_⟩
    · -- Part (ii)(a): Smoothness, boundedness, inner containment
      intro j
      have hcl : closure (Ω j) ⊆ D := closure_approxDomain_subset hD C (hε_pos j) (hε_δ j)
      exact ⟨isSmoothDomain_approxDomain hD C hN (hε_pos j) (hε_m j),
        hBdd.subset (subset_closure.trans hcl), hcl⟩
    · -- Part (ii)(b): Uniform convergence `sup |Q - Λ_j(Q)| → 0`
      intro η hη
      have htend_T : Tendsto (fun j => 2 * ε j / C.cCone) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j => (2 / C.cCone) * ε j) atTop (𝓝 ((2 / C.cCone) * 0)) :=
          tendsto_const_nhds.mul hε_tend
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend_T) η hη
      refine ⟨J, fun j hj Q => ?_⟩
      have h1 := boundaryHomeo_dist_le hD hBdd C hN (hε_pos j) (hε_h j) Q
      have h2 : 2 * ε j / C.cCone < η := by
        have := hJ j hj
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by linarith [hε_pos j]) C.cCone_pos)] at this
        exact this
      exact lt_of_le_of_lt h1 h2
    · -- Part (iii): Coordinate cylinder cover and uniform/a.e./`L^q` graph convergence
      refine ⟨C.N, C.Z, C.Zstar, C.φ,
        fun k j => chartGraph hD C hN k (hε_pos j) (hε_m j), C.hcover, fun k => ?_⟩
      refine ⟨C.hA k, by rw [C.hr k]; linarith [(C.Z k).hr], by rw [C.hh k]; linarith [(C.Z k).hh],
        C.hchart k, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        exact ⟨(contDiffOn_and_fderiv_chartGraph hD C hN k (hε_pos j) (hε_m j)).1,
          fun x hx => (chartGraph_spec hD C hN k (hε_pos j) (hε_m j) hx).1,
          fun y hy => chartGraph_mem_approxDomain_iff hD C hN k (hε_pos j) (hε_m j) hy⟩
      · intro η hη
        have htend_b : Tendsto (fun j => ((C.L : ℝ) + 1) * ε j) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (C.L : ℝ) + 1)).mul hε_tend
        obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend_b) η hη
        refine ⟨J, fun j hj x hx => ?_⟩
        obtain ⟨hlo, hhi⟩ := chartGraph_bounds hD C hN k (hε_pos j) (hε_m j) hx
        have habs : |chartGraph hD C hN k (hε_pos j) (hε_m j) x - C.φ k x| ≤ ((C.L : ℝ) + 1) * ε j := by
          rw [abs_le]; constructor <;> linarith [hε_pos j, C.L.2]
        have hlt : ((C.L : ℝ) + 1) * ε j < η := by
          have := hJ j hj
          rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by positivity) (hε_pos j))] at this
          exact this
        exact lt_of_le_of_lt habs hlt
      · intro j x hx
        exact norm_fderiv_chartGraph_le hD C hN k (hε_pos j) (hε_m j) hx
      · have hnear := tendsto_fderiv_chartGraph_ae_near hD C hN k hε_pos hε_m hε_tend
          (K := 0) le_rfl
        filter_upwards [hnear, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
        exact hx (fun _ => x) (fun _ => hxB) (fun _ => by simp)
      · intro q hq
        exact tendsto_fderiv_chartGraph_Lp hD C hN k hε_pos hε_m hε_tend hq
    · -- Part (iv): Surface measure weights `ω_j`
      exact ⟨C.mWeight, C.MWeight, fun j => globalWeight hD C hN (hε_pos j) (hε_j j),
        part_iv_weights hD hBdd C hN ε hε_pos hε_j hε_tend⟩
    · -- Part (v): Outward unit normals `normD` and `normΩ`
      exact ⟨globalNormD C, fun j => globalNormΩ hD C hN (hε_pos j) (hε_m j),
        part_v_normals hD hBdd C hN ε hε_pos hε_j hε_tend⟩

end OMA.P_mo_499930

theorem OMA.solution : type_of% @OMA.S_mo_499930.main :=
  OMA.P_mo_499930.verchota_approx
