import OMAStatements.S_mo_469547

noncomputable section
namespace OMA.S_mo_469547

section
open Set MeasureTheory Filter
open scoped Topology unitInterval ENNReal

def grid (n : ℕ) (x : I) : I := node n (index n x)

theorem measurable_index (n : ℕ) : Measurable (index n)  := by
  let clip (j : ℕ) : Fin (n+1) := ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  exact (Measurable.of_discrete (f := clip)).comp (show Measurable (fun x : I =>
    ⌊((n:ℝ)+1)*(x:ℝ)⌋₊) by fun_prop)

theorem mesh_bound (n : ℕ) (x : I) : dist (grid n x) x ≤ 1 / ((n:ℝ)+1) := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  let a := ((n:ℝ)+1)*(x:ℝ)
  have ha : 0 ≤ a := mul_nonneg hp.le x.property.1
  have hle : a ≤ (n:ℝ)+1 := by simpa [a] using mul_le_mul_of_nonneg_left x.property.2 hp.le
  have lo : ((min ⌊a⌋₊ n : ℕ) : ℝ) ≤ a :=
    (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le ha)
  have hi : a ≤ ((min ⌊a⌋₊ n : ℕ) : ℝ)+1 := by
    rw [Nat.cast_min]
    rcases le_total (⌊a⌋₊:ℝ) n with h|h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h]; exact hle
  change |(((min ⌊a⌋₊ n : ℕ):ℝ)+1) / ((n:ℝ)+1) - (x:ℝ)| ≤ _
  rw [abs_le]
  constructor
  · have h : (x:ℝ) ≤ (((min ⌊a⌋₊ n : ℕ):ℝ)+1) / ((n:ℝ)+1) := by
      apply (le_div_iff₀ hp).2; simpa [a,mul_comm] using hi
    linarith [one_div_nonneg.mpr hp.le]
  · rw [sub_le_iff_le_add]
    apply (div_le_iff₀ hp).2
    field_simp
    dsimp [a] at lo ⊢
    nlinarith

end

section
open Set MeasureTheory Filter
open scoped Topology unitInterval ENNReal

def leftEnd (n : ℕ) (i : Fin (n+1)) : I :=
  ⟨(i.val:ℝ)/((n:ℝ)+1), by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      exact_mod_cast Nat.le_of_lt i.isLt⟩

theorem index_eq_floor (n : ℕ) {x : I} (hx : x ≠ 1) :
    (index n x).val = ⌊((n:ℝ)+1)*(x:ℝ)⌋₊ := by
  have hlt : (x:ℝ) < 1 := lt_of_le_of_ne x.property.2 (fun h => hx (Subtype.ext h))
  change min _ _ = _
  apply min_eq_left
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt (mul_nonneg (by positivity) x.property.1)).2
  push_cast
  nlinarith [(show 0 < (n:ℝ)+1 by positivity), mul_pos (show 0 < (n:ℝ)+1 by positivity) (sub_pos.mpr hlt)]

theorem cell_measure (n : ℕ) (i : Fin (n+1)) :
    volume ((index n) ⁻¹' {i}) = ENNReal.ofReal (1 / ((n:ℝ)+1)) := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have same : (index n ⁻¹' {i}) =ᵐ[(volume : Measure I)] Ico (leftEnd n i) (node n i) := by
    filter_upwards [volume.ae_ne (1:I)] with x hx
    change (index n x = i) = ((i.val:ℝ)/((n:ℝ)+1) ≤ (x:ℝ) ∧ (x:ℝ) < ((i.val:ℝ)+1)/((n:ℝ)+1))
    apply propext
    rw [← Fin.val_inj, index_eq_floor n hx, Nat.floor_eq_iff (mul_nonneg hp.le x.property.1),
      div_le_iff₀ hp, lt_div_iff₀ hp,mul_comm (x:ℝ)]
  rw [measure_congr same, unitInterval.volume_Ico]
  congr 1
  change ((i.val:ℝ)+1)/((n:ℝ)+1) - (i.val:ℝ)/((n:ℝ)+1) = _
  ring



instance (n : ℕ) : IsProbabilityMeasure (gridMeasure n) :=
  Measure.isProbabilityMeasure_map (measurable_index n).aemeasurable

theorem grid_singleton (n : ℕ) (i : Fin (n+1)) :
    gridMeasure n {i} = ENNReal.ofReal (1/((n:ℝ)+1)) := by
  rw [gridMeasure,Measure.map_apply (measurable_index n) (measurableSet_singleton _),cell_measure]

theorem grid_ae_all {n : ℕ} {P : Fin (n+1) → Prop} :
    (∀ᵐ i ∂gridMeasure n, P i) ↔ ∀ i, P i := by
  constructor
  · intro h i
    exact (ae_iff_of_countable.mp h) i (by rw [grid_singleton]; positivity)
  · exact Filter.Eventually.of_forall

theorem preserve_perm (n : ℕ) (e : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving e (gridMeasure n) (gridMeasure n) := by
  refine ⟨Measurable.of_discrete, Measure.ext_of_singleton fun i => ?_⟩
  have pre : e ⁻¹' {i} = {e.symm i} := by ext x; exact e.eq_symm_apply.symm
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), pre, grid_singleton, grid_singleton]

end

section
open Filter Set MeasureTheory
open scoped Topology unitInterval

theorem previous_step (n : ℕ) (i : Fin (n+1)) (hi : i ≠ 0) :
    node n (previous n i) = leftEnd n i := by
  apply Subtype.ext
  change (((i-1).val:ℝ)+1)/_ = (i.val:ℝ)/_
  have hv : i.val ≠ 0 := fun he => hi (Fin.ext (by simpa using he))
  rw [Fin.val_sub_one_of_ne_zero hi, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hv), Nat.cast_one]
  ring

theorem adjacent_dist (n : ℕ) (i : Fin (n+1)) :
    dist (leftEnd n i) (node n i) = 1/((n:ℝ)+1) := by
  change |(i.val:ℝ)/((n:ℝ)+1) - ((i.val:ℝ)+1)/((n:ℝ)+1)| = _
  rw [show (i.val:ℝ)/((n:ℝ)+1) - ((i.val:ℝ)+1)/((n:ℝ)+1) = -(1/((n:ℝ)+1)) by ring,
    abs_neg, abs_of_nonneg (by positivity)]

theorem right_limit (x : I) : Tendsto (fun n => grid n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn
  exact (mesh_bound n x).trans_lt hn

theorem left_limit {x : I} (hx : (0:ℝ) < x) :
    Tendsto (fun n => node n (previous n (index n x))) atTop (𝓝 x) := by
  have idx : ∀ᶠ n : ℕ in atTop, index n x ≠ 0 := by
    have small := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hx)
    filter_upwards [small] with n hn he
    have h := mesh_bound n x
    simp only [grid, he] at h
    rw [Subtype.dist_eq, Real.dist_eq] at h
    simp only [node, Fin.val_zero, Nat.cast_zero, zero_add, abs_le] at h
    linarith
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [idx,tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos he)]
    with n hn hs
  rw [previous_step n _ hn]
  have tri := dist_triangle (leftEnd n (index n x)) (grid n x) x
  rw [show grid n x = node n (index n x) from rfl, adjacent_dist] at tri
  have hm := mesh_bound n x
  change dist (node n (index n x)) x ≤ _ at hm
  linarith

end

section
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Positive square root of the covariance on the output space. -/
def gramRoot (S : H →L[ℂ] E) : E →L[ℂ] E := CFC.sqrt (S ∘L S.adjoint)

theorem root_selfAdjoint (S : H →L[ℂ] E) : (gramRoot S).adjoint = gramRoot S :=
  (CFC.sqrt_nonneg (S ∘L S.adjoint)).isSelfAdjoint.star_eq

theorem root_square (S : H →L[ℂ] E) : gramRoot S ∘L gramRoot S = S ∘L S.adjoint :=
  CFC.sqrt_mul_sqrt_self _ ((nonneg_iff_isPositive _).mpr (isPositive_self_comp_adjoint _))

theorem root_norm (S : H →L[ℂ] E) (x : E) : ‖gramRoot S x‖ = ‖S.adjoint x‖ := by
  rw [apply_norm_eq_sqrt_inner_adjoint_left (gramRoot S),
      apply_norm_eq_sqrt_inner_adjoint_left S.adjoint, root_selfAdjoint, root_square,
      adjoint_adjoint]

theorem continuous_root : Continuous (gramRoot (H := H) (E := E)) := by
  unfold gramRoot
  apply CFC.continuousOn_sqrt.comp_continuous
  · change Continuous (fun S : H →L[ℂ] E => S ∘L S.adjoint)
    fun_prop
  · intro S
    exact (nonneg_iff_isPositive _).mpr (isPositive_self_comp_adjoint _)

theorem dense_range_adjoint (S : H →L[ℂ] E) (hs : Function.Injective S) : DenseRange S.adjoint := by
  change Dense (S.adjoint.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← orthogonal_ker,
    LinearMap.ker_eq_bot.mpr hs, Submodule.bot_orthogonal_eq_top]

end

section
open Filter ContinuousLinearMap Set
open scoped Topology InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def initialSpace (S : H →L[ℂ] E) : Submodule ℂ H := S.adjoint.range.topologicalClosure

instance complete_initialSpace (S : H →L[ℂ] E) : CompleteSpace (initialSpace S) :=
  S.adjoint.range.isClosed_topologicalClosure.completeSpace_coe

def adjointInto (S : H →L[ℂ] E) : E →ₗ[ℂ] initialSpace S :=
  S.adjoint.toLinearMap.codRestrict _ (fun x => S.adjoint.range.le_topologicalClosure ⟨x,rfl⟩)

theorem dense_adjointInto (S : H →L[ℂ] E) : DenseRange (adjointInto S) := by
  change DenseRange (Set.inclusion (subset_closure : Set.range S.adjoint ⊆ _) ∘
    Set.rangeFactorization S.adjoint)
  exact ((denseRange_inclusion_iff subset_closure).2 Set.Subset.rfl).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

def isoOnRange (S : H →L[ℂ] E) : initialSpace S →L[ℂ] E :=
  (gramRoot S).toLinearMap.extendOfNorm (adjointInto S)

theorem iso_agrees (S : H →L[ℂ] E) (x : E) :
    isoOnRange S (adjointInto S x) = gramRoot S x := by
  refine LinearMap.extendOfNorm_eq (dense_adjointInto S) ⟨1, ?_⟩ x
  intro z
  change ‖gramRoot S z‖ ≤ 1 * ‖S.adjoint z‖
  rw [root_norm, one_mul]

theorem iso_norm_le (S : H →L[ℂ] E) : ‖isoOnRange S‖ ≤ 1 := by
  apply LinearMap.opNorm_extendOfNorm_le (dense_adjointInto S) zero_le_one
  intro x
  change ‖gramRoot S x‖ ≤ 1 * ‖S.adjoint x‖
  rw [root_norm, one_mul]

/-- Canonical polar factor on the input Hilbert space. Its output is the minimum-norm
solution of the square-root equation. -/
def polar (S : H →L[ℂ] E) : H →L[ℂ] E :=
  isoOnRange S ∘L (initialSpace S).orthogonalProjectionOnto

theorem polar_bound (S : H →L[ℂ] E) : ‖polar S‖ ≤ 1 := by
  calc
    _ ≤ ‖isoOnRange S‖ * ‖(initialSpace S).orthogonalProjectionOnto‖ := opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (iso_norm_le S) (initialSpace S).orthogonalProjectionOnto_norm_le
      (norm_nonneg (initialSpace S).orthogonalProjectionOnto) zero_le_one
    _ = _ := one_mul _


theorem polar_adjoint (S : H →L[ℂ] E) (x : E) : polar S (S.adjoint x) = gramRoot S x := by
  change isoOnRange S ((initialSpace S).orthogonalProjectionOnto ((adjointInto S x : initialSpace S) : H)) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, iso_agrees]

theorem root_polar (S : H →L[ℂ] E) (h : H) : gramRoot S (polar S h) = S h := by
  have restrict (y : initialSpace S) : gramRoot S (isoOnRange S y) = S y := by
    exact (dense_adjointInto S).induction_on y
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun x => by
        rw [iso_agrees]
        exact congrArg (fun T : E →L[ℂ] E => T x) (root_square S))
  have null := (initialSpace S).sub_starProjection_mem_orthogonal h
  change h - (initialSpace S).starProjection h ∈ S.adjoint.range.topologicalClosureᗮ at null
  rw [Submodule.orthogonal_closure, orthogonal_range, adjoint_adjoint] at null
  change S (h - (initialSpace S).starProjection h) = 0 at null
  rw [map_sub, sub_eq_zero] at null
  exact (restrict _).trans null.symm

theorem polar_in_closure (S : H →L[ℂ] E) (h : H) :
    polar S h ∈ (gramRoot S).range.topologicalClosure := by
  have hh (y : initialSpace S) : isoOnRange S y ∈ (gramRoot S).range.topologicalClosure :=
    (dense_adjointInto S).induction_on y
      ((gramRoot S).range.isClosed_topologicalClosure.preimage (isoOnRange S).continuous)
      (fun x => by rw [iso_agrees]; exact (gramRoot S).range.le_topologicalClosure ⟨x,rfl⟩)
  exact hh _

end

section
open Filter
open scoped Topology

/-- Convergence of polar factors in the strong operator topology. For grid sampling the
positive factors act on the common reproducing-kernel Hilbert space. -/
theorem dense_convergence {G H E : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ℕ → G →L[ℂ] E) (B : ℕ → G →L[ℂ] H) (U : ℕ → H →L[ℂ] E)
    (a : G →L[ℂ] E) (b : G →L[ℂ] H) (u : H →L[ℂ] E)
    (hu : ‖u‖ ≤ 1) (hun : ∀ n, ‖U n‖ ≤ 1)
    (hpolar : ∀ n y, U n (B n y) = A n y) (hlim : ∀ y, u (b y) = a y)
    (ha : ∀ y, Tendsto (fun n => A n y) atTop (𝓝 (a y)))
    (hb : ∀ y, Tendsto (fun n => B n y) atTop (𝓝 (b y))) :
    ∀ x ∈ closure (Set.range b), Tendsto (fun n => U n x) atTop (𝓝 (u x)) := by
  have contract {T : H →L[ℂ] E} (hT : ‖T‖ ≤ 1) (x y : H) : dist (T x) (T y) ≤ dist x y := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (T.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg (x-y)))
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_, ⟨y,rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hx (ε/5) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (ha y) (ε/5) (by positivity),
    Metric.tendsto_nhds.mp (hb y) (ε/5) (by positivity)] with n hA hB
  have h1 := contract (hun n) x (b y)
  have h2 := contract (hun n) (b y) (B n y)
  have h3 := contract hu (b y) x
  rw [dist_comm (b y) (B n y)] at h2
  rw [dist_comm (b y) x] at h3
  have ht := dist_triangle (U n x) (U n (b y)) (u x)
  have ht' := dist_triangle (U n (b y)) (U n (B n y)) (u x)
  have ht'' := dist_triangle (U n (B n y)) (u (b y)) (u x)
  rw [hpolar, hlim] at ht''
  rw [hpolar] at ht' h2
  rw [hlim] at h3
  linarith

end

section
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem liftDomain (S : H →L[ℂ] E) (y : E) : S ((polar S).adjoint y) = gramRoot S y := by
  have he : polar S ∘L S.adjoint = gramRoot S := by ext x; exact polar_adjoint S x
  have h := congrArg ContinuousLinearMap.adjoint he
  rw [adjoint_comp, adjoint_adjoint, root_selfAdjoint] at h
  exact congrArg (fun T : E →L[ℂ] E => T y) h

theorem unique_inverse (S : H →L[ℂ] E) {y z : E}
    (hy : y ∈ (gramRoot S).range.topologicalClosure)
    (hz : z ∈ (gramRoot S).range.topologicalClosure)
    (he : gramRoot S y = gramRoot S z) : y = z := by
  have hker : y-z ∈ (gramRoot S).ker := by change gramRoot S (y-z) = 0; rw [map_sub, he, sub_self]
  have horth : y-z ∈ (gramRoot S).range.topologicalClosureᗮ := by
    rwa [Submodule.orthogonal_closure, orthogonal_range, root_selfAdjoint]
  have both := Submodule.inner_right_of_mem_orthogonal
    ((gramRoot S).range.topologicalClosure.sub_mem hy hz) horth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp both)

theorem polar_strong {S : H →L[ℂ] E} {T : ℕ → H →L[ℂ] E}
    (ht : Tendsto T atTop (𝓝 S)) (h : H) (hh : h ∈ initialSpace S) :
    Tendsto (fun n => polar (T n) h) atTop (𝓝 (polar S h)) := by
  apply dense_convergence (fun n => gramRoot (T n)) (fun n => (T n).adjoint)
    (fun n => polar (T n)) (gramRoot S) S.adjoint (polar S) (polar_bound S)
    (fun n => polar_bound (T n)) (fun n => polar_adjoint (T n)) (polar_adjoint S)
  · intro x
    exact (ContinuousLinearMap.apply ℂ E x).continuous.continuousAt.tendsto.comp
      (continuous_root.continuousAt.tendsto.comp ht)
  · intro x
    exact (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.tendsto.comp
      (ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp ht)
  · exact hh

end

section
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem root_embed (J : F →ₗᵢ[ℂ] E) (S : H →L[ℂ] F) :
    gramRoot (J.toContinuousLinearMap ∘L S) =
      J.toContinuousLinearMap ∘L gramRoot S ∘L J.toContinuousLinearMap.adjoint := by
  let j := J.toContinuousLinearMap
  change CFC.sqrt _ = j ∘L gramRoot S ∘L j.adjoint
  apply CFC.sqrt_unique
  · ext x
    change j (gramRoot S (j.adjoint (j (gramRoot S (j.adjoint x))))) =
      j (S ((j ∘L S).adjoint x))
    have hj (v : F) : j.adjoint (j v) = v := congrArg (fun T : F →L[ℂ] F => T v) J.adjoint_comp_self
    rw [hj, adjoint_comp]
    exact congrArg j (congrArg (fun T : F →L[ℂ] F => T (j.adjoint x)) (root_square S))
  · apply (nonneg_iff_isPositive _).mpr
    have hp : (gramRoot S).IsPositive := (nonneg_iff_isPositive (gramRoot S)).mp (CFC.sqrt_nonneg (S ∘L S.adjoint))
    exact hp.conj_adjoint j

theorem polar_embed (J : F →ₗᵢ[ℂ] E) (S : H →L[ℂ] F) (h : H) :
    polar (J.toContinuousLinearMap ∘L S) h = J (polar S h) := by
  let j := J.toContinuousLinearMap
  have hj (v : F) : J.toContinuousLinearMap.adjoint (J v) = v := congrArg (fun T : F →L[ℂ] F => T v) J.adjoint_comp_self
  apply unique_inverse (j ∘L S) (polar_in_closure _ _)
  · have closedSet : IsClosed {v : F | j v ∈ (gramRoot (j ∘L S)).range.topologicalClosure} :=
      (gramRoot (j ∘L S)).range.isClosed_topologicalClosure.preimage j.continuous
    apply closure_minimal _ closedSet (polar_in_closure S h)
    rintro v ⟨x, rfl⟩
    apply (gramRoot (j ∘L S)).range.le_topologicalClosure
    refine ⟨j x, ?_⟩
    rw [show j = J.toContinuousLinearMap from rfl, root_embed]
    simp [j, hj]
  · rw [root_polar, show j = J.toContinuousLinearMap from rfl, root_embed]
    simp [root_polar, hj]

end

section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem flippedBound (h : H) : ‖innerSLFlip ℂ h‖ ≤ ‖h‖ :=
  (innerSLFlip ℂ h).opNorm_le_bound (norm_nonneg _) fun y => by
    simpa [mul_comm] using norm_inner_le_norm y h (𝕜 := ℂ)

private def evaluationLinear (k : Lp H 2 μ) : H →ₗ[ℂ] Lp ℂ 2 μ where
  toFun h := (innerSLFlip ℂ h).compLp k
  map_add' h g := by rw [map_add, add_compLp]
  map_smul' c h := by rw [map_smul, smul_compLp]; rfl

/-- Synthesis of the continuous or discretely sampled output function
from its Hilbert-space coefficient vector. -/
def evaluation (k : Lp H 2 μ) : H →L[ℂ] Lp ℂ 2 μ :=
  (evaluationLinear k).mkContinuous ‖k‖ fun h => by
    calc
      _ ≤ ‖innerSLFlip ℂ h‖ * ‖k‖ := norm_compLp_le _ _
      _ ≤ ‖h‖ * ‖k‖ := mul_le_mul_of_nonneg_right (flippedBound h) (norm_nonneg _)
      _ = _ := mul_comm _ _

theorem evaluation_ae (k : Lp H 2 μ) (h : H) :
    ⇑(evaluation k h) =ᵐ[μ] (fun x => inner ℂ (k x) h) :=
  (innerSLFlip ℂ h).coeFn_compLp k

theorem evaluation_lipschitz (k l : Lp H 2 μ) :
    ‖evaluation k - evaluation l‖ ≤ ‖k-l‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro h
  change ‖(innerSLFlip ℂ h).compLp k - (innerSLFlip ℂ h).compLp l‖ ≤ _
  let L := (innerSLFlip ℂ h).compLpₗ 2 μ
  change ‖L k - L l‖ ≤ _
  rw [← map_sub]
  calc
    _ ≤ ‖innerSLFlip ℂ h‖ * ‖k-l‖ := norm_compLp_le _ _
    _ ≤ ‖h‖ * ‖k-l‖ := mul_le_mul_of_nonneg_right (flippedBound h) (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem continuous_evaluation : Continuous (evaluation (H:=H) (μ:=μ)) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [dist_eq_norm] using evaluation_lipschitz x y

end

section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator generated by a feature field is exactly the integral operator
with the Gram kernel. Applies equally to counting and Lebesgue measure. -/
theorem gramIntegral (k : Lp H 2 μ) (f : Lp ℂ 2 μ) :
    ⇑((evaluation k) ((evaluation k).adjoint f)) =ᵐ[μ] fun x =>
      ∫ t, inner ℂ (k x) (k t) * f t ∂μ := by
  filter_upwards [evaluation_ae k ((evaluation k).adjoint f)] with x hx
  rw [hx, (evaluation k).adjoint_inner_right, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [evaluation_ae k (k x)] with t ht
  rw [ht]
  simp [RCLike.inner_apply, inner_conj_symm, mul_comm]

end

section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem squaredLp (u : Lp H 2 μ) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) u u)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq (𝕜:=ℂ) (u x)

theorem field_limit (v : ℕ → X → H) (k : X → H)
    (hv : ∀ n, MemLp (v n) 2 μ) (hk : MemLp k 2 μ)
    (C : ℝ) (hb : ∀ n x, ‖v n x - k x‖ ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (k x))) :
    Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hk.toLp k)) := by
  let Q (n : ℕ) := (hv n).toLp (v n) - hk.toLp k
  have qeq (n : ℕ) : ‖Q n‖ ^ 2 = ∫ x, ‖v n x - k x‖ ^ 2 ∂μ := by
    rw [squaredLp]; apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hv n).toLp _) (hk.toLp _), (hv n).coeFn_toLp,
      hk.coeFn_toLp] with x h1 h2 h3
    simp only [Q, h1,h2,h3, Pi.sub_apply]
  have tend : Tendsto (fun n => ‖Q n‖^2) atTop (𝓝 0) := by
    simp_rw [qeq]
    convert tendsto_integral_of_dominated_convergence (μ:=μ)
      (F:=fun n x => ‖v n x - k x‖^2) (f:=fun _ => (0:ℝ))
      (fun _ => C^2) (fun n => (((hv n).1.sub hk.1).norm.pow 2))
      (integrable_const _) (fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb n x) _) (hl.mono fun x hx => by
        simpa using ((hx.sub (tendsto_const_nhds (x := k x))).norm.pow 2)) using 1
    simp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Q,Real.sqrt_sq (norm_nonneg _)] using tend.sqrt

end

section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace unitInterval ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]




omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem field_mem (k : C(I,H)) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a : X → I} (ha : Measurable a) :
    MemLp (fun x => k (a x)) 2 μ :=
  MemLp.of_bound (k.continuous.stronglyMeasurable.comp_measurable ha).aestronglyMeasurable
    ‖k‖ (Eventually.of_forall fun x => k.norm_coe_le_norm (a x))

def continuum (k : C(I,H)) : H →L[ℂ] Output :=
  evaluation ((field_mem k measurable_id).toLp (fun x : I => k x))

def samples (k : C(I,H)) (n : ℕ) : H →L[ℂ] GridOutput n :=
  evaluation ((field_mem k (μ:=gridMeasure n) (a:=node n) Measurable.of_discrete).toLp _)

theorem continuum_ae (k : C(I,H)) (h : H) :
    ⇑(continuum k h) =ᵐ[volume] (fun x => inner ℂ (k x) h) := by
  filter_upwards [evaluation_ae _ h, (field_mem k (μ:=volume) measurable_id).coeFn_toLp] with x hx hk
  exact hx.trans (congrArg (fun v => inner ℂ v h) hk)

theorem samples_at (k : C(I,H)) (n : ℕ) (h : H) (i : Fin (n+1)) :
    samples k n h i = inner ℂ (k (node n i)) h := by
  let hk := field_mem k (μ:=gridMeasure n) (a:=node n) Measurable.of_discrete
  exact (grid_ae_all.mp (evaluation_ae (hk.toLp _) h) i).trans
    (congrArg (fun v => inner ℂ v h) (grid_ae_all.mp hk.coeFn_toLp i))

theorem samples_matrix (k : C(I,H)) (n : ℕ) (v : GridOutput n) (i : Fin (n+1)) :
    samples k n ((samples k n).adjoint v) i =
      (1 / ((n:ℝ)+1)) • ∑ j, inner ℂ (k (node n i)) (k (node n j)) * v j := by
  let hk := field_mem k (μ:=gridMeasure n) (a:=node n) Measurable.of_discrete
  refine (grid_ae_all.mp (gramIntegral (hk.toLp _) v) i).trans ?_
  dsimp only
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [measureReal_def, grid_singleton, ENNReal.toReal_ofReal (by positivity),
    grid_ae_all.mp hk.coeFn_toLp i,grid_ae_all.mp hk.coeFn_toLp j]

theorem continuum_integral (k : C(I,H)) (v : Output) :
    ⇑(continuum k ((continuum k).adjoint v)) =ᵐ[volume] fun x =>
      ∫ t : I, inner ℂ (k x) (k t) * v t := by
  let hk := field_mem k (μ:=(volume:Measure I)) measurable_id
  filter_upwards [gramIntegral (hk.toLp _) v, hk.coeFn_toLp] with x h hx
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [hk.coeFn_toLp] with t ht
  rw [hx,ht]; rfl

def readGrid {n : ℕ} {p : I → Fin (n+1)}
    (hm : MeasurePreserving p volume (gridMeasure n)) : GridOutput n →ₗᵢ[ℂ] Output :=
  Lp.compMeasurePreservingₗᵢ ℂ p hm

theorem sampled_limit (k : C(I,H)) (p : ∀ n, I → Fin (n+1))
    (hm : ∀ n, MeasurePreserving (p n) volume (gridMeasure n))
    (hl : ∀ᵐ x ∂(volume : Measure I), Tendsto (fun n => node n (p n x)) atTop (𝓝 x)) :
    Tendsto (fun n => (readGrid (hm n)).toContinuousLinearMap ∘L samples k n)
      atTop (𝓝 (continuum k)) := by
  let a (n : ℕ) := node n ∘ p n
  let hv (n : ℕ) := field_mem k (μ:=(volume:Measure I))
    (a:=a n) (Measurable.of_discrete.comp (hm n).measurable)
  let hk := field_mem k (μ:=(volume:Measure I)) measurable_id
  have eq (n : ℕ) : (readGrid (hm n)).toContinuousLinearMap ∘L samples k n =
      evaluation ((hv n).toLp _) := by
    ext h : 1
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (samples k n h) (hm n),
      evaluation_ae ((hv n).toLp _) h, (hv n).coeFn_toLp] with x hi he ht
    exact hi.trans ((samples_at k n h (p n x)).trans ((congrArg (fun v => inner ℂ v h) ht).symm.trans he.symm))
  simp_rw [eq]
  apply continuous_evaluation.continuousAt.tendsto.comp
  apply field_limit (fun n x => k (a n x)) (fun x => k x) hv hk (2*‖k‖)
  · intro n x
    exact (norm_sub_le ..).trans (by linarith [k.norm_coe_le_norm (a n x), k.norm_coe_le_norm x])
  · exact hl.mono fun x hx => k.continuous.continuousAt.tendsto.comp hx

end

section
open Filter MeasureTheory
open scoped Topology unitInterval

theorem leftWeight_meas (n : ℕ) : Measurable (leftWeight n) := by
  apply Measurable.ite ((measurable_index n) (measurableSet_singleton 0)) measurable_const
  have h : Measurable (fun x => ((index n x).val : ℝ)) :=
    (Measurable.of_discrete (f:=fun i : Fin (n+1) => (i.val:ℝ))).comp (measurable_index n)
  exact (h.add_const 1).sub (measurable_const.mul continuous_subtype_val.measurable)

theorem leftWeight_bounds (n : ℕ) (x : I) : leftWeight n x ∈ Set.Icc (0:ℝ) 1 := by
  unfold leftWeight
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · let a := ((n:ℝ)+1)*(x:ℝ)
    have hp : 0 ≤ (n:ℝ)+1 := by positivity
    have ha : 0 ≤ a := mul_nonneg hp x.property.1
    have hmax : a ≤ (n:ℝ)+1 := by simpa [a] using mul_le_mul_of_nonneg_left x.property.2 hp
    change 0 ≤ ((min ⌊a⌋₊ n : ℕ):ℝ)+1-a ∧ ((min ⌊a⌋₊ n : ℕ):ℝ)+1-a ≤ 1
    rw [Nat.cast_min]
    constructor
    · rcases le_total (⌊a⌋₊:ℝ) n with h|h
      · rw [min_eq_left h]; linarith [Nat.lt_floor_add_one a]
      · rw [min_eq_right h]; linarith
    · linarith [min_le_left (⌊a⌋₊:ℝ) n, Nat.floor_le ha]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
private theorem weight_mem {w : X → ℝ} (hw : Measurable w) (hb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (u : Lp ℂ 2 μ) : MemLp (fun x => w x • u x) 2 μ := by
  apply (Lp.memLp u).of_le (hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
  exact Eventually.of_forall fun x => by
    change ‖w x • u x‖ ≤ ‖u x‖
    rw [norm_smul,Real.norm_of_nonneg (hb x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x).2

private def weighted {w : X → ℝ} (hw : Measurable w) (hb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (u : Lp ℂ 2 μ) : Lp ℂ 2 μ := (weight_mem hw hb u).toLp _

private theorem weight_norm {w : X → ℝ} (hw : Measurable w) (hb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (u : Lp ℂ 2 μ) : ‖weighted hw hb u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(weight_mem hw hb u).coeFn_toLp] with x he
  change ‖(weight_mem hw hb u).toLp _ x‖ ≤ _
  rw [he, norm_smul, Real.norm_of_nonneg (hb x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x).2

private theorem complement_bound {w : X → ℝ} (hb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (x : X) :
    1-w x ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (hb x).2,sub_le_self _ (hb x).1⟩

def blend {w : X → ℝ} (hw : Measurable w) (hb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (u v : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  weighted hw hb u + weighted (measurable_const.sub hw) (complement_bound hb) v

theorem blend_ae {w : X → ℝ} (hw : Measurable w) (hb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (u v : Lp ℂ 2 μ) : ⇑(blend hw hb u v) =ᵐ[μ] fun x => w x • u x + (1-w x) • v x := by
  exact (Lp.coeFn_add _ _).trans (((weight_mem hw hb u).coeFn_toLp).add
    ((weight_mem (measurable_const.sub hw) (complement_bound hb) v).coeFn_toLp))

theorem blend_limit {w : ℕ → X → ℝ} (hw : ∀ n, Measurable (w n))
    (hb : ∀ n x, w n x ∈ Set.Icc (0:ℝ) 1)
    {u v : ℕ → Lp ℂ 2 μ} {y : Lp ℂ 2 μ}
    (hu : Tendsto u atTop (𝓝 y)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => blend (hw n) (hb n) (u n) (v n)) atTop (𝓝 y) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (g:=fun n => ‖u n-y‖+‖v n-y‖)
  · intro n
    have e : blend (hw n) (hb n) (u n) (v n) - y = blend (hw n) (hb n) (u n-y) (v n-y) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (blend (hw n) (hb n) (u n) (v n)) y,
        blend_ae (hw n) (hb n) (u n) (v n),blend_ae (hw n) (hb n) (u n-y) (v n-y),
        Lp.coeFn_sub (u n) y,Lp.coeFn_sub (v n) y] with x h1 h2 h3 h4 h5
      simp only [Pi.sub_apply] at *
      rw [h1,h2,h3,h4,h5]
      simp only [smul_sub,sub_smul,one_smul]
      abel
    rw [e]
    apply (norm_add_le ..).trans
    exact add_le_add (weight_norm _ _ _) (weight_norm _ _ _)
  · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hv)

end

section
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace unitInterval

/-- The scalar kernel written as multiplication operators on the scalar Hilbert space. -/
def kernelMatrix (K : I → I → ℂ) : Matrix I I (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun x y => toSpanSingleton ℂ (K x y)

theorem feature_exists (K : I → I → ℂ) (hc : Continuous (Function.uncurry K))
    (hp : (kernelMatrix K).PosSemidef) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (k : C(I,H)), ∀ x y, inner ℂ (k x) (k y) = K x y := by
  let : Fact (kernelMatrix K).PosSemidef := ⟨hp⟩
  let H := RKHS.OfKernel (kernelMatrix K)
  let a (x : I) : H := RKHS.kerFun H x (1:ℂ)
  have he (x y : I) : inner ℂ (a x) (a y) = K x y := by
    change inner ℂ (RKHS.kerFun H x 1) (RKHS.kerFun H y 1) = _
    rw [RKHS.kerFun_inner,RKHS.kerFun_apply,RKHS.OfKernel.kernel_ofKernel]
    simp [kernelMatrix,RCLike.inner_apply]
  have hn (x : I) : ‖a x‖^2 = (K x x).re := by
    rw [← he, ← inner_self_eq_norm_sq (𝕜:=ℂ)]
    rfl
  have ac : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h1 := (hc.comp (continuous_id.prodMk continuous_id)).continuousAt (x:=x)
    have h2 := (hc.comp (continuous_id.prodMk (continuous_const (y:=x)))).continuousAt (x:=x)
    have t1 : Tendsto (fun t => (K t t).re) (𝓝 x) (𝓝 (K x x).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp h1
    have t2 : Tendsto (fun t => (K t x).re) (𝓝 x) (𝓝 (K x x).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp h2
    have sq : Tendsto (fun t => ‖a t - a x‖^2) (𝓝 x) (𝓝 0) := by
      simp_rw [norm_sub_sq (𝕜:=ℂ), hn, he]
      change Tendsto (fun t => (K t t).re - 2*(K t x).re + (K x x).re) _ _
      simpa only [show (K x x).re - 2*(K x x).re + (K x x).re = 0 by ring] using
        (t1.sub (t2.const_mul 2)).add_const (K x x).re
    have same : (fun t => Real.sqrt (‖a t - a x‖^2)) = (fun t => ‖a t - a x‖) :=
      funext fun t => Real.sqrt_sq (norm_nonneg _)
    simpa only [same,Real.sqrt_zero] using sq.sqrt
  exact ⟨H,inferInstance,inferInstance,inferInstance,⟨a,ac⟩,he⟩

end

section
open ContinuousLinearMap
open scoped Topology unitInterval ComplexOrder InnerProductSpace ComplexConjugate

theorem scalar_positive (K : I → I → ℂ) (hp : (Matrix.of K).PosSemidef) :
    (kernelMatrix K).PosSemidef := by
  have herm (x y : I) : conj (K y x) = K x y := hp.isHermitian.apply x y
  apply (RKHS.posSemidef_tfae.out 0 2).mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro x y
    change (toSpanSingleton ℂ (K y x)).adjoint = toSpanSingleton ℂ (K x y)
    rw [adjoint_toSpanSingleton]
    ext z
    simp [RCLike.inner_apply,herm,mul_comm]
  · intro v
    have eq (x x' : I) (w w' : ℂ) :
        inner ℂ (kernelMatrix K x' x w) w' = star w * K x x' * w' := by
      simp [kernelMatrix,RCLike.inner_apply,herm,mul_comm,mul_left_comm,mul_assoc]
    simp_rw [eq]
    exact (hp.2 v).1

end

section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology unitInterval ENNReal ComplexConjugate InnerProductSpace

def cell (n : ℕ) (x : I) := index n ⁻¹' {index n x}

theorem cell_meas (n : ℕ) (x : I) : MeasurableSet (cell n x) :=
  measurable_index n (measurableSet_singleton _)

theorem cell_mass (n : ℕ) (x : I) : volume.real (cell n x) = 1/((n:ℝ)+1) := by
  rw [measureReal_def,cell,cell_measure,ENNReal.toReal_ofReal (by positivity)]

theorem cell_dist (n : ℕ) {x t : I} (ht : t ∈ cell n x) : dist t x ≤ 2/((n:ℝ)+1) := by
  have same : grid n t = grid n x := congrArg (node n) (show index n t = index n x from ht)
  have a := mesh_bound n t
  rw [same,dist_comm] at a
  calc
    _ ≤ dist t (grid n x) + dist (grid n x) x := dist_triangle ..
    _ ≤ 1/((n:ℝ)+1) + 1/((n:ℝ)+1) := add_le_add a (mesh_bound n x)
    _ = _ := by ring

def avg (n : ℕ) (x : I) (v : I → ℂ) : ℂ := ((n:ℝ)+1) • ∫ t in cell n x, v t

theorem avg_const (n : ℕ) (x : I) (z : ℂ) : avg n x (fun _ => z) = z := by
  rw [avg,setIntegral_const,cell_mass,smul_smul,mul_one_div_cancel (by positivity),one_smul]

theorem avg_close (n : ℕ) (x : I) {v : I → ℂ} (hv : Integrable v) (z : ℂ) (C : ℝ)
    (hb : ∀ᵐ t ∂(volume : Measure I), t ∈ cell n x → ‖v t - z‖ ≤ C) :
    ‖avg n x v - z‖ ≤ C := by
  rw [← avg_const n x z]
  unfold avg
  rw [← smul_sub,← integral_sub hv.integrableOn (integrable_const _),norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  calc
    _ ≤ ((n:ℝ)+1) * (C * volume.real (cell n x)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top _ _) hb
    _ = C := by rw [cell_mass]; field_simp

def probe (n : ℕ) (x : I) : Output :=
  indicatorConstLp 2 (cell_meas n x) (measure_ne_top volume _) (n+1 : ℂ)

theorem probe_int (n : ℕ) (x : I) (v : I → ℂ) :
    (∫ t, v t * probe n x t) = avg n x v := by
  have he : (fun t => v t * probe n x t) =ᵐ[volume]
      (cell n x).indicator (fun t => v t * ((n:ℂ)+1)) := by
    filter_upwards [(show ⇑(probe n x) =ᵐ[volume] (cell n x).indicator (fun _ => (n+1:ℂ))
      from indicatorConstLp_coeFn)] with t ht
    by_cases h : t ∈ cell n x <;> simp [ht,h]
  rw [integral_congr_ae he,integral_indicator (cell_meas n x),integral_mul_const,avg]
  simp [Complex.real_smul, mul_comm]

theorem probe_inner (n : ℕ) (x : I) (v : Output) : inner ℂ (probe n x) v = avg n x v := by
  rw [L2.inner_def,← probe_int]
  apply integral_congr_ae
  filter_upwards [(show ⇑(probe n x) =ᵐ[volume] (cell n x).indicator (fun _ => (n+1:ℂ))
    from indicatorConstLp_coeFn)] with t ht
  by_cases h : t ∈ cell n x <;> simp [RCLike.inner_apply,ht,h,mul_comm]

theorem pair_limit (K : I → I → ℂ) (hc : Continuous (Function.uncurry K))
    (A : Output →L[ℂ] Output) (hA : ∀ v : Output, ⇑(A v) =ᵐ[volume] fun x => ∫ t : I, K x t * v t)
    (x y : I) : Tendsto (fun n => inner ℂ (probe n x) (A (probe n y))) atTop (𝓝 (K x y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=(x,y))) (ε/2) (half_pos hε)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hd)] with n hn
  rw [dist_eq_norm,probe_inner]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply avg_close n x ((Lp.memLp (A (probe n y))).integrable (by norm_num))
  filter_upwards [hA (probe n y)] with s hs hxs
  rw [hs,probe_int]
  have cont : Continuous (K s) := hc.comp (continuous_const.prodMk continuous_id)
  apply avg_close n y ((field_mem (⟨K s,cont⟩ : C(I,ℂ)) (μ:=(volume:Measure I)) measurable_id).integrable (by norm_num))
  apply Eventually.of_forall
  intro t hyt
  change ‖K s t - K x y‖ ≤ _
  rw [← dist_eq_norm]
  apply (hδ (x:=(s,t)) ?_).le
  rw [Prod.dist_eq,max_lt_iff]
  have lt : 2/((n:ℝ)+1) < δ := by
    rw [show 2/((n:ℝ)+1) = 1/((n:ℝ)+1) + 1/((n:ℝ)+1) by ring]; linarith
  exact ⟨(cell_dist n hxs).trans_lt lt,(cell_dist n hyt).trans_lt lt⟩

end

section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace unitInterval ComplexOrder ComplexConjugate

theorem integral_positive (K : I → I → ℂ) (hc : Continuous (Function.uncurry K))
    (A : Output →L[ℂ] Output) (ha : A.IsPositive)
    (hA : ∀ v : Output, ⇑(A v) =ᵐ[volume] fun x => ∫ t : I, K x t * v t) :
    (Matrix.of K).PosSemidef := by
  let b (n : ℕ) (x y : I) := inner ℂ (probe n x) (A (probe n y))
  have lim (x y : I) : Tendsto (fun n => b n x y) atTop (𝓝 (K x y)) := pair_limit K hc A hA x y
  constructor
  · apply Matrix.IsHermitian.ext
    intro x y
    have symm (n : ℕ) : star (b n y x) = b n x y := by
      change conj (inner ℂ (probe n y) (A (probe n x))) = _
      rw [inner_conj_symm]
      exact ha.isSymmetric _ _
    exact tendsto_nhds_unique ((lim y x).star.congr symm) (lim x y)
  · intro v
    let q (n : ℕ) := v.sum (fun x c => v.sum (fun y d => star c * b n x y * d))
    have pos (n : ℕ) : 0 ≤ q n := by
      let z := v.sum (fun i c => c • probe n i)
      have hn := ha.inner_nonneg_right z
      have e : inner ℂ z (A z) = q n := by
        simp only [z,q,Finsupp.sum,map_sum,sum_inner,inner_sum,map_smul,inner_smul_left,
          inner_smul_right,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        change v y * (conj (v x) * b n x y) = conj (v x) * b n x y * v y
        ring
      exact e ▸ hn
    suffices hv : Tendsto q atTop (𝓝 (v.sum fun x c => v.sum fun y d => star c * K x y * d)) from
      le_of_tendsto_of_tendsto tendsto_const_nhds hv (Eventually.of_forall pos)
    unfold q Finsupp.sum
    apply tendsto_finsetSum
    intro x _
    apply tendsto_finsetSum
    intro y _
    exact (tendsto_const_nhds.mul (lim x y)).mul_const _

end

section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace unitInterval

theorem convergence (K : I → I → ℂ) (hc : Continuous (Function.uncurry K))
    (hp : (kernelMatrix K).PosSemidef) :
    ∃ (A : Output →L[ℂ] Output) (B : ∀ n, GridOutput n →L[ℂ] GridOutput n),
      (∀ v : Output, ⇑(A v) =ᵐ[volume] fun x => ∫ t : I, K x t * v t) ∧
      (∀ n (v : GridOutput n) i, B n v i =
        (1/((n:ℝ)+1)) • ∑ j, K (node n i) (node n j) * v j) ∧
      ∀ y : Output, y ∈ (opRoot A).range.topologicalClosure →
        ∃ (f : C(I,ℂ)) (u : ∀ n, GridOutput n) (g : ℕ → Output),
          (⇑(opRoot A y) =ᵐ[volume] ⇑f) ∧
          (∀ n i, opRoot (B n) (u n) i = f (node n i)) ∧
          (∀ n, u n ∈ (opRoot (B n)).range.topologicalClosure) ∧
          (∀ n, ⇑(g n) =ᵐ[volume] fun x =>
            leftWeight n x • u n (previous n (index n x)) +
            (1-leftWeight n x) • u n (index n x)) ∧
          Tendsto g atTop (𝓝 y) := by
  obtain ⟨H,ng,ip,compl,k,hk⟩ := feature_exists K hc hp
  let S := continuum k
  let F := samples k
  refine ⟨S ∘L S.adjoint,fun n => F n ∘L (F n).adjoint,?_,?_,?_⟩
  · intro v
    simpa only [S,comp_apply, ← hk] using continuum_integral k v
  · intro n v i
    simpa only [F,comp_apply, ← hk] using samples_matrix k n v i
  intro y hy
  let h := (polar S).adjoint y
  have lift : S h = gramRoot S y := liftDomain S y
  have py : polar S h = y :=
    unique_inverse S (polar_in_closure S h) hy ((root_polar S h).trans lift)
  have mem : h ∈ initialSpace S := by
    dsimp [h,polar]
    rw [adjoint_comp,Submodule.adjoint_orthogonalProjectionOnto]
    exact ((isoOnRange S).adjoint y).property
  let u (n : ℕ) := polar (F n) h
  have mR (n : ℕ) : MeasurePreserving (index n) volume (gridMeasure n) := ⟨measurable_index n,rfl⟩
  have mL (n : ℕ) : MeasurePreserving (previous n ∘ index n) volume (gridMeasure n) :=
    (preserve_perm n (previous n)).comp (mR n)
  have tend (p : ∀ n, I → Fin (n+1)) (hm : ∀ n, MeasurePreserving (p n) volume (gridMeasure n))
      (hl : ∀ᵐ x ∂(volume : Measure I), Tendsto (fun n => node n (p n x)) atTop (𝓝 x)) :
      Tendsto (fun n => readGrid (hm n) (u n)) atTop (𝓝 y) := by
    have a := polar_strong (sampled_limit k p hm hl) h mem
    rw [← py]
    simpa only [polar_embed] using a
  have r := tend index mR (Eventually.of_forall right_limit)
  have l := tend (fun n => previous n ∘ index n) mL (by
    filter_upwards [volume.ae_ne (0:I)] with x hx
    exact left_limit (lt_of_le_of_ne x.property.1 fun he => hx (Subtype.ext he.symm)))
  let g (n : ℕ) := blend (leftWeight_meas n) (leftWeight_bounds n)
    (readGrid (mL n) (u n)) (readGrid (mR n) (u n))
  refine ⟨⟨fun x => inner ℂ (k x) h, k.continuous.inner continuous_const⟩, u,g,?_,?_,?_,?_,
    blend_limit leftWeight_meas leftWeight_bounds l r⟩
  · change ⇑(gramRoot S y) =ᵐ[volume] _
    rw [← lift]; exact continuum_ae k h
  · intro n i
    exact (congrArg (fun v : GridOutput n => v i) (root_polar (F n) h)).trans (samples_at k n h i)
  · exact fun n => polar_in_closure (F n) h
  · intro n
    filter_upwards [blend_ae (leftWeight_meas n) (leftWeight_bounds n)
        (readGrid (mL n) (u n)) (readGrid (mR n) (u n)),
      Lp.coeFn_compMeasurePreserving (u n) (mL n), Lp.coeFn_compMeasurePreserving (u n) (mR n)]
      with x hg hl hr
    exact hg.trans (congrArg₂ (fun a b : ℂ => leftWeight n x • a + (1-leftWeight n x) • b) hl hr)

end

section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace unitInterval

theorem allDomain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (ha : A.IsPositive) (hi : Function.Injective A) :
    (opRoot A).range.topologicalClosure = ⊤ := by
  have hsq : opRoot A ∘L opRoot A = A := CFC.sqrt_mul_sqrt_self _ ((nonneg_iff_isPositive _).mpr ha)
  have hinj : Function.Injective (opRoot A) := by
    intro x y he
    apply hi
    rw [← hsq,comp_apply,comp_apply,he]
  have sad : (opRoot A).adjoint = opRoot A := (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  have hd := dense_range_adjoint (opRoot A) hinj
  rw [sad] at hd
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp hd

theorem answer (K : I → I → ℂ) (hc : Continuous (Function.uncurry K))
    (A : Output →L[ℂ] Output) (ha : A.IsPositive) (hi : Function.Injective A)
    (hA : ∀ v : Output, ⇑(A v) =ᵐ[volume] fun x => ∫ t : I, K x t * v t) :
    ∃ B : ∀ n, GridOutput n →L[ℂ] GridOutput n,
      (∀ n (v : GridOutput n) i, B n v i =
        (1/((n:ℝ)+1)) • ∑ j, K (node n i) (node n j) * v j) ∧
      ∀ y : Output, ∃ (f : C(I,ℂ)) (u : ∀ n, GridOutput n) (g : ℕ → Output),
        (⇑(opRoot A y) =ᵐ[volume] ⇑f) ∧
        (∀ f' : C(I,ℂ), ⇑(opRoot A y) =ᵐ[volume] ⇑f' → f' = f) ∧
        (∀ n i, opRoot (B n) (u n) i = f (node n i)) ∧
        (∀ n, u n ∈ (opRoot (B n)).range.topologicalClosure) ∧
        (∀ n, ⇑(g n) =ᵐ[volume] fun x =>
          leftWeight n x • u n (previous n (index n x)) +
          (1-leftWeight n x) • u n (index n x)) ∧
        Tendsto g atTop (𝓝 y) := by
  obtain ⟨A',B,hA',hB,solve⟩ := convergence K hc (scalar_positive K (integral_positive K hc A ha hA))
  have e : A' = A := by
    ext v : 1
    exact Lp.ext ((hA' v).trans (hA v).symm)
  subst A'
  refine ⟨B,hB,?_⟩
  intro y
  obtain ⟨f,u,g,hf,hu,hm,hg,ht⟩ := solve y (by rw [allDomain A ha hi]; trivial)
  refine ⟨f,u,g,hf,?_,hu,hm,hg,ht⟩
  intro f' hf'
  letI : (volume : Measure I).IsOpenPosMeasure := by
    constructor
    rintro U hU ⟨x,hx⟩
    obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hr)).exists
    have sub : cell n x ⊆ U := by
      intro t ht
      apply ball
      apply (cell_dist n ht).trans_lt
      rw [show 2/((n:ℝ)+1) = 1/((n:ℝ)+1) + 1/((n:ℝ)+1) by ring]; linarith
    apply ne_of_gt
    apply lt_of_lt_of_le _ (measure_mono sub)
    rw [cell,cell_measure]; positivity
  exact DFunLike.coe_injective ((f'.continuous.ae_eq_iff_eq (volume : Measure I) f.continuous).mp (hf'.symm.trans hf))

end

end OMA.S_mo_469547

theorem OMA.solution : type_of% @OMA.S_mo_469547.main := by
  exact @OMA.S_mo_469547.answer
