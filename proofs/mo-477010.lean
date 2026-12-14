import OMAStatements.S_mo_477010

noncomputable section
open Set Metric Filter TopologicalSpace MeasureTheory
open scoped BoundedContinuousFunction Topology ContDiff RealInnerProductSpace ENNReal
namespace OMA.S_mo_477010

section
variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace X]

/-- The closed unit dual ball with the topology of pointwise convergence. -/
def ballSet (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : Set (H → ℝ) :=
  ((↑) : (H →L[ℝ] ℝ) → H → ℝ) '' Metric.closedBall 0 1

theorem ballSet_compact : IsCompact (ballSet H) :=
  ContinuousLinearMap.isCompact_image_coe_closedBall (0 : H →L[ℝ] ℝ) 1

theorem dual_lipschitz (f : ballSet H) (x y : H) : dist (f.val x) (f.val y) ≤ dist x y := by
  obtain ⟨L,hL,h⟩ := f.property
  rw [← h,dist_eq_norm,dist_eq_norm,← map_sub]
  exact (L.le_opNorm _).trans (by
    have hb : ‖L‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hL
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _))

def restrictFeature (K : C(X,H)) (f : ballSet H) : C(X,ℝ) :=
  ⟨fun x => f.val (K x), by
    obtain ⟨L,hL,h⟩ := f.property
    rw [← h]
    exact L.continuous.comp K.continuous⟩

theorem continuous_restrictFeature (K : C(X,H)) : Continuous (restrictFeature K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  rw [continuous_iff_continuousAt]
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hK : Continuous (fun w : ballSet H × X => K w.2) := K.continuous.comp continuous_snd
  have hL : Continuous (fun w : ballSet H × X => w.1.val (K z.2)) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
  filter_upwards [Metric.tendsto_nhds.mp hK.continuousAt (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp hL.continuousAt (ε/2) (half_pos hε)] with w hw hLw
  change dist (w.1.val (K w.2)) (z.1.val (K z.2)) < ε
  have h := dual_lipschitz w.1 (K w.2) (K z.2)
  have htri := dist_triangle (w.1.val (K w.2)) (w.1.val (K z.2)) (z.1.val (K z.2))
  linarith only [htri,h,hw,hLw]

theorem compact_features (K : C(X,H)) : IsCompact (Set.range (restrictFeature K)) := by
  let : CompactSpace (ballSet H) := isCompact_iff_compactSpace.mp ballSet_compact
  exact isCompact_range (continuous_restrictFeature K)
end

section
variable {d m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def derivativeFeature {K : Space d → H} (hK : ContDiff ℝ m K) (S : Set (Space d))
    (j : Index d m) : C(S,H) :=
  ⟨fun x => coordDerivative K j x.val,by
    have hj : (j.1.val : WithTop ℕ∞) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.1.isLt
    have hcont := (hK.continuous_iteratedFDeriv hj).comp (continuous_subtype_val (p := (· ∈ S)))
    unfold coordDerivative
    fun_prop⟩

theorem derivative_pair {K : Space d → H} (hK : ContDiff ℝ m K) (u : H) (j : Index d m)
    (x : Space d) : coordDerivative (extension K u) j x = ⟪u,coordDerivative K j x⟫ := by
  let L := InnerProductSpace.toDual ℝ H u
  have hj : (j.1.val : WithTop ℕ∞) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.1.isLt
  change (iteratedFDeriv ℝ j.1.val (L ∘ K) x) _ = _
  rw [L.iteratedFDeriv_comp_left hK.contDiffAt hj]
  rfl

def derivativeMap {K : Space d → H} (hK : ContDiff ℝ m K) (S : Set (Space d))
    (u : H) (j : Index d m) : C(S,ℝ) :=
  ⟨fun x => coordDerivative (extension K u) j x.val,by
    simp only [derivative_pair hK]
    exact (InnerProductSpace.toDual ℝ H u).continuous.comp (derivativeFeature hK S j).continuous⟩

theorem compact_derivatives {K : Space d → H} (hK : ContDiff ℝ m K) (S : Set (Space d)) :
    IsCompact ((fun u : H => derivativeMap hK S u) '' (Metric.closedBall 0 1)) := by
  let F := fun f : ballSet H => fun j : Index d m => restrictFeature (derivativeFeature hK S j) f
  let : CompactSpace (ballSet H) := isCompact_iff_compactSpace.mp ballSet_compact
  have hF : Continuous F := continuous_pi fun j => continuous_restrictFeature (derivativeFeature hK S j)
  have he : (fun u : H => derivativeMap hK S u) '' Metric.closedBall 0 1 = Set.range F := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      let L := InnerProductSpace.toDual ℝ H u
      have hL : L ∈ Metric.closedBall 0 1 := by
        simpa only [mem_closedBall,dist_zero_right,L,LinearIsometryEquiv.norm_map] using hu
      refine ⟨⟨L,L,hL,rfl⟩,?_⟩
      funext j
      ext x
      exact (derivative_pair hK u j x.val).symm
    · rintro ⟨f,rfl⟩
      obtain ⟨L,hL,he⟩ := f.property
      let u := (InnerProductSpace.toDual ℝ H).symm L
      have hu : u ∈ Metric.closedBall 0 1 := by
        simpa only [mem_closedBall,dist_zero_right,u,LinearIsometryEquiv.norm_map] using hL
      refine ⟨u,hu,?_⟩
      funext j
      ext x
      change coordDerivative (extension K u) j x.val = f.val (coordDerivative K j x.val)
      rw [derivative_pair hK,← he]
      exact InnerProductSpace.toDual_symm_apply
  rw [he]
  exact isCompact_range hF
end

section
variable {d m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def zeroIndex (d m : ℕ) : Index d m := ⟨0,Fin.elim0⟩

theorem zero_value (F : Space d → ℝ) (x : Space d) :
    coordDerivative F (zeroIndex d m) x = F x := iteratedFDeriv_zero_apply _

def restrictBC (Ω : Set (Space d)) [CompactSpace (closure Ω)] :
    C(closure Ω,ℝ) →L[ℝ] (Ω →ᵇ ℝ) :=
  (BoundedContinuousFunction.compContinuousCLM ℝ ℝ
    (⟨Set.inclusion (subset_closure (s := Ω)),continuous_inclusion _⟩ : C(Ω,closure Ω))).comp
    (ContinuousMap.linearIsometryBoundedOfCompact (closure Ω) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

def readLp (Ω : Set (Space d)) [CompactSpace (closure Ω)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(closure Ω,ℝ) →L[ℝ] Lp ℝ p μ :=
  (BoundedContinuousFunction.toLp p μ ℝ).comp (restrictBC Ω)

def lpJet {K : Space d → H} (hK : ContDiff ℝ m K) (S : Set (Space d)) [CompactSpace (closure S)]
    (μ : Measure S) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    H →ₗ[ℝ] (Index d m → Lp ℝ p μ) where
  toFun u j := readLp S μ p (derivativeMap hK (closure S) u j)
  map_add' u v := by
    funext j
    change readLp S μ p _ = _ + _
    rw [← map_add]
    congr 1
    ext x
    simp [derivativeMap,derivative_pair hK,inner_add_left]
  map_smul' a u := by
    funext j
    change readLp S μ p _ = a • _
    rw [← map_smul]
    congr 1
    ext x
    simp [derivativeMap,derivative_pair hK,real_inner_smul_left]

theorem compact_lpJet {K : Space d → H} (hK : ContDiff ℝ m K) (S : Set (Space d))
    [CompactSpace (closure S)] (μ : Measure S) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsCompact ((lpJet hK S μ p) '' Metric.closedBall 0 1) := by
  let P := fun a : Index d m → C(closure S,ℝ) => fun j => readLp S μ p (a j)
  have hc : Continuous P := continuous_pi fun j => (readLp S μ p).continuous.comp (continuous_apply j)
  change IsCompact ((fun x => P (derivativeMap hK (closure S) x)) '' closedBall 0 1)
  simpa only [Set.image_image] using (compact_derivatives hK (closure S)).image hc

theorem injective_lpJet {K : Space d → H} (hK : ContDiff ℝ m K) (Ω : Set (Space d))
    [CompactSpace (closure Ω)] [RKHS ℝ H Ω ℝ]
    (hrep : ∀ (u : H) (x : Ω), u x = extension K u x.val)
    (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Function.Injective (lpJet hK Ω μ p) := by
  intro u v huv
  have hc := congrFun huv (zeroIndex d m)
  have he : restrictBC Ω (derivativeMap hK (closure Ω) u (zeroIndex d m)) =
      restrictBC Ω (derivativeMap hK (closure Ω) v (zeroIndex d m)) :=
    (BoundedContinuousFunction.toLp_injective (E := ℝ) (𝕜 := ℝ) (p := p) μ) hc
  apply RKHS.ext
  intro x
  rw [hrep,hrep]
  have h := congrArg (fun f : Ω →ᵇ ℝ => f x) he
  change coordDerivative (extension K u) (zeroIndex d m) x.val =
    coordDerivative (extension K v) (zeroIndex d m) x.val at h
  simpa only [zero_value] using h
end

section
theorem full : ∀ (d m : ℕ) (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [RKHS ℝ H Ω ℝ] (K : Space d → H), ContDiff ℝ m K →
      (∀ (u : H) (x : Ω), u x = extension K u x.val) →
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ∃ T : H →L[ℝ] (Index d m → Lp ℝ p (domainVolume Ω)),
        Function.Injective T ∧ IsCompactOperator T ∧
        (∀ u : H, ContDiff ℝ m (extension K u)) ∧
        ∀ (u : H) (j : Index d m), ∀ᵐ x ∂(domainVolume Ω),
          (T u j) x = coordDerivative (extension K u) j x.val := by
  intro d m Ω ho hb H _ _ _ _ K hK hrep p _
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let : (domainVolume Ω).IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap volume ho.isOpenEmbedding_subtypeVal
  let : IsFiniteMeasure (domainVolume Ω) := by
    constructor
    change volume.comap (Subtype.val : Ω → Space d) Set.univ < ⊤
    rw [ho.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply]
    exact (measure_mono (by simpa using (subset_closure (s := Ω)) :
      (Subtype.val : Ω → Space d) '' univ ⊆ closure Ω)).trans_lt hb.isCompact_closure.measure_lt_top
  let L := lpJet hK Ω (domainVolume Ω) p
  have hcomp : IsCompactOperator L := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact L (by norm_num : (0:ℝ)<1)).mpr
    exact ⟨_, compact_lpJet hK Ω (domainVolume Ω) p, Subset.rfl⟩
  let T : H →L[ℝ] (Index d m → Lp ℝ p (domainVolume Ω)) := ⟨L,hcomp.continuous⟩
  refine ⟨T, injective_lpJet hK Ω hrep (domainVolume Ω) p,hcomp,?_,?_⟩
  · intro u
    exact (InnerProductSpace.toDual ℝ H u).contDiff.comp hK
  · intro u j
    exact BoundedContinuousFunction.coeFn_toLp p (domainVolume Ω) ℝ
      (restrictBC Ω (derivativeMap hK (closure Ω) u j))
end

end OMA.S_mo_477010

theorem OMA.solution : type_of% @OMA.S_mo_477010.main := by
  exact OMA.S_mo_477010.full
