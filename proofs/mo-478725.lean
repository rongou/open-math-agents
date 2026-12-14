import OMAStatements.S_mo_478725
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle

/-
Crux (component_isometry). For every universe u, let X n for n : ℕ be
  ℝ × (ℝ / (2(n+1))ℤ) × (ℝ / (1/(2(n+1)))ℤ)
with its product L² metric. Equip ULift.{u} (Σ n : ℕ, X n) with the
extended Riemannian distance of the Euclidean metric in translation
charts. For every n : ℕ and every x y : X n, the extended distance
between ULift.up ⟨n, x⟩ and ULift.up ⟨n, y⟩ equals edist x y.
-/

open Bornology OMA.S_mo_478725 Bundle Filter Function Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal Topology Manifold unitInterval

universe u v

noncomputable section

namespace FlatQuotient

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]

variable (q : E →+ Q) (r : ℝ)
  (sep : ∀ a b : E, q a = q b → dist a b < r → a = b)

include sep

theorem injOn_ball (p : Q) :
    InjOn (fun z => p + q z) (Metric.ball (0 : E) (r / 2)) := by
  intro a ha b hb hab
  apply sep a b (add_left_cancel hab)
  have ha' := Metric.mem_ball.mp ha
  have hb' := Metric.mem_ball.mp hb
  linarith [dist_triangle a 0 b, dist_comm (0 : E) b]

def chart (hq : Continuous q) (oq : IsOpenMap q) (p : Q) : OpenPartialHomeomorph Q E :=
  (OpenPartialHomeomorph.ofContinuousOpen
    ((injOn_ball q r sep p).toPartialEquiv (fun z => p + q z) (Metric.ball 0 (r / 2)))
    ((continuous_const.add hq).continuousOn)
    ((Homeomorph.addLeft p).isOpenMap.comp oq) Metric.isOpen_ball).symm

theorem chart_symm_apply (hq : Continuous q) (oq : IsOpenMap q) (p : Q) (z : E) :
    (chart q r sep hq oq p).symm z = p + q z := rfl

theorem center_mem_chart (hq : Continuous q) (oq : IsOpenMap q) (hr : 0 < r) (p : Q) :
    p ∈ (chart q r sep hq oq p).source := by
  have hz : (0 : E) ∈ (chart q r sep hq oq p).target := by
    change (0 : E) ∈ Metric.ball 0 (r / 2)
    simpa using (half_pos hr)
  simpa only [chart_symm_apply, map_zero, add_zero] using (chart q r sep hq oq p).map_target hz

def charts (hq : Continuous q) (oq : IsOpenMap q) (hr : 0 < r) : ChartedSpace E Q where
  atlas := range (chart q r sep hq oq)
  chartAt := chart q r sep hq oq
  mem_chart_source := center_mem_chart q r sep hq oq hr
  chart_mem_atlas p := mem_range_self p

theorem local_translation {f : E → E} {z : E} (hr : 0 < r)
    (hc : ContinuousAt f z) (hf : (fun t => q (f t - t)) =ᶠ[𝓝 z] fun _ => q (f z - z)) :
    f =ᶠ[𝓝 z] fun t => t + (f z - z) := by
  have hc' : ContinuousAt (fun t => f t - t) z := hc.sub continuousAt_id
  have hnear : ∀ᶠ t in 𝓝 z, dist (f t - t) (f z - z) < r :=
    hc'.eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [hf, hnear] with t ht hdist
  have he := sep _ _ ht hdist
  calc
    f t = t + (f t - t) := by abel
    _ = t + (f z - z) := congrArg (fun w => t + w) he

theorem chart_transition (hq : Continuous q) (oq : IsOpenMap q) (hr : 0 < r)
    (a b : Q) {z : E}
    (hz : z ∈ ((chart q r sep hq oq a).symm.trans (chart q r sep hq oq b)).source) :
    ∃ c : E, ((chart q r sep hq oq b) ∘ (chart q r sep hq oq a).symm) =ᶠ[𝓝 z]
      fun t => t + c := by
  let A := chart q r sep hq oq a
  let B := chart q r sep hq oq b
  let F := B ∘ A.symm
  have hopen : (A.symm.trans B).source ∈ 𝓝 z := (A.symm.trans B).open_source.mem_nhds hz
  have hcont : ContinuousAt F z := (A.symm.trans B).continuousOn.continuousAt hopen
  have hqF (t : E) (ht : t ∈ (A.symm.trans B).source) : q (F t - t) = a - b := by
    have h := B.left_inv ht.2
    change b + q (F t) = a + q t at h
    rw [map_sub]
    exact (sub_eq_sub_iff_add_eq_add).2 (by simpa [add_comm, add_left_comm, add_assoc] using h)
  refine ⟨F z - z, local_translation q r sep hr hcont ?_⟩
  filter_upwards [hopen] with t ht
  exact (hqF t ht).trans (hqF z hz).symm

end FlatQuotient

namespace RectangularQuotient

abbrev Space {d : ℕ} (p : Fin d → ℝ) := PiLp 2 (fun i => AddCircle (p i))

def proj {d : ℕ} (p : Fin d → ℝ) : Eucl d →+ Space p where
  toFun x := WithLp.toLp 2 (fun i => (x i : AddCircle (p i)))
  map_zero' := by
    ext i
    change ((0 : ℝ) : AddCircle (p i)) = 0
    rfl
  map_add' x y := by
    ext i
    exact AddCircle.coe_add (p i) (x i) (y i)

@[simp] theorem proj_apply {d : ℕ} (p : Fin d → ℝ) (x : Eucl d) (i : Fin d) :
    proj p x i = (x i : AddCircle (p i)) := rfl

theorem openQuotient {d : ℕ} (p : Fin d → ℝ) : IsOpenQuotientMap (proj p) := by
  let e : Eucl d ≃ₜ (Fin d → ℝ) := PiLp.homeomorph 2 _
  let e' : Space p ≃ₜ (∀ i, AddCircle (p i)) := PiLp.homeomorph 2 _
  have hq : IsOpenQuotientMap (Pi.map (fun i (x : ℝ) => (x : AddCircle (p i)))) :=
    IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  exact ⟨e'.symm.surjective.comp (hq.surjective.comp e.surjective),
    e'.symm.continuous.comp (hq.continuous.comp e.continuous),
    e'.symm.isOpenMap.comp (hq.isOpenMap.comp e.isOpenMap)⟩

theorem coordinate_dist {p a b : ℝ} (h : p = 0 ∨ |a - b| ≤ |p| / 2) :
    dist (a : AddCircle p) (b : AddCircle p) = dist a b := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, Real.dist_eq]
  rcases eq_or_ne p 0 with rfl | hp
  · exact AddCircle.norm_eq_of_zero
  · exact (AddCircle.norm_coe_eq_abs_iff p hp).2 (h.resolve_left hp)

theorem coordinate_dist_le (p a b : ℝ) :
    dist (a : AddCircle p) (b : AddCircle p) ≤ dist a b := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, dist_eq_norm (E := ℝ)]
  exact QuotientAddGroup.norm_mk_le_norm

theorem dist_eq {d : ℕ} (p : Fin d → ℝ) (x y : Eucl d)
    (h : ∀ i, p i = 0 ∨ |x i - y i| ≤ |p i| / 2) :
    dist (proj p x) (proj p y) = dist x y := by
  simp only [PiLp.dist_eq_of_L2, proj_apply]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [coordinate_dist (h i)])

theorem dist_le {d : ℕ} (p : Fin d → ℝ) (x y : Eucl d) :
    dist (proj p x) (proj p y) ≤ dist x y := by
  simp only [PiLp.dist_eq_of_L2, proj_apply]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ =>
    pow_le_pow_left₀ dist_nonneg (coordinate_dist_le (p i) (x i) (y i)) 2))

theorem separated {d : ℕ} (p : Fin d → ℝ) (r : ℝ)
    (h : ∀ i, p i = 0 ∨ 2 * r ≤ |p i|) (x y : Eucl d)
    (hxy : proj p x = proj p y) (hnear : dist x y < r) : x = y := by
  apply dist_eq_zero.mp
  rw [← dist_eq p x y, hxy, dist_self]
  intro i
  refine (h i).imp_right fun hi => ?_
  have hcoord : |x i - y i| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact PiLp.dist_apply_le x y i
  linarith

theorem exists_shortest_representative {d : ℕ} (p : Fin d → ℝ) (x y : Space p) :
    ∃ a b : Eucl d,
      proj p a = x ∧ proj p b = y ∧ dist a b = dist x y := by
  obtain ⟨a, rfl⟩ := (openQuotient p).surjective x
  obtain ⟨c, rfl⟩ := (openQuotient p).surjective y
  let k (i : Fin d) : ℤ := round ((p i)⁻¹ * (a i - c i))
  let b : Eucl d := WithLp.toLp 2 (fun i => c i + k i * p i)
  have hb : proj p b = proj p c := by
    ext i
    simp only [proj_apply]
    change ((c i + (k i : ℝ) * p i : ℝ) : AddCircle (p i)) = (c i : AddCircle (p i))
    rw [AddCircle.coe_add]
    have h : (((k i : ℝ) * p i : ℝ) : AddCircle (p i)) = 0 := by
      rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero]
    rw [h, add_zero]
  refine ⟨a, b, rfl, hb, ?_⟩
  simp only [PiLp.dist_eq_of_L2, proj_apply]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.dist_eq, dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
  change |a i - (c i + (k i : ℝ) * p i)| ^ 2 = |a i - c i - (k i : ℝ) * p i| ^ 2
  rw [sub_add_eq_sub_sub]

end RectangularQuotient

namespace RectangularQuotient

def halfBox {d : ℕ} (p : Fin d → ℝ) (k : Fin d → Bool) : Set (Eucl d) :=
  {x | ∀ i, x i ∈ if k i then Ico (p i / 2) (p i) else Ico 0 (p i / 2)}

theorem halfBox_measurable {d : ℕ} (p : Fin d → ℝ) (k : Fin d → Bool) :
    MeasurableSet (halfBox p k) := by
  have h : halfBox p k = (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
      (univ.pi (fun i => if k i then Ico (p i / 2) (p i) else Ico 0 (p i / 2))) := by
    ext x
    simp only [halfBox, mem_setOf_eq, mem_preimage, mem_univ_pi]
    rfl
  rw [h]
  exact ((measurableSet_pi countable_univ).2
    (.inl fun i _ => by cases k i <;> simp [measurableSet_Ico])).preimage
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).continuous.measurable

theorem halfBox_mem_domain {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, 0 < p i)
    {k : Fin d → Bool} {x : Eucl d} (hx : x ∈ halfBox p k) (i : Fin d) :
    x i ∈ Ico 0 (p i) := by
  specialize hx i
  split at hx
  · exact ⟨(half_pos (hp i)).le.trans hx.1, hx.2⟩
  · exact ⟨hx.1, hx.2.trans (half_lt_self (hp i))⟩

theorem halfBox_isometry {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 < p i) (k : Fin d → Bool) :
    Isometry (fun x : halfBox p k => proj p x.val) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (proj p x.val) (proj p y.val) = dist x.val y.val
  apply RectangularQuotient.dist_eq
  intro i
  right
  rw [abs_of_pos (hp i), abs_le]
  have hx := x.property i
  have hy := y.property i
  cases h : k i <;> simp only [h, Bool.false_eq_true, ↓reduceIte, mem_Ico] at hx hy <;> constructor <;> linarith

theorem halfBox_image_disjoint {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 < p i) :
    Pairwise (Disjoint on (fun k : Fin d → Bool => proj p '' halfBox p k)) := by
  intro k l hkl
  change Disjoint (proj p '' halfBox p k) (proj p '' halfBox p l)
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  apply hkl
  funext i
  letI : Fact (0 < p i) := ⟨hp i⟩
  have ha := halfBox_mem_domain hp hx i
  have hb := halfBox_mem_domain hp hy i
  have hxy : x i = y i := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := p i)
    (a := 0) (by simpa only [zero_add] using ha) (by simpa only [zero_add] using hb)).1
      (congrArg (fun z : Space p => z i) heq.symm)
  specialize hx i
  specialize hy i
  rw [hxy] at hx
  cases hi : k i <;> cases hj : l i <;> simp only [hi, hj, Bool.false_eq_true, ↓reduceIte,
    mem_Ico] at hx hy ⊢ <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem halfBox_image_cover {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 < p i) :
    (⋃ k : Fin d → Bool, proj p '' halfBox p k) = univ := by
  refine eq_univ_of_forall fun x => ?_
  have h (i : Fin d) : ∃ a ∈ Ico 0 (p i), (a : AddCircle (p i)) = x i := by
    letI : Fact (0 < p i) := ⟨hp i⟩
    exact AddCircle.eq_coe_Ico (x i)
  choose y hy hxy using h
  let k (i : Fin d) : Bool := decide (p i / 2 ≤ y i)
  refine mem_iUnion.2 ⟨k, ⟨WithLp.toLp 2 y, ?_, ?_⟩⟩
  · intro i
    change y i ∈ if k i then Ico (p i / 2) (p i) else Ico 0 (p i / 2)
    by_cases hi : p i / 2 ≤ y i
    · simpa only [k, hi, decide_true, ↓reduceIte, mem_Ico, true_and] using And.intro hi (hy i).2
    · simpa only [k, hi, decide_false, Bool.false_eq_true, ↓reduceIte, mem_Ico] using
        And.intro (hy i).1 (lt_of_not_ge hi)
  · ext i
    exact hxy i

theorem halfBox_volume {d : ℕ} (p : Fin d → ℝ) (k : Fin d → Bool) :
    volume (halfBox p k) = ∏ i, ENNReal.ofReal (p i / 2) := by
  let a (i : Fin d) : ℝ := if k i then p i / 2 else 0
  let b (i : Fin d) : ℝ := if k i then p i else p i / 2
  have hb : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' halfBox p k =
      univ.pi (fun i => Ico (a i) (b i)) := by
    ext x
    change (∀ i, x i ∈ if k i then Ico (p i / 2) (p i) else Ico 0 (p i / 2)) ↔ _
    simp only [mem_univ_pi]
    exact forall_congr' (fun i => by cases hi : k i <;> simp [a, b, hi])
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage (halfBox_measurable p k).nullMeasurableSet,
    hb, Real.volume_pi_Ico]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  cases hi : k i <;> simp [a, b, hi] <;> ring

theorem hausdorff_halfBox {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 < p i) (k : Fin d → Bool)
    [MeasurableSpace (Space p)] [BorelSpace (Space p)] :
    Measure.hausdorffMeasure (d : ℝ) (proj p '' halfBox p k) =
      Measure.hausdorffMeasure (d : ℝ) (halfBox p k) := by
  let D := ↥(halfBox p k)
  letI : MeasurableSpace D := borel D
  letI : BorelSpace D := ⟨rfl⟩
  have h₁ := (halfBox_isometry p hp k).hausdorffMeasure_image (Or.inl (by positivity : 0 ≤ (d : ℝ))) univ
  have h₂ := (isometry_subtype_coe (s := halfBox p k)).hausdorffMeasure_image
    (Or.inl (by positivity : 0 ≤ (d : ℝ))) univ
  have hset : (fun x : D => proj p x.val) '' univ = proj p '' halfBox p k := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  rw [hset] at h₁
  rw [image_univ, Subtype.range_coe] at h₂
  exact h₁.trans h₂.symm

theorem torus_hausdorff {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 < p i)
    [MeasurableSpace (Space p)] [BorelSpace (Space p)] :
    Measure.hausdorffMeasure (d : ℝ) (univ : Set (Space p)) =
      (Fintype.card (Fin d → Bool) : ℝ≥0∞) *
        (Measure.addHaarScalarFactor (Measure.hausdorffMeasure (d : ℝ) : Measure (Eucl d)) volume : ℝ≥0∞) *
        ∏ i, ENNReal.ofReal (p i / 2) := by
  have hf : Module.finrank ℝ (Eucl d) = d := by simp
  haveI : (Measure.hausdorffMeasure (d : ℝ) : Measure (Eucl d)).IsAddHaarMeasure := by
    rw [← hf]
    infer_instance
  have hH := Measure.isAddLeftInvariant_eq_smul
    (Measure.hausdorffMeasure (d : ℝ) : Measure (Eucl d)) volume
  rw [← halfBox_image_cover p hp, measure_iUnion (halfBox_image_disjoint p hp)]
  · simp_rw [hausdorff_halfBox p hp]
    conv_lhs => rw [hH]
    simp [Measure.smul_apply, halfBox_volume, mul_assoc]
    rw [ENNReal.smul_def, smul_eq_mul, mul_left_comm]
  · intro k
    apply (halfBox_measurable p k).image_of_continuousOn_injOn
      (openQuotient p).continuous.continuousOn
    exact fun x hx y hy hxy => congrArg Subtype.val
      ((halfBox_isometry p hp k).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

end RectangularQuotient

namespace DisjointCharts

variable {E ι : Type*} {P : ι → Type*} [TopologicalSpace E] [Nonempty E]
    [∀ i, TopologicalSpace (P i)] [∀ i, ChartedSpace E (P i)]

def chart (p : Σ i, P i) : OpenPartialHomeomorph (Σ i, P i) E :=
  (chartAt E p.2).lift_openEmbedding IsOpenEmbedding.sigmaMk

abbrev charts : ChartedSpace E (Σ i, P i) where
  atlas := range (chart (E := E) (P := P))
  chartAt := chart
  mem_chart_source := by
    rintro ⟨i, p⟩
    exact mem_image_of_mem (Sigma.mk i) (mem_chart_source E p)
  chart_mem_atlas p := mem_range_self p

theorem transition [Add E]
    (hTrans : ∀ (i : ι) (p q : P i) (z : E),
      z ∈ ((chartAt E p).symm.trans (chartAt E q)).source →
        ∃ c : E, ((chartAt E q) ∘ (chartAt E p).symm) =ᶠ[𝓝 z] fun t => t + c)
    (p q : Σ i, P i) (z : E) (hz : z ∈ ((chart (E := E) p).symm.trans (chart (E := E) q)).source) :
    ∃ c : E, (chart (E := E) q ∘ (chart (E := E) p).symm) =ᶠ[𝓝 z] fun t => t + c := by
  rcases p with ⟨i, p⟩
  rcases q with ⟨j, q⟩
  have hindex : i = j := by
    have hmem := hz.2
    change Sigma.mk i ((chartAt E p).symm z) ∈ Sigma.mk j '' (chartAt E q).source at hmem
    obtain ⟨y, _, heq⟩ := hmem
    exact (congrArg Sigma.fst heq).symm
  subst j
  have hz' : z ∈ ((chartAt E p).symm.trans (chartAt E q)).source := by
    simpa only [chart, OpenPartialHomeomorph.lift_openEmbedding_trans] using hz
  obtain ⟨c, hc⟩ := hTrans i p q z hz'
  refine ⟨c, hc.mono ?_⟩
  intro t ht
  simpa only [chart, OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_apply,
    OpenPartialHomeomorph.lift_openEmbedding_apply] using ht

end DisjointCharts

namespace LiftedCharts

universe l
variable {E M : Type*} [TopologicalSpace E] [Nonempty E] [TopologicalSpace M] [ChartedSpace E M]

def chart (p : ULift.{l} M) : OpenPartialHomeomorph (ULift.{l} M) E :=
  (chartAt E p.down).lift_openEmbedding
    (Homeomorph.ulift.symm.isOpenEmbedding : IsOpenEmbedding (ULift.up : M → ULift.{l} M))

abbrev charts : ChartedSpace E (ULift.{l} M) where
  atlas := range (chart (E := E) (M := M))
  chartAt := chart
  mem_chart_source := by
    rintro ⟨p⟩
    exact mem_image_of_mem ULift.up (mem_chart_source E p)
  chart_mem_atlas p := mem_range_self p

theorem transition [Add E]
    (hTrans : ∀ (p q : M) (z : E), z ∈ ((chartAt E p).symm.trans (chartAt E q)).source →
      ∃ c : E, ((chartAt E q) ∘ (chartAt E p).symm) =ᶠ[𝓝 z] fun t => t + c)
    (p q : ULift.{l} M) (z : E) (hz : z ∈ ((chart (E := E) p).symm.trans (chart (E := E) q)).source) :
    ∃ c : E, (chart (E := E) q ∘ (chart (E := E) p).symm) =ᶠ[𝓝 z] fun t => t + c := by
  have hz' : z ∈ ((chartAt E p.down).symm.trans (chartAt E q.down)).source := by
    simpa only [chart, OpenPartialHomeomorph.lift_openEmbedding_trans] using hz
  obtain ⟨c, hc⟩ := hTrans p.down q.down z hz'
  refine ⟨c, hc.mono ?_⟩
  intro t ht
  simpa only [chart, OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_apply,
    OpenPartialHomeomorph.lift_openEmbedding_apply] using ht

end LiftedCharts

namespace TranslationCharts

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]

variable (hAtlas : ∀ e ∈ atlas E M, ∃ p : M, chartAt E p = e)
variable (hTrans : ∀ (p q : M) (z : E),
  z ∈ ((chartAt E p).symm.trans (chartAt E q)).source →
    ∃ c : E, ((chartAt E q) ∘ (chartAt E p).symm) =ᶠ[𝓝 z] fun t => t + c)

include hAtlas hTrans in
theorem smooth : IsManifold 𝓘(ℝ, E) ∞ M := by
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨p, rfl⟩ := hAtlas a ha
  obtain ⟨q, rfl⟩ := hAtlas b hb
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, preimage_id_eq, inter_univ, Function.id_comp, Function.comp_id]
  intro z hz
  obtain ⟨c, hc⟩ := hTrans p q z hz
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hc).contDiffWithinAt

variable [IsManifold 𝓘(ℝ, E) ∞ M]

include hTrans

theorem coordChange (p q x : M)
    (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source) :
    tangentCoordChange 𝓘(ℝ, E) p q x = ContinuousLinearMap.id ℝ E := by
  obtain ⟨c, hc⟩ := hTrans p q (chartAt E p x)
    ⟨(chartAt E p).map_source hp, by
      change (chartAt E p).symm (chartAt E p x) ∈ (chartAt E q).source
      rwa [(chartAt E p).left_inv hp]⟩
  rw [tangentCoordChange_def]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id]
  rw [hc.fderiv_eq, fderiv_add_const, fderiv_fun_id]

theorem trivializationL (p x : M) (hp : x ∈ (chartAt E p).source) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ x =
      ContinuousLinearMap.id ℝ E := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hp]
  exact coordChange hTrans x p x (mem_chart_source _ _) hp

theorem trivializationSymmL (p x : M) (hp : x ∈ (chartAt E p).source) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x =
      ContinuousLinearMap.id ℝ E := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hp]
  exact coordChange hTrans p x x hp (mem_chart_source _ _)

def metric : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x) where
  inner _ := (innerSL ℝ (E := E) : E →L[ℝ] E →L[ℝ] ℝ)
  symm _ v w := real_inner_comm _ _
  pos _ v hv := real_inner_self_pos.mpr hv
  isVonNBounded _ := by
    change IsVonNBounded ℝ {v : E | inner ℝ v v < 1}
    have h : Metric.ball (0 : E) 1 = {v : E | inner ℝ v v < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_real_inner, mem_ofPred_eq]
      conv_lhs => rw [show (1 : ℝ) = √1 by simp]
      rw [Real.sqrt_lt_sqrt_iff]
      exact real_inner_self_nonneg
    rw [← h]
    exact NormedSpace.isVonNBounded_ball ℝ E 1
  contMDiff := by
    intro p
    let g : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    refine (contMDiffAt_section (IB := 𝓘(ℝ, E)) (n := ∞)
      (F := E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
      (s := fun _ => g) p).2 ?_
    have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun _ : M => g) p := contMDiffAt_const
    apply hg.congr_of_eventuallyEq
    filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with x hx
    ext v w
    simp only [hom_trivializationAt_apply]
    have hx' : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := hx
    have hx₃ : x ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := Set.mem_univ _
    rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (E₃ := Bundle.Trivial M ℝ)
      (ϕ := g) (v := v) (w := w) hx' hx' hx₃]
    simp only [← Trivialization.symmL_apply (R := ℝ) _ hx', trivializationSymmL hTrans p x hx,
      Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq, g]
    rfl

theorem enorm_metric (x : M) (v : E) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨(metric hTrans).toRiemannianMetric⟩
    ‖(show TangentSpace 𝓘(ℝ, E) x from v)‖ₑ = ‖v‖ₑ := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨(metric hTrans).toRiemannianMetric⟩
  have hnorm : ‖(show TangentSpace 𝓘(ℝ, E) x from v)‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    rfl
  simp only [enorm, nnnorm, hnorm]

theorem derivative_inverse_chart (p : M) (z : E)
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z =
      ContinuousLinearMap.id ℝ E := by
  let x := (extChartAt 𝓘(ℝ, E) p).symm z
  have hx : x ∈ (chartAt E p).source := by
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact (extChartAt 𝓘(ℝ, E) p).map_target hz
  have h := TangentBundle.symmL_trivializationAt («I» := 𝓘(ℝ, E)) hx
  rw [trivializationSymmL hTrans p x hx] at h
  have hz' : extChartAt 𝓘(ℝ, E) p x = z := (extChartAt 𝓘(ℝ, E) p).right_inv hz
  rw [hz'] at h
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z : E →L[ℝ] E) = _
  exact h.symm

end TranslationCharts

namespace FlatDistance

variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]

theorem covering (q : E →+ Q) (hq : IsOpenQuotientMap q) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x y, q x = q y → dist x y < r → x = y) : IsCoveringMap q := by
  apply (hq.isQuotientMap.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (f := q) ?_).isCoveringMap
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 (fun x hx => ⟨Metric.ball x r, Metric.isOpen_ball, ?_⟩)
  ext y
  constructor
  · rintro ⟨hy, hky⟩
    exact mem_singleton_iff.2 (hsep y x (hky.trans hx.symm) hy)
  · rintro (rfl : y = x)
    exact ⟨Metric.mem_ball_self hr, hx⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable (g : E → M)

theorem smooth_lift (r : ℝ) (hr : 0 < r)
    (hsep : ∀ a b, g a = g b → dist a b < r → a = b)
    (hchart : ∀ (a : E) (z : E), (extChartAt 𝓘(ℝ, E) (g a)).symm z = g (a + z))
    (hcenter : ∀ a, extChartAt 𝓘(ℝ, E) (g a) (g a) = 0)
    {x y : M} (γ : Path x y) (hγ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 γ)
    (Γ : C(unitInterval, E)) (hΓ : g ∘ Γ = γ) :
    CMDiff 1 Γ := by
  intro t
  let a := Γ t
  let e := extChartAt 𝓘(ℝ, E) (g a)
  have hg (u : unitInterval) : g (Γ u) = γ u := congrFun hΓ u
  have hta : γ t = g a := (hg t).symm
  have hcts : ContinuousAt (fun u => e (γ u)) t := by
    apply ContinuousAt.comp _ γ.continuous.continuousAt
    rw [hta]
    exact continuousAt_extChartAt («I» := 𝓘(ℝ, E)) (g a)
  have he (u : unitInterval) : e.symm (e (γ u)) = g (a + e (γ u)) := hchart _ _
  have hnear : ∀ᶠ u in 𝓝 t, dist (Γ u) (a + e (γ u)) < r := by
    have hadd : ContinuousAt (fun u => a + e (γ u)) t := continuousAt_const.add hcts
    have hc := Γ.continuous.continuousAt.dist hadd
    have hh : dist (Γ t) (a + e (γ t)) = 0 := by
      rw [hta]
      change dist a (a + extChartAt 𝓘(ℝ, E) (g a) (g a)) = 0
      rw [hcenter, add_zero, dist_self]
    exact hc.eventually_lt_const (hh ▸ hr)
  have hmem : ∀ᶠ u in 𝓝 t, γ u ∈ e.source :=
    γ.continuous.continuousAt ((isOpen_extChartAt_source («I» := 𝓘(ℝ, E)) (g a)).mem_nhds
      (show γ t ∈ e.source by rw [hta]; exact mem_extChartAt_source _))
  have hlocal : Γ =ᶠ[𝓝 t] fun u => a + e (γ u) := by
    filter_upwards [hmem, hnear] with u hu hdist
    apply hsep _ _ _ hdist
    rw [hg, ← he, e.left_inv hu]
  have heDiff : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e (γ t) := by
    rw [hta]
    exact contMDiffAt_extChartAt («I» := 𝓘(ℝ, E))
  have hadd : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, E) 1 (fun u => a + e (γ u)) t :=
    contMDiffAt_const.add (heDiff.comp t (hγ t))
  exact hadd.congr_of_eventuallyEq hlocal

variable [∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x)]

theorem length_eq_of_lift {x y : M} (γ : Path x y) (Γ : C(unitInterval, E))
    (hΓ : g ∘ Γ = γ) (hs : CMDiff 1 Γ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 g)
    (hD : ∀ a (v : E), ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g a v‖ₑ = ‖v‖ₑ) :
    (∫⁻ t, ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E) γ t 1‖ₑ) =
      ∫⁻ t, ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E) Γ t 1‖ₑ := by
  apply lintegral_congr
  intro t
  rw [← hΓ, mfderiv_comp t ((hg (Γ t)).mdifferentiableAt one_ne_zero)
    ((hs t).mdifferentiableAt one_ne_zero)]
  rw [enorm_tangentSpace_vectorSpace]
  exact hD _ _

theorem edist_eq {Q : Type*} [PseudoEMetricSpace Q]
    (q : E → Q) (j : Q → M) (hcomp : g = j ∘ q)
    (hcontract : ∀ a b, edist (q a) (q b) ≤ edist a b)
    (hshort : ∀ x y, ∃ a b, q a = x ∧ q b = y ∧ edist a b = edist x y)
    (hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 g)
    (hD : ∀ a (v : E), ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g a v‖ₑ = ‖v‖ₑ)
    (hlift : ∀ (x y : Q) (γ : Path (j x) (j y)),
      ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 γ →
      ∃ Γ : C(unitInterval, E), g ∘ Γ = γ ∧ ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 Γ ∧
        q (Γ 0) = x ∧ q (Γ 1) = y)
    (x y : Q) : riemannianEDist 𝓘(ℝ, E) (j x) (j y) = edist x y := by
  apply le_antisymm
  · obtain ⟨a, b, ha, hb, hab⟩ := hshort x y
    let l := ContinuousAffineMap.lineMap (R := ℝ) a b
    let Γ : C(unitInterval, E) := ⟨fun t => l t, l.continuous.comp continuous_subtype_val⟩
    have hΓ₀ : Γ 0 = a := by simp [Γ, l, ContinuousAffineMap.coe_lineMap_eq]
    have hΓ₁ : Γ 1 = b := by simp [Γ, l, ContinuousAffineMap.coe_lineMap_eq]
    have hΓs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 Γ :=
      l.contDiff.contMDiff.comp contMDiff_subtypeVal_Icc
    let γ : Path (j x) (j y) := ⟨⟨g ∘ Γ, hsmooth.continuous.comp Γ.continuous⟩,
      by change g (Γ 0) = j x; rw [hΓ₀, hcomp, comp_apply, ha],
      by change g (Γ 1) = j y; rw [hΓ₁, hcomp, comp_apply, hb]⟩
    have hγs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 γ := hsmooth.comp hΓs
    have hriem : riemannianEDist 𝓘(ℝ, E) (j x) (j y) ≤
        ∫⁻ t, ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E) γ t 1‖ₑ := by
      rw [riemannianEDist]
      refine iInf_le_of_le γ ?_
      exact iInf_le_of_le hγs le_rfl
    rw [length_eq_of_lift g γ Γ rfl hΓs hsmooth hD] at hriem
    apply hriem.trans_eq
    rw [← hab, lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
    have hl : EqOn (Γ ∘ projIcc 0 1 zero_le_one) l (Icc 0 1) := by
      intro t ht
      change l (projIcc 0 1 zero_le_one t) = l t
      rw [projIcc_of_mem zero_le_one ht]
    rw [pathELength_congr hl, pathELength_eq_lintegral_mfderivWithin_Icc]
    simp only [mfderivWithin_eq_fderivWithin, enorm_tangentSpace_vectorSpace]
    exact lintegral_fderiv_lineMap_eq_edist
  · simp only [riemannianEDist, le_iInf_iff]
    intro γ hγ
    obtain ⟨Γ, hΓ, hΓs, hx, hy⟩ := hlift x y γ hγ
    rw [length_eq_of_lift g γ Γ hΓ hΓs hsmooth hD]
    have hle : edist x y ≤ edist (Γ 0) (Γ 1) := by
      simpa only [hx, hy] using hcontract (Γ 0) (Γ 1)
    apply hle.trans
    refine (IsRiemannianManifold.out («I» := 𝓘(ℝ, E)) (Γ 0) (Γ 1)).trans_le ?_
    rw [riemannianEDist]
    let p : Path (Γ 0) (Γ 1) := ⟨Γ, rfl, rfl⟩
    refine iInf_le_of_le p ?_
    exact iInf_le_of_le (show ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 p from hΓs) le_rfl

end FlatDistance

private theorem curvature_of_affine_chart {m : ℕ} {M : Type u} [EMetricSpace M]
    [ChartedSpace (Eucl (m + 1)) M]
    [RiemannianBundle (fun p : M => TangentSpace (𝓡 (m + 1)) p)]
    {S : Type v} [TopologicalSpace S] [ChartedSpace (Eucl m) S]
    (f : S → M) (x : S)
    (hmetric : ∀ a b, (fun y => chartMetric (m := m) (f x) y a b) =ᶠ[𝓝 (extChartAt (𝓡 (m + 1)) (f x) (f x))]
      fun _ => chartMetric (m := m) (f x) (extChartAt (𝓡 (m + 1)) (f x) (f x)) a b)
    (L : Eucl m →L[ℝ] Eucl (m + 1)) (c : Eucl (m + 1))
    (haff : (fun y => extChartAt (𝓡 (m + 1)) (f x)
      (f ((extChartAt (𝓡 m) x).symm y))) =ᶠ[𝓝 (extChartAt (𝓡 m) x x)]
      fun y => L y + c) :
    meanCurvatureNorm (m := m) f x = 0 := by
  let z := extChartAt (𝓡 m) x x
  let q := extChartAt (𝓡 (m + 1)) (f x) (f x)
  let φ : Eucl m → Eucl (m + 1) := fun y =>
    extChartAt (𝓡 (m + 1)) (f x) (f ((extChartAt (𝓡 m) x).symm y))
  let G := chartMetric (m := m) (f x)
  have hD : fderiv ℝ φ =ᶠ[𝓝 z] fun _ => L := by
    apply (haff.fderiv (𝕜 := ℝ)).trans
    filter_upwards [] with y
    rw [fderiv_add_const, L.fderiv]
  have hDD (e : Eucl m) : fderiv ℝ (fun y => fderiv ℝ φ y e) z = 0 := by
    have he : (fun y => fderiv ℝ φ y e) =ᶠ[𝓝 z] fun _ => L e := by
      filter_upwards [hD] with y hy
      exact congrArg (fun D : Eucl m →L[ℝ] Eucl (m + 1) => D e) hy
    rw [he.fderiv_eq, fderiv_const_apply]
  have hG (a b : Eucl (m + 1)) : fderiv ℝ (fun y => G y a b) q = 0 := by
    rw [(hmetric a b).fderiv_eq, fderiv_const_apply]
  have hzero (b : Eucl (m + 1)) : G q 0 b = 0 := by
    let invChart : Eucl (m + 1) → M := (extChartAt (𝓡 (m + 1)) (f x)).symm
    let D := mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) invChart q
    change inner ℝ (D 0) (D b) = 0
    calc
      inner ℝ (D 0) (D b) = inner ℝ 0 (D b) :=
        congrArg (fun w => inner ℝ w (D b)) D.map_zero
      _ = 0 := inner_zero_left _
  unfold meanCurvatureNorm
  dsimp only
  generalize hset : {r : ℝ | _} = A
  have hsub : A ⊆ {0} := by
    rw [← hset]
    rintro r ⟨e, ν, _, _, _, rfl⟩
    change |∑ i, (G q (fderiv ℝ (fun y => fderiv ℝ φ y (e i)) z (e i)) ν +
      fderiv ℝ (fun y => G y (fderiv ℝ φ z (e i)) ν) q (fderiv ℝ φ z (e i)) -
      fderiv ℝ (fun y => G y (fderiv ℝ φ z (e i)) (fderiv ℝ φ z (e i))) q ν / 2)| /
      (m : ℝ) ∈ ({0} : Set ℝ)
    simp [hDD, hG, hzero]
  rcases subset_singleton_iff_eq.mp hsub with h | h <;>
    simp [h, Real.sSup_empty, csSup_singleton]

private structure FlatSlices where
  Ambient : Type u
  [ambientMetric : EMetricSpace Ambient]
  [ambientCountable : SecondCountableTopology Ambient]
  [ambientMeasurable : MeasurableSpace Ambient]
  [ambientBorel : BorelSpace Ambient]
  [ambientChart : ChartedSpace (Eucl 3) Ambient]
  [ambientSmooth : IsManifold (𝓡 3) ∞ Ambient]
  [ambientBundle : RiemannianBundle (fun p : Ambient => TangentSpace (𝓡 3) p)]
  [ambientSmoothBundle : IsContMDiffRiemannianBundle (𝓡 3) ∞ (Eucl 3)
    (fun p : Ambient => TangentSpace (𝓡 3) p)]
  [ambientRiemannian : IsRiemannianManifold (𝓡 3) Ambient]
  Slice : ℕ → Type v
  [sliceTopo : ∀ n, TopologicalSpace (Slice n)]
  [sliceT2 : ∀ n, T2Space (Slice n)]
  [sliceCountable : ∀ n, SecondCountableTopology (Slice n)]
  [sliceMeasurable : ∀ n, MeasurableSpace (Slice n)]
  [sliceBorel : ∀ n, BorelSpace (Slice n)]
  [sliceCompact : ∀ n, CompactSpace (Slice n)]
  [sliceConnected : ∀ n, ConnectedSpace (Slice n)]
  [sliceChart : ∀ n, ChartedSpace (Eucl 2) (Slice n)]
  [sliceSmooth : ∀ n, IsManifold (𝓡 2) ∞ (Slice n)]
  incl (n : ℕ) : Slice n → Ambient
  embedding (n : ℕ) : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (incl n)
  area : ℝ
  area_eq (n : ℕ) : (hausdorffArea 2 Ambient (range (incl n))).toReal = area
  separated (n : ℕ) : ∃ x y, (n : ℝ≥0∞) ≤ edist (incl n x) (incl n y)
  constant_metric (n : ℕ) (x : Slice n) (a b : Eucl 3) :
    (fun y => chartMetric (m := 2) (incl n x) y a b) =ᶠ[𝓝 (extChartAt (𝓡 3) (incl n x) (incl n x))]
      fun _ => chartMetric (m := 2) (incl n x) (extChartAt (𝓡 3) (incl n x) (incl n x)) a b
  affine_incl (n : ℕ) (x : Slice n) :
    ∃ (L : Eucl 2 →L[ℝ] Eucl 3) (c : Eucl 3),
      (fun y => extChartAt (𝓡 3) (incl n x)
        (incl n ((extChartAt (𝓡 2) x).symm y))) =ᶠ[𝓝 (extChartAt (𝓡 2) x x)]
        fun y => L y + c

namespace FlatTori

open RectangularQuotient

def major (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1)
def minor (n : ℕ) : ℝ := (major n)⁻¹
def radius (n : ℕ) : ℝ := minor n / 2
def plane (n : ℕ) : Fin 2 → ℝ := ![major n, minor n]
def space (n : ℕ) : Fin 3 → ℝ := Fin.cons 0 (plane n)

theorem major_pos (n : ℕ) : 0 < major n := by unfold major; positivity
theorem minor_pos (n : ℕ) : 0 < minor n := inv_pos.mpr (major_pos n)
theorem radius_pos (n : ℕ) : 0 < radius n := half_pos (minor_pos n)

theorem minor_le_major (n : ℕ) : minor n ≤ major n := by
  have h : (1 : ℝ) ≤ major n := by unfold major; have := Nat.cast_nonneg (α := ℝ) n; linarith
  exact (inv_le_one_of_one_le₀ h).trans h

theorem plane_separation (n : ℕ) (i : Fin 2) :
    plane n i = 0 ∨ 2 * radius n ≤ |plane n i| := by
  right
  fin_cases i
  · change 2 * (minor n / 2) ≤ |major n|
    rw [abs_of_pos (major_pos n)]
    linarith [minor_le_major n]
  · change 2 * (minor n / 2) ≤ |minor n|
    rw [abs_of_pos (minor_pos n)]
    linarith

theorem plane_pos (n : ℕ) (i : Fin 2) : 0 < plane n i := by
  fin_cases i
  · exact major_pos n
  · exact minor_pos n

theorem space_separation (n : ℕ) (i : Fin 3) :
    space n i = 0 ∨ 2 * radius n ≤ |space n i| := by
  refine Fin.cases (.inl rfl) (plane_separation n) i

abbrev Torus (n : ℕ) := Space (plane n)
abbrev Cylinder (n : ℕ) := Space (space n)

local instance planeCharts (n : ℕ) : ChartedSpace (Eucl 2) (Torus n) :=
  FlatQuotient.charts _ _ (separated _ _ (plane_separation n))
    (openQuotient _).continuous (openQuotient _).isOpenMap (radius_pos n)

local instance spaceCharts (n : ℕ) : ChartedSpace (Eucl 3) (Cylinder n) :=
  FlatQuotient.charts _ _ (separated _ _ (space_separation n))
    (openQuotient _).continuous (openQuotient _).isOpenMap (radius_pos n)

abbrev Ambient := ULift.{u} (Σ n, Cylinder n)
abbrev Slice (n : ℕ) := ULift.{v} (Torus n)

local instance : ChartedSpace (Eucl 3) (Σ n, Cylinder n) := DisjointCharts.charts
local instance : ChartedSpace (Eucl 3) Ambient.{u} := LiftedCharts.charts
local instance (n : ℕ) : ChartedSpace (Eucl 2) (Slice.{v} n) := LiftedCharts.charts

theorem ambient_transition (p q : Ambient.{u}) (z : Eucl 3)
    (hz : z ∈ ((chartAt (Eucl 3) p).symm.trans (chartAt (Eucl 3) q)).source) :
    ∃ c : Eucl 3, ((chartAt (Eucl 3) q) ∘ (chartAt (Eucl 3) p).symm) =ᶠ[𝓝 z]
      fun t => t + c := by
  apply LiftedCharts.transition _ _ _ _ hz
  exact DisjointCharts.transition (fun n p q z hz =>
    FlatQuotient.chart_transition _ _ (separated _ _ (space_separation n))
      (openQuotient _).continuous (openQuotient _).isOpenMap (radius_pos n) p q hz)

theorem slice_transition (n : ℕ) (p q : Slice.{v} n) (z : Eucl 2)
    (hz : z ∈ ((chartAt (Eucl 2) p).symm.trans (chartAt (Eucl 2) q)).source) :
    ∃ c : Eucl 2, ((chartAt (Eucl 2) q) ∘ (chartAt (Eucl 2) p).symm) =ᶠ[𝓝 z]
      fun t => t + c := by
  exact LiftedCharts.transition (fun p q z hz =>
    FlatQuotient.chart_transition _ _ (separated _ _ (plane_separation n))
      (openQuotient _).continuous (openQuotient _).isOpenMap (radius_pos n) p q hz) p q z hz

local instance : IsManifold (𝓡 3) ∞ Ambient.{u} :=
  TranslationCharts.smooth (fun _ he => he) ambient_transition

local instance (n : ℕ) : IsManifold (𝓡 2) ∞ (Slice.{v} n) :=
  TranslationCharts.smooth (fun _ he => he) (slice_transition n)

local instance : RiemannianBundle (fun p : Ambient.{u} => TangentSpace (𝓡 3) p) :=
  ⟨(TranslationCharts.metric ambient_transition).toRiemannianMetric⟩

local instance : IsContMDiffRiemannianBundle (𝓡 3) ∞ (Eucl 3)
    (fun p : Ambient.{u} => TangentSpace (𝓡 3) p) :=
  (inferInstance : letI : RiemannianBundle (fun p : Ambient.{u} => TangentSpace (𝓡 3) p) :=
    ⟨(TranslationCharts.metric ambient_transition).toRiemannianMetric⟩
    IsContMDiffRiemannianBundle (𝓡 3) ∞ (Eucl 3) (fun p : Ambient.{u} => TangentSpace (𝓡 3) p))

local instance : IsContinuousRiemannianBundle (Eucl 3)
    (fun p : Ambient.{u} => TangentSpace (𝓡 3) p) := by
  let g := TranslationCharts.metric (M := Ambient.{u}) ambient_transition
  exact ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩

local instance : EMetricSpace Ambient.{u} := EMetricSpace.ofRiemannianMetric (𝓡 3) _

local instance : IsRiemannianManifold (𝓡 3) Ambient.{u} := ⟨fun _ _ => rfl⟩

theorem compact_torus (n : ℕ) : CompactSpace (Slice.{v} n) := by
  haveI (i : Fin 2) : Fact (0 < plane n i) := ⟨plane_pos n i⟩
  have h : CompactSpace (Torus n) :=
    (PiLp.homeomorph 2 (fun i => AddCircle (plane n i))).symm.compactSpace
  exact (Homeomorph.ulift.symm : Torus n ≃ₜ Slice.{v} n).compactSpace

theorem connected_torus (n : ℕ) : ConnectedSpace (Slice.{v} n) := by
  have h : ConnectedSpace (Torus n) :=
    (PiLp.homeomorph 2 (fun i => AddCircle (plane n i))).symm.surjective.connectedSpace
      (PiLp.homeomorph 2 (fun i => AddCircle (plane n i))).symm.continuous
  exact (Homeomorph.ulift.symm : Torus n ≃ₜ Slice.{v} n).surjective.connectedSpace
    (Homeomorph.ulift.symm : Torus n ≃ₜ Slice.{v} n).continuous

def component (n : ℕ) (x : Cylinder n) : Ambient.{u} := ULift.up (Sigma.mk n x)

theorem component_open (n : ℕ) : IsOpenEmbedding (component.{u} n) :=
  Homeomorph.ulift.symm.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk

theorem component_closed (n : ℕ) : IsClosed (range (component.{u} n)) := by
  rw [show component.{u} n = ULift.up ∘ Sigma.mk n from rfl, range_comp]
  exact Homeomorph.ulift.symm.isClosedMap _ IsClosedEmbedding.sigmaMk.isClosed_range

def cover (n : ℕ) (a : Eucl 3) : Ambient.{u} := component n (proj (space n) a)

theorem cover_chart (n : ℕ) (a z : Eucl 3) :
    (extChartAt (𝓡 3) (cover.{u} n a)).symm z = cover n (a + z) := by
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  change (LiftedCharts.chart (cover.{u} n a)).symm z = _
  simp only [LiftedCharts.chart, DisjointCharts.chart, cover, component,
    OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_apply, ULift.down_up]
  change component n (proj (space n) a + proj (space n) z) = _
  rw [← map_add]
  rfl

theorem cover_sep (n : ℕ) (a b : Eucl 3) (h : cover.{u} n a = cover n b)
    (hd : dist a b < radius n) : a = b :=
  separated _ _ (space_separation n) _ _ ((component_open n).injective h) hd

theorem cover_center (n : ℕ) (a : Eucl 3) :
    extChartAt (𝓡 3) (cover.{u} n a) (cover n a) = 0 := by
  have ht : (0 : Eucl 3) ∈ (extChartAt (𝓡 3) (cover.{u} n a)).target := by
    rw [extChartAt_target, modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id_eq]
    change (0 : Eucl 3) ∈ Metric.ball 0 (radius n / 2)
    exact Metric.mem_ball_self (half_pos (radius_pos n))
  simpa only [cover_chart, add_zero] using
    (extChartAt (𝓡 3) (cover.{u} n a)).right_inv ht

theorem cover_smooth (n : ℕ) : ContMDiff (𝓡 3) (𝓡 3) 1 (cover.{u} n) := by
  intro a
  have heq : cover.{u} n = fun b =>
      (extChartAt (𝓡 3) (cover n a)).symm (b - a) := by
    funext b
    rw [cover_chart, add_comm a, sub_add_cancel]
  rw [heq]
  apply ContMDiffAt.comp a _ ((contMDiff_id.sub contMDiff_const).contMDiffAt)
  rw [id_eq, sub_self, ← cover_center n a]
  exact (contMDiffOn_extChartAt_symm _ _ (mem_extChartAt_target _)).contMDiffAt
    (extChartAt_target_mem_nhds _)

def heightZero (n : ℕ) (x : Torus n) : Cylinder n :=
  WithLp.toLp 2 (Fin.cases (motive := fun i => AddCircle (space n i)) 0 (fun i => x i))

theorem heightZero_isometry (n : ℕ) : Isometry (heightZero n) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2, Fin.sum_univ_succ]
  change √(dist (0 : AddCircle (0 : ℝ)) 0 ^ 2 + ∑ i : Fin 2, dist (x i) (y i) ^ 2) =
    √(∑ i : Fin 2, dist (x i) (y i) ^ 2)
  simp

local instance euclTwoHaar : (Measure.hausdorffMeasure ((2 : ℕ) : ℝ) : Measure (Eucl 2)).IsAddHaarMeasure := by
  have h : Module.finrank ℝ (Eucl 2) = 2 := by simp
  rw [← h]
  infer_instance

def hausdorffConstant : ℝ≥0∞ :=
  (Fintype.card (Fin 2 → Bool) : ℝ≥0∞) *
    (Measure.addHaarScalarFactor (Measure.hausdorffMeasure ((2 : ℕ) : ℝ) : Measure (Eucl 2)) volume : ℝ≥0∞) *
    ENNReal.ofReal (1 / 4)

theorem torus_area (n : ℕ) :
    Measure.hausdorffMeasure ((2 : ℕ) : ℝ) (univ : Set (Torus n)) = hausdorffConstant := by
  refine (torus_hausdorff (plane n) (plane_pos n)).trans ?_
  rw [Fin.prod_univ_two]
  change _ * (ENNReal.ofReal (major n / 2) * ENNReal.ofReal (minor n / 2)) = _
  rw [← ENNReal.ofReal_mul (half_pos (major_pos n)).le,
    show major n / 2 * (minor n / 2) = 1 / 4 by
      rw [div_mul_div_comm, show major n * minor n = 1 by exact mul_inv_cancel₀ (major_pos n).ne']
      norm_num]
  rfl

local instance : ChartedSpace (Eucl (2 + 1)) Ambient.{u} :=
  (inferInstance : ChartedSpace (Eucl 3) Ambient.{u})

local instance : RiemannianBundle (fun p : Ambient.{u} => TangentSpace (𝓡 (2 + 1)) p) :=
  (inferInstance : RiemannianBundle (fun p : Ambient.{u} => TangentSpace (𝓡 3) p))

theorem constant_chartMetric (p : Ambient.{u}) (a b : Eucl 3) :
    (fun z => chartMetric (m := 2) p z a b) =ᶠ[𝓝 (extChartAt (𝓡 3) p p)]
      fun _ => chartMetric (m := 2) p (extChartAt (𝓡 3) p p) a b := by
  let e := extChartAt (𝓡 3) p
  have hpoint : e p ∈ e.target := e.map_source (mem_extChartAt_source p)
  filter_upwards [(isOpen_extChartAt_target p).mem_nhds hpoint] with z hz
  let D (w : Eucl 3) := mfderiv (𝓡 3) (𝓡 3) e.symm w
  change inner ℝ (D z a) (D z b) = inner ℝ (D (e p) a) (D (e p) b)
  have hzD : D z = ContinuousLinearMap.id ℝ (Eucl 3) :=
    TranslationCharts.derivative_inverse_chart ambient_transition p z hz
  have hpD : D (e p) = ContinuousLinearMap.id ℝ (Eucl 3) :=
    TranslationCharts.derivative_inverse_chart ambient_transition p (e p) hpoint
  rw [hzD, hpD]
  rfl

theorem cover_derivative (n : ℕ) (a v : Eucl 3) :
    ‖mfderiv (𝓡 3) (𝓡 3) (cover.{u} n) a v‖ₑ = ‖v‖ₑ := by
  let e := extChartAt (𝓡 3) (cover.{u} n a)
  let h := fun b : Eucl 3 => b - a
  have hh : h a = 0 := sub_self _
  have heq : cover.{u} n = e.symm ∘ h := by
    funext b
    change cover n b = e.symm (b - a)
    rw [cover_chart, add_comm a, sub_add_cancel]
  have ht : (0 : Eucl 3) ∈ e.target := by
    rw [← cover_center n a]
    exact mem_extChartAt_target _
  have hm : MDifferentiableAt (𝓡 3) (𝓡 3) e.symm (h a) := by
    rw [hh]
    exact ((contMDiffOn_extChartAt_symm (cover n a) _ ht).contMDiffAt
      (extChartAt_target_mem_nhds' ht)).mdifferentiableAt one_ne_zero
  have hhDiff : Differentiable ℝ h := differentiable_id.sub_const _
  rw [heq, mfderiv_comp a hm hhDiff.differentiableAt.mdifferentiableAt, hh,
    TranslationCharts.derivative_inverse_chart ambient_transition _ _ ht,
    mfderiv_eq_fderiv]
  have hd : fderiv ℝ h a = ContinuousLinearMap.id ℝ (Eucl 3) := by
    change fderiv ℝ (fun b : Eucl 3 => id b - a) a = _
    rw [fderiv_sub_const, fderiv_id]
  rw [hd]
  change ‖(show TangentSpace (𝓡 3) (cover.{u} n a) from v)‖ₑ = ‖v‖ₑ
  exact TranslationCharts.enorm_metric ambient_transition _ v

theorem cover_lift (n : ℕ) (x y : Cylinder n)
    (γ : Path (component.{u} n x) (component n y))
    (hγ : ContMDiff (𝓡∂ 1) (𝓡 3) 1 γ) :
    ∃ Γ : C(unitInterval, Eucl 3), cover n ∘ Γ = γ ∧
      ContMDiff (𝓡∂ 1) (𝓡 3) 1 Γ ∧
      proj (space n) (Γ 0) = x ∧ proj (space n) (Γ 1) = y := by
  have hrange : range γ ⊆ range (component.{u} n) :=
    (isPreconnected_range γ.continuous).subset_isClopen
      ⟨component_closed n, (component_open n).isOpen_range⟩
      ⟨component n x, ⟨0, γ.source⟩, mem_range_self x⟩
  let γ₀ : unitInterval → Cylinder n := invFun (component.{u} n) ∘ γ
  have hcomp : component.{u} n ∘ γ₀ = γ :=
    funext fun t => invFun_eq (hrange (mem_range_self t))
  have hcont : Continuous γ₀ := (component_open n).isEmbedding.continuous_iff.2
    (hcomp ▸ γ.continuous)
  obtain ⟨a, ha⟩ := (openQuotient (space n)).surjective x
  have h₀ : γ₀ 0 = proj (space n) a := by
    apply (component_open n).injective
    exact (congrFun hcomp 0).trans (γ.source.trans (congrArg (component n) ha.symm))
  have hc := FlatDistance.covering _ (openQuotient (space n)) (radius_pos n)
    (separated _ _ (space_separation n))
  obtain ⟨Γ, hΓ, hΓ₀⟩ := hc.exists_path_lifts ⟨γ₀, hcont⟩ a h₀
  have hcover : cover.{u} n ∘ Γ = γ := by
    funext t
    exact (congrArg (component n) (congrFun hΓ t)).trans (congrFun hcomp t)
  refine ⟨Γ, hcover, FlatDistance.smooth_lift (cover n) _ (radius_pos n)
    (cover_sep n) (cover_chart n) (cover_center n) γ hγ Γ hcover, ?_, ?_⟩
  · rw [hΓ₀, ha]
  · apply (component_open n).injective
    exact (congrFun hcover 1).trans γ.target

theorem component_isometry (n : ℕ) : Isometry (component.{u} n) := by
  intro x y
  refine (IsRiemannianManifold.out («I» := 𝓡 3) _ _).trans ?_
  apply FlatDistance.edist_eq (cover n) (proj (space n)) (component n) rfl
  · intro a b
    simpa only [edist_dist] using ENNReal.ofReal_le_ofReal (dist_le (space n) a b)
  · intro a b
    obtain ⟨z, w, hz, hw, hzw⟩ := exists_shortest_representative (space n) a b
    exact ⟨z, w, hz, hw, by simp only [edist_dist, hzw]⟩
  · exact cover_smooth n
  · exact cover_derivative n
  · exact cover_lift n

def addHeight : (Eucl 2 × ℝ) ≃L[ℝ] Eucl 3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (Fin.cons x.2 (fun i => x.1 i))
      invFun := fun x => (WithLp.toLp 2 (fun i => x i.succ), x 0)
      left_inv := by intro x; ext i <;> rfl
      right_inv := by
        intro x
        ext i
        exact Fin.cases rfl (fun _ => rfl) i
      map_add' := by
        intro x y
        ext i
        exact Fin.cases rfl (fun _ => rfl) i
      map_smul' := by
        intro c x
        ext i
        exact Fin.cases rfl (fun _ => rfl) i }

def planeInclusion : Eucl 2 →L[ℝ] Eucl 3 :=
  addHeight.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Eucl 2) ℝ)

theorem norm_planeInclusion (z : Eucl 2) : ‖planeInclusion z‖ = ‖z‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
  change √(‖(0 : ℝ)‖ ^ 2 + ∑ i : Fin 2, ‖z i‖ ^ 2) = √(∑ i : Fin 2, ‖z i‖ ^ 2)
  simp

def incl (n : ℕ) (x : Slice.{v} n) : Ambient.{u} :=
  component n (heightZero n x.down)

theorem incl_chart_inv (n : ℕ) (x : Slice.{v} n) (z : Eucl 2) :
    incl.{u, v} n ((extChartAt (𝓡 2) x).symm z) =
      (extChartAt (𝓡 3) (incl n x)).symm (planeInclusion z) := by
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  change incl n ((LiftedCharts.chart x).symm z) =
    (LiftedCharts.chart (incl n x)).symm (planeInclusion z)
  change component n (heightZero n (x.down + proj (plane n) z)) =
    component n (heightZero n x.down + proj (space n) (planeInclusion z))
  congr 1
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · change (0 : AddCircle (0 : ℝ)) = 0 + ((0 : ℝ) : AddCircle (0 : ℝ))
    simp
  · rfl

theorem slice_target (n : ℕ) (x : Slice.{v} n) :
    (extChartAt (𝓡 2) x).target = Metric.ball 0 (radius n / 2) := by
  rw [extChartAt_target, modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id_eq]
  rfl

theorem component_target (n : ℕ) (x : Cylinder n) :
    (extChartAt (𝓡 3) (component.{u} n x)).target = Metric.ball 0 (radius n / 2) := by
  rw [extChartAt_target, modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id_eq]
  rfl

theorem planeInclusion_mem_target (n : ℕ) (x : Slice.{v} n) (z : Eucl 2)
    (hz : z ∈ (extChartAt (𝓡 2) x).target) :
    planeInclusion z ∈ (extChartAt (𝓡 3) (incl.{u, v} n x)).target := by
  rw [slice_target, Metric.mem_ball, dist_zero_right] at hz
  rw [incl, component_target, Metric.mem_ball, dist_zero_right, norm_planeInclusion]
  exact hz

theorem incl_chart (n : ℕ) (x : Slice.{v} n) (z : Eucl 2)
    (hz : z ∈ (extChartAt (𝓡 2) x).target) :
    extChartAt (𝓡 3) (incl.{u, v} n x) (incl n ((extChartAt (𝓡 2) x).symm z)) =
      planeInclusion z := by
  rw [incl_chart_inv, (extChartAt (𝓡 3) (incl n x)).right_inv
    (planeInclusion_mem_target n x z hz)]

theorem incl_embedding (n : ℕ) : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (incl.{u, v} n) := by
  have htop : IsEmbedding (incl.{u, v} n) :=
    (component_open n).isEmbedding.comp
      ((heightZero_isometry n).isEmbedding.comp Homeomorph.ulift.isEmbedding)
  have himm : IsImmersionOfComplement ℝ (𝓡 2) (𝓡 3) ∞ (incl.{u, v} n) := by
    intro x
    apply IsImmersionAtOfComplement.mk_of_continuousAt htop.continuous.continuousAt
      addHeight (chartAt (Eucl 2) x) (chartAt (Eucl 3) (incl n x))
      (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas (incl n x))
    exact fun z hz => incl_chart n x z hz
  exact ⟨himm.isImmersion, htop⟩

theorem incl_affine (n : ℕ) (x : Slice.{v} n) :
    ∃ (L : Eucl 2 →L[ℝ] Eucl 3) (c : Eucl 3),
      (fun z => extChartAt (𝓡 3) (incl.{u, v} n x)
        (incl n ((extChartAt (𝓡 2) x).symm z))) =ᶠ[𝓝 (extChartAt (𝓡 2) x x)]
        fun z => L z + c := by
  refine ⟨planeInclusion, 0, ?_⟩
  filter_upwards [extChartAt_target_mem_nhds x] with z hz
  simpa only [add_zero] using incl_chart n x z hz

local instance : MeasurableSpace Ambient.{u} := borel _
local instance : BorelSpace Ambient.{u} := ⟨rfl⟩
local instance : SecondCountableTopology Ambient.{u} :=
  (Homeomorph.ulift : Ambient.{u} ≃ₜ (Σ n, Cylinder n)).secondCountableTopology

local instance (n : ℕ) : MeasurableSpace (Slice.{v} n) := borel _
local instance (n : ℕ) : BorelSpace (Slice.{v} n) := ⟨rfl⟩
local instance (n : ℕ) : SecondCountableTopology (Slice.{v} n) :=
  (Homeomorph.ulift : Slice.{v} n ≃ₜ Torus n).secondCountableTopology
local instance (n : ℕ) : CompactSpace (Slice.{v} n) := compact_torus n
local instance (n : ℕ) : ConnectedSpace (Slice.{v} n) := connected_torus n

def commonArea : ℝ :=
  ((volume (Metric.ball (0 : Eucl 2) (1 / 2))) * hausdorffConstant).toReal

theorem incl_area (n : ℕ) :
    (hausdorffArea 2 Ambient.{u} (range (incl.{u, v} n))).toReal = commonArea := by
  have hiso := (component_isometry.{u} n).comp (heightZero_isometry n)
  have hr : range (incl.{u, v} n) = (component n ∘ heightZero n) '' univ := by
    rw [image_univ]
    change range ((component.{u} n ∘ heightZero n) ∘ (ULift.down : Slice.{v} n → Torus n)) = _
    exact ULift.down_surjective.range_comp _
  rw [hr, hausdorffArea, Measure.smul_apply, smul_eq_mul,
    hiso.hausdorffMeasure_image (.inl (by norm_num)) univ, torus_area]
  rfl

theorem incl_separated (n : ℕ) :
    ∃ x y : Slice.{v} n, (n : ℝ≥0∞) ≤ edist (incl.{u, v} n x) (incl n y) := by
  let x : Torus n := proj (plane n) (WithLp.toLp 2 ![major n / 2, 0])
  let y : Torus n := proj (plane n) 0
  refine ⟨ULift.up x, ULift.up y, ?_⟩
  change (n : ℝ≥0∞) ≤ edist
    (component n (heightZero n x)) (component n (heightZero n y))
  rw [component_isometry n |>.edist_eq, heightZero_isometry n |>.edist_eq, edist_dist]
  have hc : dist (x 0) (y 0) = major n / 2 := by
    change dist (((major n / 2 : ℝ) : AddCircle (major n))) ((0 : ℝ) : AddCircle (major n)) = _
    rw [coordinate_dist (.inr ?_), Real.dist_eq, sub_zero, abs_of_nonneg (half_pos (major_pos n)).le]
    rw [sub_zero, abs_of_nonneg (half_pos (major_pos n)).le, abs_of_pos (major_pos n)]
  have hd : (n : ℝ) ≤ dist x y := by
    have h := PiLp.dist_apply_le x y 0
    rw [hc] at h
    unfold major at h
    linarith
  simpa using ENNReal.ofReal_le_ofReal hd

private theorem flatSlices : Nonempty FlatSlices.{u, v} := by
  exact ⟨{ Ambient := Ambient.{u}
           Slice := Slice.{v}
           incl := incl
           embedding := incl_embedding
           area := commonArea
           area_eq := incl_area
           separated := incl_separated
           constant_metric := fun n x => constant_chartMetric (incl n x)
           affine_incl := incl_affine }⟩

end FlatTori

private theorem separated_ediam {X : Type*} [EMetricSpace X] {s : Set X}
    (hs : IsCompact s) (hc : IsPreconnected s) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (n : ℕ) (hxy : (n : ℝ≥0∞) ≤ edist x y) : (n : ℝ) ≤ (Metric.ediam s).toReal := by
  have hball : s ⊆ Metric.eball x ⊤ :=
    hc.subset_isClopen ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
      ⟨x, hx, Metric.mem_eball_self ENNReal.zero_lt_top⟩
  obtain ⟨z, hz, hzmax⟩ := hs.exists_isMaxOn ⟨x, hx⟩
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hfinite : Metric.ediam s ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨(hball hz).ne, (hball hz).ne⟩)
      (Metric.ediam_le ?_)
    intro a ha b hb
    exact (edist_triangle a x b).trans
      (add_le_add (hzmax ha) (edist_comm x b ▸ hzmax hb))
  have hdiam : (n : ℝ≥0∞) ≤ Metric.ediam s :=
    hxy.trans (Metric.edist_le_ediam_of_mem hx hy)
  simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hfinite hdiam

set_option maxHeartbeats 1200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478725.main) := by
  intro h
  obtain ⟨W⟩ := FlatTori.flatSlices
  letI := W.ambientMetric
  letI := W.ambientCountable
  letI := W.ambientMeasurable
  letI := W.ambientBorel
  letI := W.ambientChart
  letI := W.ambientSmooth
  letI := W.ambientBundle
  letI := W.ambientSmoothBundle
  letI := W.ambientRiemannian
  obtain ⟨C, F, _, hbound⟩ := h 2 (by decide) W.Ambient
  obtain ⟨n, hn⟩ := exists_nat_gt (F W.area)
  letI := W.sliceTopo n
  letI := W.sliceT2 n
  letI := W.sliceCountable n
  letI := W.sliceMeasurable n
  letI := W.sliceBorel n
  letI := W.sliceCompact n
  letI := W.sliceConnected n
  letI := W.sliceChart n
  letI := W.sliceSmooth n
  have hcurv (x : W.Slice n) : meanCurvatureNorm (m := 2) (W.incl n) x = 0 := by
    obtain ⟨L, c, hc⟩ := W.affine_incl n x
    exact curvature_of_affine_chart _ _ (W.constant_metric n x) L c hc
  have hupper := hbound (W.Slice n) (W.incl n) (W.embedding n)
  simp only [hcurv, show (0 : ℝ) ^ 2 = 0 by norm_num, integral_zero, mul_zero,
    zero_add, W.area_eq n] at hupper
  have hcontinuous := (W.embedding n).contMDiff.continuous
  obtain ⟨x, y, hxy⟩ := W.separated n
  have hlower : (n : ℝ) ≤ (Metric.ediam (range (W.incl n))).toReal := by
    exact separated_ediam (isCompact_range hcontinuous) (isPreconnected_range hcontinuous)
      (mem_range_self x) (mem_range_self y) n hxy
  exact (not_lt_of_ge (hlower.trans hupper)) hn
