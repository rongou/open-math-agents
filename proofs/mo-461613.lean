import OMAStatements.S_mo_461613
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A Riemannian counterexample to local continuous midpoint selection

Source: https://mathoverflow.net/questions/461613
Credit: @lzhzju

Choose a continuous surjection h from a Cantor set of equatorial directions
onto the unit interval. Join the north pole at height zero to the south pole
at height h(u) along the meridian of direction u with height increasing
linearly. Their union is compact and is the zero set of a smooth penalty b.

In a stereographic chart, give the three-dimensional manifold the metric
induced by the graph of b. The map taking colatitude, height and penalty
into Euclidean three-space contracts intrinsic distance. Each chosen
meridian realizes equality and is a constant-speed minimizing segment.
Every minimizing midpoint projects to the midpoint of the calibrated
straight segment. Its penalty is zero, so it lies over an equatorial
direction u with h(u) equal to the endpoint parameter. A continuous choice
on a nondegenerate interval would therefore give a nonconstant continuous
map from that interval into the Cantor set.
-/

namespace MidpointCantor

open Set Function
open scoped ContDiff

abbrev Directions := ℕ → Bool

theorem no_local_right_inverse (h : Directions → unitInterval)
    (f : unitInterval → Directions) {a b : unitInterval} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hr : ∀ t ∈ Icc a b, h (f t) = t) : False := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hs : (f '' Icc a b).Subsingleton := (isPreconnected_Icc.image f hf).subsingleton
  have eq := hs (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  exact hab.ne ((hr a ha).symm.trans ((congrArg h eq).trans (hr b hb)))

theorem exists_graph : ∃ h : Directions → unitInterval, Continuous h ∧ Surjective h :=
  exists_nat_bool_continuous_surjective_of_compact unitInterval

noncomputable def angleCode (u : Directions) : ℝ := (cantorSetHomeomorphNatToBool.symm u : ℝ)

theorem angleCode_continuous : Continuous angleCode :=
  continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous

theorem angleCode_injective : Injective angleCode :=
  Subtype.val_injective.comp cantorSetHomeomorphNatToBool.symm.injective

/-- Rational coordinates on the unit equator, with the original code recovered
by y/(1+x). -/
noncomputable def equator (u : Directions) : ℝ × ℝ :=
  let c := angleCode u
  ((1 - c ^ 2) / (1 + c ^ 2), 2 * c / (1 + c ^ 2))

theorem equator_unit (u : Directions) : (equator u).1 ^ 2 + (equator u).2 ^ 2 = 1 := by
  have hn : 0 < 1 + (angleCode u) ^ 2 := by positivity
  dsimp [equator]
  field_simp
  ring

theorem equator_continuous : Continuous equator := by
  unfold equator
  have hc := angleCode_continuous
  fun_prop (disch := intro x; positivity)

theorem equator_injective : Injective equator := by
  have recover (u : Directions) : (equator u).2 / (1 + (equator u).1) = angleCode u := by
    have hn : 0 < 1 + angleCode u ^ 2 := by positivity
    dsimp [equator]
    field_simp
    ring
  intro u v he
  apply angleCode_injective
  rw [← recover u, ← recover v, he]

abbrev Ambient := ℝ × ℝ × ℝ × ℝ

noncomputable def tracePoint (h : Directions → unitInterval) (p : Directions × unitInterval) :
    Ambient :=
  let θ := Real.pi * (p.2 : ℝ)
  (Real.sin θ * (equator p.1).1, Real.sin θ * (equator p.1).2, Real.cos θ,
    (p.2 : ℝ) * (h p.1 : ℝ))

theorem trace_continuous {h : Directions → unitInterval} (hh : Continuous h) :
    Continuous (tracePoint h) := by
  unfold tracePoint
  have he := equator_continuous
  fun_prop

theorem trace_closed {h : Directions → unitInterval} (hh : Continuous h) :
    IsClosed (range (tracePoint h)) :=
  (isCompact_range (trace_continuous hh)).isClosed

noncomputable def midpoint (u : Directions) (t : unitInterval) : Ambient :=
  ((equator u).1, (equator u).2, 0, (t : ℝ) / 2)

theorem midpoint_in_trace_iff (h : Directions → unitInterval) (u : Directions)
    (t : unitInterval) : midpoint u t ∈ range (tracePoint h) ↔ h u = t := by
  constructor
  · rintro ⟨⟨v, s⟩, he⟩
    have hcos : Real.cos (Real.pi * (s : ℝ)) = 0 :=
      congrArg (fun q : Ambient => q.2.2.1) he
    have htheta : Real.pi * (s : ℝ) = Real.pi / 2 := by
      rw [← Real.arccos_cos (mul_nonneg Real.pi_pos.le s.2.1)
        (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr s.2.2)]), hcos, Real.arccos_zero]
    have htime : (s : ℝ) = 1 / 2 := by
      apply (mul_left_cancel₀ Real.pi_ne_zero)
      nlinarith [htheta]
    have heq : equator v = equator u := by
      have hxy := congrArg (fun q : Ambient => (q.1, q.2.1)) he
      simpa only [tracePoint, midpoint, htheta, Real.sin_pi_div_two, one_mul,
        Prod.mk.eta] using hxy
    have huv := equator_injective heq
    have hheight : (s : ℝ) * (h v : ℝ) = (t : ℝ) / 2 :=
      congrArg (fun q : Ambient => q.2.2.2) he
    rw [htime, huv] at hheight
    apply Subtype.ext
    linarith
  · intro hut
    refine ⟨(u, OMA.S_mo_461613.half), ?_⟩
    have hangle : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    simp only [tracePoint, midpoint, OMA.S_mo_461613.half, hangle, Real.sin_pi_div_two,
      Real.cos_pi_div_two, one_mul, hut]
    congr 1
    ring

theorem midpoints_cannot_vary_continuously (h : Directions → unitInterval)
    (u : unitInterval → Directions) {a b : unitInterval} (hab : a < b)
    (htrace : ∀ t ∈ Icc a b, midpoint (u t) t ∈ range (tracePoint h))
    (hcont : ContinuousOn (fun t => midpoint (u t) t) (Icc a b)) : False := by
  have hcoord : Continuous (fun q : Ambient => (q.1, q.2.1)) := by fun_prop
  have he : Topology.IsEmbedding equator :=
    (equator_continuous.isClosedEmbedding equator_injective).isEmbedding
  have hu : ContinuousOn u (Icc a b) := he.continuousOn_iff.mpr (hcoord.comp_continuousOn hcont)
  exact no_local_right_inverse h u hab hu (fun t ht => (midpoint_in_trace_iff h _ _).mp (htrace t ht))

/-- A smooth nonnegative penalty with the exact prescribed zero set. -/
theorem smooth_penalty {h : Directions → unitInterval} (hh : Continuous h) :
    ∃ b : Ambient → ℝ, ContDiff ℝ ∞ b ∧ (∀ x, 0 ≤ b x) ∧
      ∀ x, b x = 0 ↔ x ∈ range (tracePoint h) := by
  obtain ⟨b, hb, hsmooth, hr⟩ :=
    (trace_closed hh).isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  refine ⟨b, hsmooth, fun x => (hr (mem_range_self x)).1, ?_⟩
  intro x
  have hiff : b x ≠ 0 ↔ x ∉ range (tracePoint h) := Set.ext_iff.mp hb x
  exact not_iff_not.mp (by simpa using hiff)

end MidpointCantor

namespace MidpointCalibration

open Set MeasureTheory Manifold Bundle Bornology Filter
open scoped ContDiff ENNReal Manifold Topology

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def pullForm (A : E →L[ℝ] V) : E →L[ℝ] E →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ E V ℝ).flip A).comp ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).comp A))

theorem form_smooth (L : E → E →L[ℝ] V) (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (fun x => pullForm (L x)) := by
  exact ((ContinuousLinearMap.compL ℝ E V ℝ).flip.contDiff.comp hL).clm_comp
    (show ContDiff ℝ ∞ (fun x => (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).comp (L x)) from
      contDiff_const.clm_comp hL)

/-- The pullback of the Euclidean metric by a smooth immersion in a vector-space chart. -/
noncomputable def immersionMetric (L : E → E →L[ℝ] V) (hL : ContDiff ℝ ∞ L)
    (hi : ∀ x, Function.Injective (L x)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ,E) x) where
  inner x := (pullForm (E := E) (V := V) (L x) : E →L[ℝ] E →L[ℝ] ℝ)
  symm x v w := real_inner_comm _ _
  pos x v hv := real_inner_self_pos.mpr (fun h => hv ((hi x) (h.trans (map_zero (L x)).symm)))
  isVonNBounded x := by
    change IsVonNBounded ℝ {v : E | inner ℝ (L x v) (L x v) < 1}
    obtain ⟨K,hK,hbound⟩ := (L x).toLinearMap.injective_iff_antilipschitz.mp (hi x)
    apply IsVonNBounded.subset (s₂ := Metric.ball (0 : E) (K : ℝ)) _ (NormedSpace.isVonNBounded_ball ℝ E _)
    intro v hv
    change inner ℝ (L x v) (L x v) < 1 at hv
    rw [real_inner_self_eq_norm_sq] at hv
    have hv' : ‖L x v‖ < 1 := by nlinarith [norm_nonneg (L x v),sq_nonneg (‖L x v‖-1)]
    have hh := hbound.le_mul_dist v 0
    simp only [LinearMap.coe_coe, map_zero, dist_zero_right] at hh
    rw [Metric.mem_ball, dist_zero_right]
    exact hh.trans_lt (by simpa using mul_lt_mul_of_pos_left hv' (show 0 < (K : ℝ) from hK))
  contMDiff := by
    intro x
    apply (contMDiffAt_section (IB := 𝓘(ℝ,E)) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : E => TangentSpace 𝓘(ℝ,E) y →L[ℝ] TangentSpace 𝓘(ℝ,E) y →L[ℝ] ℝ)
      (s := fun y => pullForm (E := E) (V := V) (L y)) x).mpr
    have hc := (contMDiff_iff_contDiff.mpr (form_smooth L hL)).contMDiffAt (x := x)
    convert! hc using 1
    ext y v w
    change ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ,E)) (E →L[ℝ] ℝ)
      (fun z : E => TangentSpace 𝓘(ℝ,E) z →L[ℝ] ℝ) x y x y (pullForm (E := E) (V := V) (L y)) v w = _
    have hm : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).baseSet := by
      change y ∈ (Set.univ : Set E)
      exact Set.mem_univ y
    have ht : y ∈ (trivializationAt ℝ (Bundle.Trivial E ℝ) x).baseSet := by simp
    have he := inCoordinates_apply_eq₂ (𝕜 := ℝ) (ϕ := pullForm (E := E) (V := V) (L y))
      (v := v) (w := w) hm hm ht
    have hs (z : E) : (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).symm y z = z := by
      have hback := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).symmL_apply (R := ℝ) hm z
      have hid := congrArg (fun A : E →L[ℝ] E => A z) (TangentBundle.symmL_model_space (𝕜 := ℝ) x y)
      exact hback.symm.trans hid
    apply he.trans
    simp [hs] <;> rfl

theorem immersion_enorm (L : E → E →L[ℝ] V) (hL : ContDiff ℝ ∞ L)
    (hi : ∀ x, Function.Injective (L x)) :
    letI : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ,E) x) := ⟨(immersionMetric L hL hi).toRiemannianMetric⟩
    ∀ (x : E) (v : TangentSpace 𝓘(ℝ,E) x), ‖v‖ₑ = ‖L x (v : E)‖ₑ := by
  letI : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ,E) x) := ⟨(immersionMetric L hL hi).toRiemannianMetric⟩
  intro x v
  apply enorm_eq_iff_norm_eq.mpr
  rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner]
  rfl

section
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- A smooth map with norm-nonincreasing differential is distance-nonincreasing
from the Riemannian length metric. -/
theorem short_calibration (P : M → V) (hP : ContMDiff I 𝓘(ℝ,V) 1 P)
    (hshort : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I 𝓘(ℝ,V) P x v‖ₑ ≤ ‖v‖ₑ) (x y : M) :
    edist (P x) (P y) ≤ riemannianEDist I x y := by
  rw [riemannianEDist]
  apply le_iInf₂
  intro γ hγ
  let δ : Path (P x) (P y) := γ.map hP.continuous
  have hd : CMDiff 1 δ := hP.comp hγ
  have ha : edist (P x) (P y) ≤ ∫⁻ t, ‖mfderiv% δ t 1‖ₑ := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ,V)), riemannianEDist]
    exact biInf_le _ hd
  apply ha.trans (lintegral_mono ?_)
  intro t
  change ‖(mfderiv% (P ∘ γ) t) 1‖ₑ ≤ ‖(mfderiv% γ t) 1‖ₑ
  rw [mfderiv_comp t (hP.mdifferentiableAt one_ne_zero) (hγ.mdifferentiableAt one_ne_zero)]
  exact hshort _ _
end

theorem midpoint_forced {M : Type} [EMetricSpace M] (P : M → V)
    (hP : ∀ a b, edist (P a) (P b) ≤ edist a b) {x y : M}
    (heq : edist x y = edist (P x) (P y)) {γ : Path x y} (hγ : OMA.S_mo_461613.IsSegment γ) :
    P (γ OMA.S_mo_461613.half) = midpoint ℝ (P x) (P y) := by
  let m := γ OMA.S_mo_461613.half
  let d := dist (P x) (P y)
  have hh : 0 ≤ d/2 := div_nonneg dist_nonneg (by norm_num)
  have hx : edist x m = ENNReal.ofReal (d/2) := by
    have h := hγ.2 0 OMA.S_mo_461613.half
    rw [heq,edist_dist] at h
    simpa [m,d,OMA.S_mo_461613.half,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),div_eq_inv_mul] using h
  have hy : edist m y = ENNReal.ofReal (d/2) := by
    have h := hγ.2 OMA.S_mo_461613.half 1
    rw [heq,edist_dist] at h
    have hhalf : |(OMA.S_mo_461613.half : ℝ)-(↑(1 : unitInterval) : ℝ)| = 1/2 := by norm_num [OMA.S_mo_461613.half]
    rw [hhalf,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)] at h
    simpa only [m,d,Path.target,one_div,inv_mul_eq_div] using h
  have h₁ := hP x m
  have h₂ := hP m y
  rw [hx,edist_dist,ENNReal.ofReal_le_ofReal_iff hh] at h₁
  rw [hy,edist_dist,ENNReal.ofReal_le_ofReal_iff hh] at h₂
  have htri := dist_triangle (P x) (P m) (P y)
  change d ≤ _ at htri
  change P m = midpoint ℝ (P x) (P y)
  apply eq_midpoint_of_dist_eq_half <;> change _ = d/2 <;> linarith

end MidpointCalibration

namespace MidpointStereo

open MidpointCantor Set Filter Function
open scoped ContDiff Topology

abbrev Domain := ℝ × ℝ × ℝ
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def den (x : Domain) := 1+x.1^2+x.2.1^2
theorem den_pos (x : Domain) : 0 < den x := by unfold den; positivity

/-- Inverse stereographic coordinates on the sphere, together with height. -/
noncomputable def physical (x : Domain) : Ambient :=
  ((1-x.1^2-x.2.1^2)/den x,2*x.1/den x,2*x.2.1/den x,x.2.2)

noncomputable def stereo (q : Ambient) : Domain :=
  (q.2.1/(1+q.1),q.2.2.1/(1+q.1),q.2.2.2)

theorem physical_smooth : ContDiff ℝ ∞ physical := by
  unfold physical den
  fun_prop (disch := intro x; positivity)

theorem physical_unit (x : Domain) :
    (physical x).1^2 + (physical x).2.1^2 + (physical x).2.2.1^2 = 1 := by
  have hn := (den_pos x).ne'
  simp only [physical]
  field_simp
  unfold den
  ring

theorem base_chart_pos (x : Domain) : 0 < 1+(physical x).1 := by
  change 0 < 1+(1-x.1^2-x.2.1^2)/den x
  rw [add_div' _ 1 (den x) (den_pos x).ne']
  apply div_pos _ (den_pos x)
  dsimp [den]
  nlinarith

theorem stereo_physical (x : Domain) : stereo (physical x) = x := by
  have hd := (den_pos x).ne'
  have hpos := (base_chart_pos x).ne'
  rcases x with ⟨u,v,t⟩
  ext <;> simp only [physical,stereo,den] at * <;> field_simp <;> ring

theorem physical_stereo (q : Ambient) (hunit : q.1^2+q.2.1^2+q.2.2.1^2=1) (h : 0 < 1+q.1) :
    physical (stereo q) = q := by
  rcases q with ⟨a,b,c,t⟩
  change a^2+b^2+c^2=1 at hunit
  change 0 < 1+a at h
  have hd : den (stereo (a,b,c,t)) = 2/(1+a) := by
    dsimp [den,stereo]
    field_simp [h.ne']
    nlinarith
  have hnum : 1-(stereo (a,b,c,t)).1^2-(stereo (a,b,c,t)).2.1^2 = 2-den (stereo (a,b,c,t)) := by
    dsimp [den]; ring
  unfold physical
  rw [hnum,hd]
  simp only [stereo]
  ext <;> field_simp [h.ne'] <;> ring

noncomputable def graph (b : Ambient → ℝ) (x : Domain) : Vec 5 :=
  WithLp.toLp 2 ![(physical x).1,(physical x).2.1,(physical x).2.2.1,(physical x).2.2.2,b (physical x)]

theorem graph_smooth {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (graph b) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact physical_smooth.fst
  · exact physical_smooth.snd.fst
  · exact physical_smooth.snd.snd.fst
  · exact physical_smooth.snd.snd.snd
  · exact hb.comp physical_smooth

noncomputable def ungraph (y : Vec 5) : Domain := (y 1/(1+y 0),y 2/(1+y 0),y 3)
theorem ungraph_graph (b : Ambient → ℝ) (x : Domain) : ungraph (graph b x) = x := by
  exact stereo_physical x

theorem graph_injective_derivative {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b) (x : Domain) :
    Injective (fderiv ℝ (graph b) x) := by
  have hdn : 1+graph b x 0 ≠ 0 := (base_chart_pos x).ne'
  have hu : DifferentiableAt ℝ ungraph (graph b x) := by
    unfold ungraph
    fun_prop (disch := exact hdn)
  have hc := fderiv_comp x hu ((graph_smooth hb).differentiable (by simp) x)
  rw [show ungraph ∘ graph b = id from funext (ungraph_graph b), fderiv_id] at hc
  apply Function.LeftInverse.injective (g := fderiv ℝ ungraph (graph b x))
  intro v
  exact (congrArg (fun L : Domain →L[ℝ] Domain => L v) hc).symm

noncomputable def physicalArc (u : Directions) (t s : ℝ) : Ambient :=
  (Real.sin (Real.pi*s)*(equator u).1,Real.sin (Real.pi*s)*(equator u).2,Real.cos (Real.pi*s),s*t)

theorem arc_smooth (u : Directions) (t : ℝ) : ContDiff ℝ ∞ (physicalArc u t) := by
  unfold physicalArc
  fun_prop

theorem arc_unit (u : Directions) (t s : ℝ) :
    (physicalArc u t s).1^2+(physicalArc u t s).2.1^2+(physicalArc u t s).2.2.1^2=1 := by
  simp only [physicalArc]
  linear_combination (Real.sin (Real.pi*s))^2 * equator_unit u + Real.sin_sq_add_cos_sq (Real.pi*s)

theorem arc_chart (u : Directions) (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 < 1+(physicalArc u t s).1 := by
  have hcode : angleCode u ∈ Icc (0:ℝ) 1 :=
    cantorSet_subset_unitInterval (cantorSetHomeomorphNatToBool.symm u).prop
  have hfst : 0 ≤ (equator u).1 := by
    apply div_nonneg _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hcode.2) (by linarith [hcode.1] : 0 ≤ 1+angleCode u)]
  have hsin : 0 ≤ Real.sin (Real.pi*s) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
    (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs.2)])
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hsin hfst)

noncomputable def arc (u : Directions) (t s : ℝ) := stereo (physicalArc u t s)
theorem arc_identity (u : Directions) (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    physical (arc u t s) = physicalArc u t s :=
  physical_stereo _ (arc_unit u t s) (arc_chart u t hs)

theorem arc_local_smooth (u : Directions) (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (arc u t) s := by
  have hd := (arc_chart u t hs).ne'
  have hc := (arc_smooth u t).contDiffAt (x := s)
  unfold arc stereo
  fun_prop (disch := exact hd)

end MidpointStereo

namespace MidpointLatitude

open Filter Set
open scoped ContDiff Topology

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def latitude (η : ℝ) (f : E → V 5) (x : E) : V 3 :=
  WithLp.toLp 2 ![Real.arccos (η*f x 2),f x 3,f x 4]

theorem interior {η a b z : ℝ} (hη : η ∈ Ioo 0 1) (h : a^2+b^2+z^2=1) :
    η*z ∈ Ioo (-1) 1 := by
  have hz : |z| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]
  apply abs_lt.mp
  rw [abs_mul,abs_of_pos hη.1]
  simpa only [mul_one] using (mul_le_mul_of_nonneg_left hz hη.1.le).trans_lt (by simpa using hη.2)

theorem bound_polar_component {η a b z u v w : ℝ} (hη : η ∈ Ioo 0 1)
    (hs : a^2+b^2+z^2=1) (ht : a*u+b*v+z*w=0) :
    (-(1/Real.sqrt (1-(η*z)^2))*(η*w))^2 ≤ u^2+v^2+w^2 := by
  have hz := interior hη hs
  have hd : 0 < 1-(η*z)^2 := by nlinarith [mul_pos (sub_pos.mpr hz.2) (by linarith [hz.1] : 0 < 1+η*z)]
  have horth : a*u+b*v = -(z*w) := by linarith
  have hi : (a^2+b^2)*(u^2+v^2)-(a*u+b*v)^2=(a*v-b*u)^2 := by ring
  rw [horth, show a^2+b^2=1-z^2 by linarith] at hi
  have hsharp : w^2 ≤ (1-z^2)*(u^2+v^2+w^2) := by nlinarith only [hi,sq_nonneg (a*v-b*u)]
  have hη' : 0 ≤ 1-η^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hη.2.le) (by linarith [hη.1] : 0 ≤ 1+η)]
  have hb : η^2*w^2 ≤ (1-(η*z)^2)*(u^2+v^2+w^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hsharp (sq_nonneg η),
      mul_nonneg hη' (by positivity : 0 ≤ u^2+v^2+w^2)]
  have hsqrt := Real.sq_sqrt hd.le
  rw [neg_mul, neg_sq, one_div, inv_mul_eq_div,div_pow,hsqrt,div_le_iff₀ hd,mul_pow]
  simpa only [mul_comm (u^2+v^2+w^2)] using hb

theorem latitude_smooth {η : ℝ} {f : E → V 5} (hη : η ∈ Ioo 0 1) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x 0^2+f x 1^2+f x 2^2=1) : ContDiff ℝ ∞ (latitude η f) := by
  have h (i : Fin 5) := (contDiff_piLp 2).mp hf i
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    have hi := interior hη (hs x)
    change ContDiffAt ℝ ∞ (fun y => Real.arccos (η*f y 2)) x
    exact (Real.contDiffAt_arccos (n := ∞) hi.1.ne' hi.2.ne).comp
      (f := fun y => η*f y 2) x (contDiffAt_const.mul (h 2).contDiffAt)
  · exact h 3
  · exact h 4

theorem coord_line {n : ℕ} {f : E → V n} {x v : E} (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    HasDerivAt (fun t : ℝ => f (x+t•v) j) (fderiv ℝ f x v j) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x+t•v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hd)

theorem latitude_contraction {η : ℝ} {f : E → V 5} (hη : η ∈ Ioo 0 1) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x 0^2+f x 1^2+f x 2^2=1) (x v : E) :
    ‖fderiv ℝ (latitude η f) x v‖ ≤ ‖fderiv ℝ f x v‖ := by
  let W := fderiv ℝ f x v
  let U := fderiv ℝ (latitude η f) x v
  have hz (j : Fin 5) := coord_line (v := v) (hf.differentiable (by simp) x) j
  have hu (j : Fin 3) := coord_line (v := v) ((latitude_smooth hη hf hs).differentiable (by simp) x) j
  have hd := (((hz 0).pow 2).add ((hz 1).pow 2)).add ((hz 2).pow 2)
  have hconst : (fun t : ℝ => f (x+t•v) 0^2 + f (x+t•v) 1^2 + f (x+t•v) 2^2) = fun _ => (1:ℝ) :=
    funext fun t => hs _
  have hzero := hd.unique (show HasDerivAt (fun t : ℝ => f (x+t•v) 0^2 + f (x+t•v) 1^2 + f (x+t•v) 2^2) 0 0
    from hconst ▸ hasDerivAt_const 0 1)
  simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hzero
  have ht : f x 0*W 0+f x 1*W 1+f x 2*W 2=0 := by dsimp [W]; linarith
  have hi := interior hη (hs x)
  have hfirst := (Real.hasDerivAt_arccos hi.1.ne' hi.2.ne).comp_of_eq 0 ((hz 2).const_mul η) (by simp)
  have hu0 : U 0 = -(1/Real.sqrt (1-(η*f x 2)^2))*(η*W 2) := (hu 0).unique hfirst
  have hu1 : U 1 = W 3 := (hu 1).unique (hz 3)
  have hu2 : U 2 = W 4 := (hu 2).unique (hz 4)
  have hU : ‖U‖^2=U 0^2+U 1^2+U 2^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]; ring
  have hW : ‖W‖^2=W 0^2+W 1^2+W 2^2+W 3^2+W 4^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]; ring
  rw [hu0,hu1,hu2] at hU
  change ‖U‖ ≤ ‖W‖
  nlinarith only [hU,hW,bound_polar_component hη (hs x) ht,norm_nonneg U,norm_nonneg W]

end MidpointLatitude

namespace MidpointModel

open Set Filter Manifold Bundle MeasureTheory MidpointStereo MidpointCantor
open MidpointCalibration MidpointLatitude OMA.S_mo_461613
open scoped ContDiff Topology Manifold ENNReal

noncomputable def velocityMap (b : Ambient → ℝ) := fderiv ℝ (graph b)
theorem velocity_smooth {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (velocityMap b) :=
  (graph_smooth hb).fderiv_right (by simp)

noncomputable abbrev surfaceMetric {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b) :=
  immersionMetric (velocityMap b) (velocity_smooth hb) (graph_injective_derivative hb)

noncomputable abbrev surfaceBundle {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b) :
    RiemannianBundle (fun x : Domain => TangentSpace 𝓘(ℝ,Domain) x) :=
  ⟨(surfaceMetric hb).toRiemannianMetric⟩

noncomputable def intrinsic {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b) (x y : Domain) : ℝ≥0∞ :=
  letI := surfaceBundle hb
  riemannianEDist 𝓘(ℝ,Domain) x y

theorem short_regularized {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b) {η : ℝ} (hη : η ∈ Ioo 0 1)
    (x y : Domain) : edist (latitude η (graph b) x) (latitude η (graph b) y) ≤ intrinsic hb x y := by
  letI := surfaceBundle hb
  have hs (z : Domain) : graph b z 0^2+graph b z 1^2+graph b z 2^2=1 := physical_unit z
  apply short_calibration (I := 𝓘(ℝ,Domain))
  · apply contMDiff_iff_contDiff.mpr
    exact (latitude_smooth hη (graph_smooth hb) hs).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  · intro z v
    rw [immersion_enorm (velocityMap b) (velocity_smooth hb) (graph_injective_derivative hb) z v]
    rw [enorm_tangentSpace_vectorSpace, mfderiv_eq_fderiv]
    change ‖fderiv ℝ (latitude η (graph b)) z (v : Domain)‖ₑ ≤ ‖fderiv ℝ (graph b) z (v : Domain)‖ₑ
    exact enorm_le_iff_norm_le.mpr (latitude_contraction hη (graph_smooth hb) hs _ _)

theorem short {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b) (x y : Domain) :
    edist (latitude 1 (graph b) x) (latitude 1 (graph b) y) ≤ intrinsic hb x y := by
  have hc (z : Domain) : Continuous (fun η : ℝ => latitude η (graph b) z) := by
    unfold latitude
    fun_prop
  have he := (hc x).edist (hc y)
  apply le_of_tendsto (he.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with η h1 h0
  exact short_regularized hb ⟨h0,h1⟩ x y

noncomputable def lineVector (t : ℝ) : Vec 3 := WithLp.toLp 2 ![Real.pi,t,0]

theorem cal_arc {h : Directions → unitInterval} {b : Ambient → ℝ}
    (hbZ : ∀ q, b q=0 ↔ q ∈ range (tracePoint h)) (u : Directions) (s : unitInterval) :
    latitude 1 (graph b) (arc u (h u) s) = (s : ℝ) • lineVector (h u) := by
  have hq : b (physicalArc u (h u) s) = 0 := (hbZ _).mpr ⟨(u,s),rfl⟩
  have hl : 0 ≤ Real.pi*(s:ℝ) := mul_nonneg Real.pi_pos.le s.prop.1
  have hr : Real.pi*(s:ℝ) ≤ Real.pi := by simpa using mul_le_mul_of_nonneg_left s.prop.2 Real.pi_pos.le
  ext i
  fin_cases i <;> simp [latitude,graph,arc_identity u (h u) s.prop,lineVector,physicalArc,Real.arccos_cos hl hr,
    show b (Real.sin (Real.pi * (s:ℝ)) * (equator u).1, Real.sin (Real.pi * (s:ℝ)) * (equator u).2,
      Real.cos (Real.pi*(s:ℝ)), (s:ℝ)*(h u:ℝ))=0 from hq] <;> ring

noncomputable def start : Domain := (0,1,0)
noncomputable def finish (t : ℝ) : Domain := (0,-1,t)

theorem arc_zero (u : Directions) (t : ℝ) : arc u t 0 = start := by simp [arc,physicalArc,stereo,start]
theorem arc_one (u : Directions) (t : ℝ) : arc u t 1 = finish t := by simp [arc,physicalArc,stereo,finish]

noncomputable def selected (u : Directions) (t : ℝ) : Path start (finish t) where
  toFun s := arc u t s
  continuous_toFun := continuousOn_iff_continuous_restrict.mp (fun s hs =>
    (arc_local_smooth u t hs).continuousAt.continuousWithinAt)
  source' := arc_zero u t
  target' := arc_one u t

theorem pulled_length {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b) (γ : ℝ → Domain) {a d : ℝ}
    (hc : ∀ t ∈ Ioo a d, DifferentiableAt ℝ γ t) :
    letI := surfaceBundle hb
    pathELength 𝓘(ℝ,Domain) γ a d = pathELength 𝓘(ℝ,Vec 5) (graph b ∘ γ) a d := by
  letI := surfaceBundle hb
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  let v := (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Domain) γ t) 1
  let w := (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Vec 5) (graph b ∘ γ) t) 1
  let eu (y : Vec 5) : ℝ≥0∞ := ‖y‖ₑ
  calc
    _ = ‖velocityMap b (γ t) (v : Domain)‖ₑ :=
      immersion_enorm _ (velocity_smooth hb) (graph_injective_derivative hb) (γ t) v
    _ = eu w := by
      dsimp only [v,w,velocityMap]
      rw [mfderiv_eq_fderiv,mfderiv_eq_fderiv,fderiv_comp t ((graph_smooth hb).differentiable (by simp) _) (hc t ht)]
      rfl
    _ = _ := (enorm_tangentSpace_vectorSpace (x := (graph b ∘ γ) t) (v := w)).symm

end MidpointModel

namespace MidpointLengths

open MidpointStereo MidpointCantor Set Manifold Bundle MeasureTheory
open scoped Manifold ENNReal Topology

noncomputable def traceLift (u : Directions) (t s : ℝ) : Vec 5 :=
  WithLp.toLp 2 ![Real.sin (Real.pi*s)*(equator u).1,Real.sin (Real.pi*s)*(equator u).2,
    Real.cos (Real.pi*s),s*t,0]

noncomputable def traceVelocity (u : Directions) (t s : ℝ) : Vec 5 :=
  WithLp.toLp 2 ![Real.cos (Real.pi*s)*Real.pi*(equator u).1,Real.cos (Real.pi*s)*Real.pi*(equator u).2,
    -Real.sin (Real.pi*s)*Real.pi,t,0]

theorem trace_derivative (u : Directions) (t s : ℝ) :
    HasDerivAt (traceLift u t) (traceVelocity u t s) s := by
  have hθ : HasDerivAt (fun q : ℝ => Real.pi*q) Real.pi s := by
    simpa using (hasDerivAt_id s).const_mul Real.pi
  have hsin := (Real.hasDerivAt_sin _).comp s hθ
  have hcos := (Real.hasDerivAt_cos _).comp s hθ
  let f (s : ℝ) := ![Real.sin (Real.pi*s)*(equator u).1,Real.sin (Real.pi*s)*(equator u).2,
    Real.cos (Real.pi*s),s*t,(0:ℝ)]
  let v := ![Real.cos (Real.pi*s)*Real.pi*(equator u).1,Real.cos (Real.pi*s)*Real.pi*(equator u).2,
    -Real.sin (Real.pi*s)*Real.pi,t,(0:ℝ)]
  have hf : HasDerivAt f v s := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact hsin.mul_const _
    · exact hsin.mul_const _
    · exact hcos
    · simpa [f,v] using (hasDerivAt_id s).mul_const t
    · exact hasDerivAt_const _ _
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (f s)).comp_hasDerivAt s hf

theorem velocity_norm (u : Directions) (t s : ℝ) :
    ‖traceVelocity u t s‖ = Real.sqrt (Real.pi^2+t^2) := by
  have hh : ‖traceVelocity u t s‖^2 = Real.pi^2+t^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [traceVelocity,Fin.sum_univ_succ]
    linear_combination (Real.cos (Real.pi*s)*Real.pi)^2 * equator_unit u +
      Real.pi^2 * Real.sin_sq_add_cos_sq (Real.pi*s)
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hh)

theorem trace_length (u : Directions) (t a d : ℝ) :
    pathELength 𝓘(ℝ,Vec 5) (traceLift u t) a d =
      ENNReal.ofReal (d-a)*ENNReal.ofReal (Real.sqrt (Real.pi^2+t^2)) := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc
    _ = ∫⁻ _ in Ioo a d, ENNReal.ofReal (Real.sqrt (Real.pi^2+t^2)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro s hs
      let v := (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Vec 5) (traceLift u t) s) 1
      let eu (y : Vec 5) : ℝ≥0∞ := ‖y‖ₑ
      calc
        _ = eu v := enorm_tangentSpace_vectorSpace (x := traceLift u t s) (v := v)
        _ = _ := by
          dsimp only [v]
          rw [mfderiv_eq_fderiv]
          change ‖deriv (traceLift u t) s‖ₑ = _
          rw [(trace_derivative u t s).deriv,← ofReal_norm,velocity_norm]
    _ = _ := by simp [Real.volume_Ioo,mul_comm]

theorem graph_on_trace {h : Directions → unitInterval} {b : Ambient → ℝ}
    (hbZ : ∀ q, b q=0 ↔ q ∈ range (tracePoint h)) (u : Directions) {s : ℝ} (hs : s ∈ Icc 0 1) :
    graph b (arc u (h u) s) = traceLift u (h u) s := by
  have hq : b (physicalArc u (h u) s) = 0 := (hbZ _).mpr ⟨(u,⟨s,hs⟩),rfl⟩
  unfold graph
  rw [arc_identity _ _ hs,hq]
  rfl

end MidpointLengths

namespace MidpointSegments

open Set Filter Manifold Bundle MeasureTheory MidpointStereo MidpointCantor
open MidpointModel MidpointLengths MidpointLatitude OMA.S_mo_461613
open scoped ContDiff Topology Manifold ENNReal

theorem norm_line (t : ℝ) : ‖lineVector t‖ = Real.sqrt (Real.pi^2+t^2) := by
  have hh : ‖lineVector t‖^2=Real.pi^2+t^2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [lineVector,Fin.sum_univ_succ]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hh)

theorem ray_distance (t s d : ℝ) :
    edist (s • lineVector t) (d • lineVector t) =
      ENNReal.ofReal |s-d| * ENNReal.ofReal (Real.sqrt (Real.pi^2+t^2)) := by
  rw [edist_eq_enorm_sub,← sub_smul,enorm_smul,← ofReal_norm (s-d),
    Real.norm_eq_abs,← ofReal_norm (lineVector t),norm_line]

theorem intrinsic_comm {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b) (x y : Domain) :
    intrinsic hb x y = intrinsic hb y x := by
  letI := surfaceBundle hb
  exact riemannianEDist_comm

theorem segment_upper {h : Directions → unitInterval} {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbZ : ∀ q, b q=0 ↔ q ∈ range (tracePoint h)) (u : Directions)
    (s d : unitInterval) (hsd : s ≤ d) :
    intrinsic hb (arc u (h u) s) (arc u (h u) d) ≤
      ENNReal.ofReal ((d:ℝ)-s)*ENNReal.ofReal (Real.sqrt (Real.pi^2+(h u:ℝ)^2)) := by
  letI := surfaceBundle hb
  let γ := arc u (h u)
  have hsub : Icc (s:ℝ) d ⊆ Icc 0 1 := Icc_subset_Icc s.prop.1 d.prop.2
  have hsm : ContDiffOn ℝ 1 γ (Icc (s:ℝ) d) := fun x hx =>
    ((arc_local_smooth u (h u) (hsub hx)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)).contDiffWithinAt
  calc
    _ ≤ pathELength 𝓘(ℝ,Domain) γ s d :=
      riemannianEDist_le_pathELength (contMDiffOn_iff_contDiffOn.mpr hsm) rfl rfl hsd
    _ = pathELength 𝓘(ℝ,Vec 5) (graph b ∘ γ) s d :=
      pulled_length hb γ (fun z hz => (arc_local_smooth u (h u) (hsub ⟨hz.1.le,hz.2.le⟩)).differentiableAt (by simp))
    _ = pathELength 𝓘(ℝ,Vec 5) (traceLift u (h u)) s d := pathELength_congr fun z hz =>
      graph_on_trace hbZ u (hsub hz)
    _ = _ := trace_length u _ _ _

theorem arc_distance {h : Directions → unitInterval} {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbZ : ∀ q, b q=0 ↔ q ∈ range (tracePoint h)) (u : Directions) (s d : unitInterval) :
    intrinsic hb (arc u (h u) s) (arc u (h u) d) =
      ENNReal.ofReal |(s:ℝ)-d| * ENNReal.ofReal (Real.sqrt (Real.pi^2+(h u:ℝ)^2)) := by
  apply le_antisymm
  · rcases le_total s d with hsd | hds
    · rw [abs_of_nonpos (sub_nonpos.mpr (show (s:ℝ) ≤ (d:ℝ) from hsd)),neg_sub]
      exact segment_upper hb hbZ u s d hsd
    · rw [abs_of_nonneg (sub_nonneg.mpr (show (d:ℝ) ≤ (s:ℝ) from hds)),intrinsic_comm]
      exact segment_upper hb hbZ u d s hds
  · have hl := short hb (arc u (h u) s) (arc u (h u) d)
    rwa [cal_arc hbZ,cal_arc hbZ,ray_distance] at hl

theorem endpoint_distance {h : Directions → unitInterval} {b : Ambient → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbZ : ∀ q, b q=0 ↔ q ∈ range (tracePoint h)) (u : Directions) :
    intrinsic hb start (finish (h u)) = ENNReal.ofReal (Real.sqrt (Real.pi^2+(h u:ℝ)^2)) := by
  simpa [arc_zero,arc_one] using arc_distance hb hbZ u 0 1

theorem endpoint_calibration {h : Directions → unitInterval} {b : Ambient → ℝ}
    (hbZ : ∀ q, b q=0 ↔ q ∈ range (tracePoint h)) (u : Directions) :
    latitude 1 (graph b) start=0 ∧ latitude 1 (graph b) (finish (h u))=lineVector (h u) := by
  exact ⟨by simpa [arc_zero] using cal_arc hbZ u 0,by simpa [arc_one] using cal_arc hbZ u 1⟩

/-- At a point calibrated to half of the endpoint vector, the third coordinate
forces the point onto the zero set of the penalty. The colatitude then pins
its parameter on that trace to one half. -/
theorem midpoint_in_graph {h : Directions → unitInterval} {b : Ambient → ℝ}
    (hbZ : ∀ q, b q=0 ↔ q ∈ range (tracePoint h)) (x : Domain) (t : unitInterval)
    (hc : latitude 1 (graph b) x = (1/2:ℝ) • lineVector t) :
    ∃ u : Directions, h u=t ∧ physical x = MidpointCantor.midpoint u t := by
  have h₁ : Real.arccos ((physical x).2.2.1) = Real.pi/2 := by
    have h := congrArg (fun v : Vec 3 => v 0) hc
    simpa [latitude,graph,lineVector,div_eq_inv_mul] using h
  have h₂ : (physical x).2.2.2 = (t:ℝ)/2 := by
    have h := congrArg (fun v : Vec 3 => v 1) hc
    simpa [latitude,graph,lineVector,div_eq_inv_mul] using h
  have h₃ : b (physical x)=0 := by
    have h := congrArg (fun v : Vec 3 => v 2) hc
    simpa [latitude,graph,lineVector] using h
  obtain ⟨⟨u,s⟩,hz⟩ := (hbZ _).mp h₃
  have hl : 0 ≤ Real.pi*(s:ℝ) := mul_nonneg Real.pi_pos.le s.prop.1
  have hr : Real.pi*(s:ℝ) ≤ Real.pi := by simpa using mul_le_mul_of_nonneg_left s.prop.2 Real.pi_pos.le
  rw [← hz] at h₁ h₂
  change Real.arccos (Real.cos (Real.pi*(s:ℝ))) = Real.pi/2 at h₁
  rw [Real.arccos_cos hl hr] at h₁
  have htime : (s:ℝ) = 1/2 := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  change (s:ℝ)*(h u:ℝ) = (t:ℝ)/2 at h₂
  rw [htime] at h₂
  have hut : h u=t := Subtype.ext (by linarith)
  refine ⟨u,hut,?_⟩
  rw [← hz]
  change (Real.sin (Real.pi*(s:ℝ))*(equator u).1, Real.sin (Real.pi*(s:ℝ))*(equator u).2,
    Real.cos (Real.pi*(s:ℝ)), (s:ℝ)*(h u:ℝ)) = ((equator u).1,(equator u).2,0,(t:ℝ)/2)
  rw [h₁,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,one_mul,htime,h₂]

end MidpointSegments

/-!
A three-dimensional Riemannian manifold has minimizing segments from a
fixed point to every point of a smooth path, but its midpoints have no
continuous selection on any positive-length closed interval.
-/

namespace MidpointAnswer

open MidpointCantor MidpointStereo MidpointModel MidpointSegments MidpointLatitude
open MidpointCalibration OMA.S_mo_461613 Set Filter Manifold Bundle
open scoped ContDiff Topology Manifold ENNReal

theorem impossible : ¬ (type_of% @OMA.S_mo_461613.main) := by
  intro main
  obtain ⟨h,hh,hsur⟩ := exists_graph
  obtain ⟨b,hb,_,hZ⟩ := smooth_penalty hh
  letI := surfaceBundle hb
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ,Domain) ∞ Domain (fun x : Domain => TangentSpace 𝓘(ℝ,Domain) x) :=
    ⟨(surfaceMetric hb).inner,(surfaceMetric hb).contMDiff,fun _ _ _ => rfl⟩
  letI : IsContinuousRiemannianBundle Domain (fun x : Domain => TangentSpace 𝓘(ℝ,Domain) x) :=
    ⟨(surfaceMetric hb).inner,(surfaceMetric hb).contMDiff.continuous,fun _ _ _ => rfl⟩
  let geom : EMetricSpace Domain := .ofRiemannianMetric 𝓘(ℝ,Domain) Domain
  letI : EMetricSpace Domain := geom
  letI : PseudoEMetricSpace Domain := geom.toPseudoEMetricSpace
  letI : EDist Domain := geom.toPseudoEMetricSpace.toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Domain) Domain := ⟨fun _ _ => rfl⟩
  have hraw (x y : Domain) : edist x y = intrinsic hb x y := rfl
  let P := latitude 1 (graph b)
  let endpoint : C(unitInterval,Domain) :=
    ⟨fun t => finish t,continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)⟩
  have hex (t : unitInterval) : ∃ γ : Path start (endpoint t), IsSegment γ := by
    obtain ⟨u,rfl⟩ := hsur t
    refine ⟨selected u (h u),?_,?_⟩
    · change edist start (finish (h u)) < ⊤
      rw [hraw,endpoint_distance hb hZ u]
      exact ENNReal.ofReal_lt_top
    · intro s d
      change edist (arc u (h u) s) (arc u (h u) d) = _*edist start (finish (h u))
      simp only [hraw,arc_distance hb hZ u,endpoint_distance hb hZ u]
  have hshort (x y : Domain) : edist (P x) (P y) ≤ edist x y := short hb x y
  have hend (t : unitInterval) : P start = 0 ∧ P (endpoint t) = lineVector t := by
    obtain ⟨u,rfl⟩ := hsur t
    exact endpoint_calibration hZ u
  have heq (t : unitInterval) : edist start (endpoint t) = edist (P start) (P (endpoint t)) := by
    obtain ⟨u,rfl⟩ := hsur t
    rw [(hend (h u)).1,(hend (h u)).2,hraw]
    change intrinsic hb start (finish (h u)) = _
    rw [endpoint_distance hb hZ u,edist_eq_enorm_sub,zero_sub,enorm_neg,← ofReal_norm,norm_line]
  obtain ⟨Γ,hΓ,a,d,had,hcont⟩ := main Domain Domain start endpoint hex
  have hmid (t : unitInterval) : P (Γ t half) = (1/2:ℝ) • lineVector t := by
    rw [midpoint_forced P hshort (heq t) (hΓ t),(hend t).1,(hend t).2,midpoint_eq_smul_add,zero_add]
    norm_num
  choose u hright hphys using fun t => midpoint_in_graph hZ (Γ t half) t (hmid t)
  apply midpoints_cannot_vary_continuously h u had
  · intro t ht
    exact (midpoint_in_trace_iff h (u t) t).mpr (hright t)
  · apply (physical_smooth.continuous.comp_continuousOn hcont).congr
    intro t ht
    exact (hphys t).symm

end MidpointAnswer

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461613.main) := MidpointAnswer.impossible
