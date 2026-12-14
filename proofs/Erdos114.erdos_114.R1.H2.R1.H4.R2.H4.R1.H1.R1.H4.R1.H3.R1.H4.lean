import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-!
Proof of the first-variation hypothesis of the stationary reduction (the mean of
`(1/2) (q^2/q')'` over the lemniscate of a centered length maximizer vanishes).

This ports Zhang's `maximizer_first_moment_zero` (arXiv:2611.12830, Lean development `EHP`, written
for Lean 4.35.0) to Lean 4.33.1 and the pinned Mathlib; only the declarations in its dependency
closure are kept, in the import order of `EHP`. A Möbius deformation of the maximizer exists
(`exists_mobius_deformation`); the length of the deformed polynomials is differentiable at the
parameter 0 with derivative the mean of `(q^2/q')'` (`source_jacobian_integral_hasDerivAt_zero`),
and a maximum forces this derivative to vanish (`derivative_zero_of_normalized_re_max`).
`hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le` (not in the pinned Mathlib) is backported
from Mathlib. The final theorem `OMA.solution` restates the result with Mathlib notions only.
-/

noncomputable section
section ParametricCircleIntegralBackport
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {c : ℂ} {R : ℝ} {s : Set H} {bound : ℂ → ℝ}
section Aux
theorem aestronglyMeasurable_deriv_circleMap_smul {f : ℂ → E}
    (hf : AEStronglyMeasurable (f <| circleMap c R ·) (volume.restrict (Ι 0 (2 * π)))) :
    AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))) := by
  have : Continuous (deriv (circleMap c R) ·) := by simp only [deriv_circleMap]; fun_prop
  exact this.aestronglyMeasurable.smul hf
theorem lipschitzOnWith_deriv_circleMap_smul {α : Type*} [PseudoEMetricSpace α]
    {t : Set α} {g : α → E} {θ b : ℝ} (hg : LipschitzOnWith ‖b‖₊ g t) :
    LipschitzOnWith ‖|R| * b‖₊ (fun x ↦ deriv (circleMap c R) θ • g x) t := by
  have := (lipschitzWith_smul (deriv (circleMap c R) θ)).comp_lipschitzOnWith hg
  refine this.weaken (le_of_eq ?_)
  ext
  simp [deriv_circleMap]
theorem norm_deriv_circleMap_smul_le {v : E} {θ b : ℝ} (h : ‖v‖ ≤ b) :
    ‖deriv (circleMap c R) θ • v‖ ≤ |R| * b := by
  rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg R)
end Aux
theorem hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    {F : 𝕜 → ℂ → E} {F' : 𝕜 → ℂ → E} {x₀ : 𝕜} {s : Set 𝕜} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun θ : ℝ ↦ F x (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (hF_int : CircleIntegrable (F x₀) c R)
    (hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' x₀ (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (h_bound : ∀ z ∈ sphere c |R|, ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : CircleIntegrable bound c R)
    (h_diff : ∀ z ∈ sphere c |R|, ∀ x ∈ s, HasDerivAt (fun x ↦ F x z) (F' x z) x) :
    CircleIntegrable (F' x₀) c R ∧
      HasDerivAt (fun x ↦ ∮ z in C(c, R), F x z) (∮ z in C(c, R), F' x₀ z) x₀ := by
  rw [circleIntegrable_iff]
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun θ ↦ |R| * bound (circleMap c R θ)) hs
    (hF_meas.mono fun _ hx ↦ aestronglyMeasurable_deriv_circleMap_smul hx)
    ((circleIntegrable_iff R).mp hF_int) (aestronglyMeasurable_deriv_circleMap_smul hF'_meas)
    (.of_forall fun θ _ x hx ↦
      norm_deriv_circleMap_smul_le (h_bound _ (circleMap_mem_sphere' c R θ) x hx))
    (bound_integrable.const_mul _)
    (.of_forall fun θ _ x hx ↦ (h_diff _ (circleMap_mem_sphere' c R θ) x hx).const_smul _)
end ParametricCircleIntegralBackport
theorem Multiset.coe_toFinset {α : Type*} [DecidableEq α] (s : Multiset α) :
    (s.toFinset : Set α) = {a | a ∈ s} := by
  ext; simp
theorem Polynomial.natDegree_add_one {R : Type*} [Semiring R] {p : Polynomial R} :
    (p + 1).natDegree = p.natDegree := by
  rw [← Polynomial.C_1, Polynomial.natDegree_add_C]
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
def model (n : ℕ) : ℂ[X] := X ^ n - 1
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
end EHP
end
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply Multiset.ext.mpr
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [Multiset.count_add, count_roots, Multiset.count_dedup,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0 < p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHP
end
section
open Polynomial
namespace EHP
theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (criticalValues p).Finite := by
  apply Set.Finite.image
  simpa [IsCriticalPoint, IsRoot] using
    finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0)
theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn
theorem fiber_finite (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    Set.Finite {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)
end EHP
end
section
open Polynomial
open scoped MeasureTheory
namespace EHP
theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    length (p.comp (X + C a)) = length p := by
  simpa using length_comp_affine p (u := 1) (by simp) a
theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]
theorem length_extremalPolynomial (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]
theorem isClosed_lemniscate (p : ℂ[X]) : IsClosed (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact Metric.isClosed_sphere.preimage p.continuous
theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)
theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0 : ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
  have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
    (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
  have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => Complex.exp (θ * Complex.I) := by
    funext θ
    simp [circleMap]
  rw [hf, Complex.image_exp_Ioc_eq_sphere] at h
  simpa [hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, two_mul] using h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S < ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [ENNReal.rpow_one]
    exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)
end EHP
end
section
open Polynomial Topology Filter
open scoped Topology
namespace EHP
theorem polynomial_isLocalHomeomorphOn_regular (p : ℂ[X]) :
    IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (criticalValues p)ᶜ) := by
  intro z hz
  have hd : p.derivative.eval z ≠ 0 := by
    intro hzero
    exact hz ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩
theorem polynomial_isCoveringMapOn_regular (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCoveringMapOn p.eval (criticalValues p)ᶜ := by
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  · exact polynomial_isLocalHomeomorphOn_regular p
end EHP
end
section
open Polynomial
namespace EHP
theorem exists_local_power_coordinate (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    ∃ (m : ℕ) (φ : ℂ → ℂ) (b : ℂ),
      0 < m ∧ b ≠ 0 ∧ φ ζ = 0 ∧ HasStrictDerivAt φ b ζ ∧
      ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
  classical
  let q : ℂ[X] := p - C (p.eval ζ)
  have hq : q ≠ 0 := by
    intro hq
    have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
    have hdeg := congrArg Polynomial.natDegree hp
    rw [natDegree_C] at hdeg
    omega
  let m : ℕ := q.rootMultiplicity ζ
  have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
  obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
  have hgv : g.eval ζ ≠ 0 := by
    intro hz
    exact hgn (dvd_iff_isRoot.mpr hz)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
  have hbne : b ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hb
    exact hgv hb.symm
  let φ : ℂ → ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
  have hroot := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
    (c := (m : ℂ)⁻¹) (by simp [hgv, Complex.slitPlane])
  have hlinear : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
    simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
  have hd : HasStrictDerivAt φ b ζ := by
    convert (hlinear.mul_const b).mul hroot using 1
    all_goals try with_reducible_and_instances rfl
    simp [hgv]
  refine ⟨m, φ, b, hm, hbne, by simp [φ], hd, ?_⟩
  intro z
  have he := congrArg (fun r : ℂ[X] => r.eval z) hg
  simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X] at he
  have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
    dsimp [φ]
    rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne', hb]
    field_simp [hgv]
  rw [hp]
  exact sub_eq_iff_eq_add.mp he
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S < ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S) < ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hfinite
theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  norm_num
def radialBase (m : ℕ) (σ z : ℂ) : ℂ :=
  -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)
def radialArm (m : ℕ) (σ z : ℂ) : ℂ :=
  z * radialBase m σ z ^ ((m : ℂ)⁻¹)
theorem radialBase_real (m : ℕ) (σ : ℂ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r = -(r : ℂ) ^ m / 2 +
      σ * (Real.sqrt (1 - r ^ (2 * m) / 4) : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
  unfold radialBase
  rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
    ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
    complex_sqrt_of_nonneg _ hs]
theorem radialBase_mem_slitPlane (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r ∈ Complex.slitPlane := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 < Real.sqrt (1 - r ^ (2 * m) / 4) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [radialBase_real m σ r hr, Complex.mem_slitPlane_iff]
  right
  rcases hσ with rfl | rfl <;> simpa [← Complex.ofReal_pow] using hs.ne'
theorem radialArm_hasStrictDerivAt (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d, HasStrictDerivAt (radialArm m σ) d (r : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hinner : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ Complex.slitPlane := by
    left
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hpow := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
  have hroot := (hpow.div_const (4 : ℂ)).const_sub (1 : ℂ)
  have hroot' := hroot.cpow_const (c := (2⁻¹ : ℂ)) hinner
  have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
    (hroot'.const_mul σ)
  have hb' : ∃ d, HasStrictDerivAt (radialBase m σ) d (r : ℂ) := by
    exact ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hb'
  have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (radialBase_mem_slitPlane m σ hσ r hr)
  exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩
theorem radialArm_image_finite (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    μH[1] ((radialArm m σ) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
  apply hausdorffMeasure_image_lt_top_of_strictDerivAt
  · exact isCompact_Icc.image Complex.continuous_ofReal
  · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  · rintro z ⟨r, hr, rfl⟩
    exact radialArm_hasStrictDerivAt m σ hσ r hr
theorem exists_radialArm_representation (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
    ∃ σ u : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧ u ^ m = 1 ∧
      z = u * radialArm m σ (‖z‖ : ℂ) := by
  let r : ℝ := ‖z‖
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hsq : (Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 =
      1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
  have hnorm := Complex.normSq_eq_norm_sq (z ^ m)
  have hcircle := Complex.normSq_eq_norm_sq (z ^ m + 1)
  rw [hz] at hcircle
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im] at hcircle hnorm
  rw [norm_pow] at hnorm
  change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at hnorm
  have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
  have hpow : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have him : (z ^ m).im ^ 2 =
      (r ^ m * Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 := by
    rw [mul_pow, hsq, hpow]
    rw [hre] at hnorm
    nlinarith
  obtain ⟨σ, hσ, hbase⟩ : ∃ σ : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧
      z ^ m = (r : ℂ) ^ m * radialBase m σ r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
    · refine ⟨Complex.I, Or.inl rfl, ?_⟩
      rw [radialBase_real m Complex.I r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
    · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
      rw [radialBase_real m (-Complex.I) r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
  have ha : (radialArm m σ r) ^ m = z ^ m := by
    rw [radialArm, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne']
    exact hbase.symm
  by_cases hz0 : z = 0
  · refine ⟨σ, 1, hσ, by simp, ?_⟩
    simp [hz0, radialArm]
  · have hane : radialArm m σ r ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact pow_ne_zero _ hz0 ha.symm
    refine ⟨σ, z / radialArm m σ r, hσ, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
    · exact (div_mul_cancel₀ z hane).symm
theorem hausdorffMeasure_mul_image_lt_top (u : ℂ) (S : Set ℂ)
    (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
  have hLip : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub]
  apply (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hS
theorem power_curve_in_unitDisk_finite (m : ℕ) (hm : 0 < m) :
    μH[1] {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1} < ⊤ := by
  let A : Set ℂ := (radialArm m Complex.I '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ∪
    (radialArm m (-Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))
  have hA : μH[1] A < ⊤ := measure_union_lt_top
    (radialArm_image_finite m Complex.I (Or.inl rfl))
    (radialArm_image_finite m (-Complex.I) (Or.inr rfl))
  have hroots : Set.Finite {u : ℂ | u ^ m = 1} := by
    have hpoly : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      simpa only [← C_1, natDegree_X_pow_sub_C] using hm
    simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hpoly
  have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
    measure_biUnion_lt_top hroots (fun u _ => hausdorffMeasure_mul_image_lt_top u A hA)
  apply lt_of_le_of_lt (measure_mono ?_) hU
  rintro z ⟨hzbound, hz⟩
  obtain ⟨σ, u, hσ, hu, heq⟩ := exists_radialArm_representation m hm z hz hzbound
  refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
  refine ⟨radialArm m σ (‖z‖ : ℂ), ?_, heq.symm⟩
  have hmem : (‖z‖ : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
    ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨_, hmem, rfl⟩
  · exact Or.inr ⟨_, hmem, rfl⟩
theorem length_power_add_one_lt_top (m : ℕ) (hm : 0 < m) :
    length (X ^ m + 1 : ℂ[X]) < ⊤ := by
  have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by rw [show (X ^ m + 1 : ℂ[X]) = X ^ m + C 1 by simp, natDegree_X_pow_add_C]; exact hm
  apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    refine ⟨{z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}, ?_,
      power_curve_in_unitDisk_finite m hm⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
    intro hzcurve
    exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
  · have hderiv : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
      simpa [derivative_pow] using mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
        (pow_ne_zero (m - 1) hz0)
    have h := finiteAtFilter_preimage_of_nonzero_derivative
      (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
      ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) hderiv (Metric.sphere 0 1)
      (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
    rwa [← lemniscate_eq_preimage_sphere] at h
theorem length_model_lt_top (m : ℕ) (hm : 0 < m) : length (model m) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-1) (by norm_num)
  have heq : length (X ^ m + 1 : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [← heq]
  exact length_power_add_one_lt_top m hm
theorem length_power_add_unit_lt_top (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
    length (X ^ m + C v : ℂ[X]) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-v) (by simpa using hv)
  have heq : length (X ^ m + C v : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [heq]
  exact length_model_lt_top m hm
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  have hv : ‖p.eval ζ‖ = 1 := hζ
  have hfinite := length_power_add_unit_lt_top m hm (p.eval ζ) hv
  have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
    ext z
    simp only [Set.mem_preimage, lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow,
      eval_X, eval_C]
    rw [hnormal z]
  have h := finiteAtFilter_preimage_of_nonzero_derivative φ ζ b hφ hb
    (lemniscate (X ^ m + C (p.eval ζ))) hfinite
  rwa [heq] at h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))
theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩
theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
    (d := 1) (by norm_num)
theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b < K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using ENNReal.recTopCoe with
  | top => exact le_top
  | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [ENNReal.div_le_iff (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (Set.inter_subset_left.trans hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (ENNReal.le_div_iff_mul_le (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (Set.inter_subset_left.trans hrU)
    simpa using ENNReal.inv_le_inv.mpr hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (ENNReal.inv_le_inv.mp hlower)
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S) < ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S Set.univ < ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm
theorem hausdorffMeasure_image_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ Set.univ)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter] at hmass
  exact hmass.symm
theorem hausdorffMeasure_image_inter_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (f '' (A ∩ S)) =
      ∫⁻ z in A ∩ S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ A)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf)
  rw [imageLengthMeasure_apply f S hS hf hinj A hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA] at hmass
  exact hmass
theorem lemniscate_image_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f df : ℂ → ℂ) (hinj : Set.InjOn f (lemniscate p))
    (hderiv : ∀ z ∈ lemniscate p, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ lemniscate p, df z ≠ 0) :
    μH[1] (f '' lemniscate p) =
      ∫⁻ z in lemniscate p, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) :=
  hausdorffMeasure_image_eq_lintegral_deriv f df (lemniscate p)
    (isCompact_lemniscate p hn) (length_lt_top p hn) hinj hderiv hdf
end EHP
end
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
namespace EHP
def inverseSpeed (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹
section Branches
variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)
def inverseBranch (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)
theorem eval_inverseBranch (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
    p.eval (inverseBranch p e i w) = w := e.proj_symm_apply' hw
theorem inverseBranch_injOn (i : I) : Set.InjOn (inverseBranch p e i) e.baseSet := by
  intro w hw v hv heq
  simpa only [eval_inverseBranch p e i w hw, eval_inverseBranch p e i v hv]
    using congrArg p.eval heq
theorem inverseBranch_hasStrictDerivAt (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt (inverseBranch p e i)
      (p.derivative.eval (inverseBranch p e i w))⁻¹ w := by
  apply (p.hasStrictDerivAt (inverseBranch p e i w)).of_local_left_inverse
    (e.continuousAt_symm_prodMk_left hw)
  · intro hzero
    exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
  · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
    exact eval_inverseBranch p e i v hv
theorem inverseBranch_derivative_ne_zero (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    (p.derivative.eval (inverseBranch p e i w))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro hzero
  exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
theorem preimage_eq_iUnion_inverseBranch (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    p.eval ⁻¹' S = ⋃ i : I, inverseBranch p e i '' S := by
  ext z
  constructor
  · intro hz
    refine Set.mem_iUnion.mpr ⟨(e z).2, p.eval z, hz, ?_⟩
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
  · intro hz
    obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    simpa only [Set.mem_preimage, eval_inverseBranch p e i w (hS hw)] using hw
theorem inverseBranch_images_pairwiseDisjoint (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    Pairwise (fun i j : I => Disjoint (inverseBranch p e i '' S) (inverseBranch p e j '' S)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
  have h := congrArg e heq
  change e (e.toOpenPartialHomeomorph.symm (v, j)) =
    e (e.toOpenPartialHomeomorph.symm (w, i)) at h
  rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
  exact hij (congrArg Prod.snd h).symm
theorem inverseSpeed_eq_tsum_branches (w : ℂ) (hw : w ∈ e.baseSet) :
    inverseSpeed p w =
      ∑' i : I, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
  exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
    (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm
end Branches
theorem measurableSet_image_inter_compact (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  have himage : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
      exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
    · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
      exact ⟨⟨w, hwS⟩, hwA, rfl⟩
  rw [← himage]
  exact hemb.measurableSet_image' (measurable_subtype_coe hA)
theorem inverse_length_inter_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ S)) =
      ∫⁻ w in A ∩ S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' (A ∩ S)) =
      ∫⁻ w in A ∩ S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_inter_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw)) A hA]
    apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw.2 ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw.2)⟩
    dsimp only
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e (A ∩ S) (Set.inter_subset_right.trans hbase),
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e (A ∩ S)
      (Set.inter_subset_right.trans hbase))
      (fun i => measurableSet_image_inter_compact _ S hS (hcont i)
        ((inverseBranch_injOn p e i).mono hbase) A hA)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw.2)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) (A ∩ S) :=
      p.derivative.continuous.comp_continuousOn ((hcont i).mono Set.inter_subset_right)
    exact hc.enorm.inv.aemeasurable (hA.inter hS.measurableSet)
end EHP
end
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
def inverseImageLengthMeasure (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
  Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))
theorem inverseImageLengthMeasure_apply (p : ℂ[X]) (K A : Set ℂ)
    (hA : MeasurableSet A) :
    inverseImageLengthMeasure p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
  rw [inverseImageLengthMeasure, Measure.map_apply p.continuous.measurable hA,
    Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]
theorem measure_restrict_eq_of_locally_eq (μ ν : Measure ℂ) (S : Set ℂ)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S ∧ μ.restrict U = ν.restrict U) :
    μ.restrict S = ν.restrict S := by
  choose U hU hsub heq using h
  obtain ⟨T, hTcount, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  have hUnion : (⋃ x ∈ T, U x.1 x.2) = S := by
    apply Set.Subset.antisymm _ hcover
    exact Set.iUnion₂_subset fun x _ => hsub x.1 x.2
  rw [← hUnion]
  exact (Measure.restrict_biUnion_congr hTcount).mpr (fun x hx => heq x.1 x.2)
theorem critical_fibers_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (p.eval ⁻¹' criticalValues p).Finite := by
  apply (criticalValues_finite p hn).preimage'
  intro w hw
  change Set.Finite {z : ℂ | p.eval z = w}
  exact fiber_finite p hn w
theorem inverseSpeed_continuousAt (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : ContinuousAt (inverseSpeed p) w := by
  classical
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hcont (i : p.eval ⁻¹' {w}) : ContinuousAt
      (fun v => (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    (p.derivative.continuous.continuousAt.comp (e.continuousAt_symm_prodMk_left he)).enorm.inv
  have hsum : ContinuousAt
      (fun v => ∑ i : p.eval ⁻¹' {w},
        (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    tendsto_finsetSum _ (fun i _ => hcont i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with v hv
  simpa only [tsum_fintype] using inverseSpeed_eq_tsum_branches p e v hv
theorem inverseSpeed_measurable (p : ℂ[X]) (hn : 0 < p.natDegree) :
    Measurable (inverseSpeed p) := by
  have hc : ContinuousOn (inverseSpeed p) (criticalValues p)ᶜ :=
    fun w hw => (inverseSpeed_continuousAt p hn w hw).continuousWithinAt
  apply hc.measurable_of_countable_compl
  simpa only [compl_compl] using (criticalValues_finite p hn).countable
theorem inverseImageLengthMeasure_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    (inverseImageLengthMeasure p K).restrict (criticalValues p)ᶜ =
      (((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)).restrict
        (criticalValues p)ᶜ := by
  apply measure_restrict_eq_of_locally_eq
  intro w hw
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hnhds : e.baseSet ∩ (criticalValues p)ᶜ ∈ 𝓝 w :=
    Filter.inter_mem (e.open_baseSet.mem_nhds he)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hw)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  refine ⟨closedBall w r, closedBall_mem_nhds w hr,
    fun z hz => (hball hz).2, ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,
    inverseImageLengthMeasure_apply p K (A ∩ closedBall w r)
      (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_restrict (hA.inter isClosed_closedBall.measurableSet), Set.inter_assoc]
  exact inverse_length_inter_in_trivialization p e (closedBall w r ∩ K)
    ((isCompact_closedBall w r).inter hK)
    ((measure_mono Set.inter_subset_right).trans_lt hfinite)
    (fun z hz => (hball hz.1).1) (fun z hz => (hball hz.1).2) A hA
theorem inverseImageLengthMeasure_eq_withDensity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    inverseImageLengthMeasure p K =
      ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let ν := inverseImageLengthMeasure p K
  let ρ := ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)
  have hCV := (criticalValues_finite p hn).measurableSet
  have hnullν : ν (criticalValues p) = 0 := by
    rw [inverseImageLengthMeasure_apply p K _ hCV]
    exact measure_mono_null (Set.preimage_mono Set.inter_subset_left)
      ((critical_fibers_finite p hn).measure_zero _)
  have hnullρ : ρ (criticalValues p) = 0 := by
    rw [withDensity_apply _ hCV, Measure.restrict_restrict hCV]
    have hnull : μH[1] (criticalValues p ∩ K) = 0 :=
      measure_mono_null Set.inter_subset_left ((criticalValues_finite p hn).measure_zero _)
    rw [Measure.restrict_zero_set hnull, lintegral_zero_measure]
  calc
    ν = ν.restrict (criticalValues p)ᶜ + ν.restrict (criticalValues p) :=
      (Measure.restrict_compl_add_restrict hCV).symm
    _ = ρ.restrict (criticalValues p)ᶜ + ρ.restrict (criticalValues p) := by
      rw [Measure.restrict_zero_set hnullν, Measure.restrict_zero_set hnullρ]
      exact congrArg (fun μ : Measure ℂ => μ + 0)
        (inverseImageLengthMeasure_regular p hn K hK hfinite)
    _ = ρ := Measure.restrict_compl_add_restrict hCV
theorem inverse_length_compact (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    μH[1] (p.eval ⁻¹' K) = ∫⁻ w in K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ Set.univ)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K Set.univ MeasurableSet.univ,
    Set.univ_inter, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
theorem length_eq_inverseSpeed_circle (p : ℂ[X]) (hn : 0 < p.natDegree) :
    length p = ∫⁻ w in sphere (0 : ℂ) 1, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  unfold length
  rw [lemniscate_eq_preimage_sphere]
  exact inverse_length_compact p hn _ (isCompact_sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
end EHP
end
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp
theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]
theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_comp_translate p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring
def centeringShift (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree
def centeredPolynomial (p : ℂ[X]) : ℂ[X] := p.comp (X + C (centeringShift p))
theorem centeredPolynomial_spec (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (centeredPolynomial p).Monic ∧
      (centeredPolynomial p).natDegree = p.natDegree ∧
      IsCentered (centeredPolynomial p) ∧
      length (centeredPolynomial p) = length p := by
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨monic_comp_translate p hp _, natDegree_comp_translate p _, ?_,
    length_comp_translate p _⟩
  unfold IsCentered
  rw [← nextCoeff_of_natDegree_pos (by simpa [centeredPolynomial,
    natDegree_comp_translate] using hn)]
  rw [centeredPolynomial, nextCoeff_comp_translate p hp, centeringShift]
  field_simp
  ring
end EHP
end
section
open Polynomial
namespace EHP
theorem single_critical_value_centered (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
    (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg Polynomial.nextCoeff hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem exists_tendsto_roots_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hP : ∀ k, (P k).Monic)
    (hdeg : ∀ k, (P k).natDegree = p.natDegree)
    (hcoeff : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ z : ℕ → ℂ, (∀ k, (P k).eval (z k) = 0) ∧ Tendsto z atTop (𝓝 a) := by
  classical
  let e : ℕ → (Fin (p.natDegree + 1) → ℂ) :=
    fun k j => (P k).coeff j - p.coeff j
  let δ : ℕ → ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [e] using (hcoeff j).sub (tendsto_const_nhds (x := p.coeff j))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
    intro k j
    by_cases hj : j < p.natDegree + 1
    · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
        norm_le_pi_norm (e k) ⟨j, hj⟩
      exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have hlt : p.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact hlt),
        coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
      exact hδpos k
  have hx : ∀ k, ∃ z ∈ (P k).roots,
      ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
    intro k
    exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
      (hdeg k) (hclose k) (IsAlgClosed.splits _)
  choose z hz hb using hx
  refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
  have hn : p.natDegree ≠ 0 := by
    intro h
    have hp1 := (hp.natDegree_eq_zero).mp h
    simp [hp1] at ha
  have hpow : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
  have hbzero : Tendsto
      (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
    have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
      (Or.inr hpow.le)).tendsto.comp hm
    simpa [Real.zero_rpow hpow.ne'] using h.mul_const (max ‖a‖ 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
    hbzero
theorem tendsto_eval_of_coeff_tendsto (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (z : ℕ → ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (z k) =
      ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)
def normalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem normalizedDerivative_monic (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem normalizedDerivative_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem normalizedDerivative_eval_zero_iff (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    (normalizedDerivative p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, IsCriticalPoint, hnz]
theorem exists_tendsto_criticalPoints_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
    ∃ z : ℕ → ℂ, (∀ k, IsCriticalPoint (P k) (z k)) ∧ Tendsto z atTop (𝓝 ζ) := by
  have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_roots_of_coeff_tendsto
    (normalizedDerivative p) (fun k => normalizedDerivative (P k))
    (normalizedDerivative_monic p hp hn)
    (fun k => normalizedDerivative_monic (P k) (hP k) (hkn k))
    (fun k => by rw [normalizedDerivative_natDegree _ (hkn k),
      normalizedDerivative_natDegree _ hn, hd k])
    (fun j => by
      simp only [normalizedDerivative, coeff_C_mul, coeff_derivative, hd]
      exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
    ((normalizedDerivative_eval_zero_iff p hn ζ).mpr hζ)
  exact ⟨z, fun k => (normalizedDerivative_eval_zero_iff (P k) (hkn k) (z k)).mp (hz k),
    hlim⟩
theorem critical_value_bound_of_coeff_tendsto_variable (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto_of_tendsto he.norm hlimM
    (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem eq_power_of_critical_values_vanish (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (critical_value_bound_of_coeff_tendsto_variable p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using single_critical_value_centered p hp hn hcenter 0 hcrit
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + Polynomial.ofFn n a
theorem monicFromCoefficients_monic (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_natDegree (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).natDegree = n := by
  rw [monicFromCoefficients, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_coeff_low (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (monicFromCoefficients n a).coeff j = a j := by
  simp [monicFromCoefficients, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]
theorem monicFromCoefficients_coeff_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j) :
    (monicFromCoefficients n a).coeff j = if j = n then 1 else 0 := by
  simp [monicFromCoefficients, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]
theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
    Continuous (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) := by
  by_cases hj : j < n
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun a => a ⟨j, hj⟩ := by
      funext a
      exact monicFromCoefficients_coeff_low n a ⟨j, hj⟩
    rw [he]
    exact continuous_apply _
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun _ => if j = n then 1 else 0 := by
      funext a
      exact monicFromCoefficients_coeff_high n a j (by omega)
    rw [he]
    exact continuous_const
theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff
theorem monicFromCoefficients_eq_power_iff (n : ℕ) (a : Fin n → ℂ) :
    monicFromCoefficients n a = X ^ n ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
    rw [monicFromCoefficients_coeff_low] at hc
    simpa [coeff_X_pow, j.isLt.ne] using hc
  · rintro rfl
    simp [monicFromCoefficients]
theorem monicFromCoefficients_toFn (p : ℂ[X]) (hp : p.Monic) :
    monicFromCoefficients p.natDegree (Polynomial.toFn p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [monicFromCoefficients_coeff_low _ _ ⟨j, hj⟩]
    rfl
  · rw [monicFromCoefficients_coeff_high _ _ j (by omega)]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]
def criticalBoundedCoefficients (n : ℕ) (M : ℝ) : Set (Fin n → ℂ) :=
  {a | IsCentered (monicFromCoefficients n a) ∧
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M}
theorem exists_critical_value_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, IsCriticalPoint (monicFromCoefficients n a) ζ ∧
        ε < ‖(monicFromCoefficients n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
        ‖(monicFromCoefficients n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  have hcenter : IsCentered (monicFromCoefficients n v) := by
    change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : monicFromCoefficients n v = X ^ n := by
    have hvanish := eq_power_of_critical_values_vanish
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a (φ k)))
      (monicFromCoefficients_monic n v) (by simpa only [monicFromCoefficients_natDegree])
      hcenter (fun k => monicFromCoefficients_monic n (a (φ k)))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [monicFromCoefficients_natDegree] using hvanish
  have hvzero := (monicFromCoefficients_eq_power_iff n v).mp heq
  simp [hvzero] at hv
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def scaledCoefficients (n : ℕ) (s : ℝ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (s : ℂ) ^ (n - j.val) * a j
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 0 a = 0 := by
  funext j
  simp [scaledCoefficients, show n - j.val ≠ 0 by omega]
@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 1 a = a := by
  funext j
  simp [scaledCoefficients]
theorem continuous_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Continuous (fun s : ℝ => scaledCoefficients n s a) := by
  apply continuous_pi
  intro j
  exact (Complex.continuous_ofReal.pow _).mul continuous_const
theorem scaledCoefficients_centered (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n → ℂ)
    (hc : IsCentered (monicFromCoefficients n a)) :
    IsCentered (monicFromCoefficients n (scaledCoefficients n s a)) := by
  rw [monicFromCoefficients_centered n hn] at hc ⊢
  simp [scaledCoefficients, hc]
theorem monicFromCoefficients_scaled (n : ℕ) (s : ℝ) (hs : s ≠ 0)
    (a : Fin n → ℂ) :
    monicFromCoefficients n (scaledCoefficients n s a) =
      C ((s : ℂ) ^ n) * (monicFromCoefficients n a).comp (C (s : ℂ)⁻¹ * X) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  by_cases hj : j < n
  · rw [monicFromCoefficients_coeff_low n (scaledCoefficients n s a) ⟨j, hj⟩,
      monicFromCoefficients_coeff_low n a ⟨j, hj⟩]
    simp only [scaledCoefficients, pow_sub₀ _ hsc hj.le, inv_pow]
    ring
  · rw [monicFromCoefficients_coeff_high n _ j (by omega),
      monicFromCoefficients_coeff_high n _ j (by omega)]
    split_ifs with h
    · subst j
      simp [inv_pow, pow_ne_zero n hsc]
    · simp
theorem scaledCoefficients_critical_bound (n : ℕ) (s : ℝ) (hs : 0 < s)
    (a : Fin n → ℂ) (M : ℝ)
    (hM : ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M) :
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n (scaledCoefficients n s a)) ζ →
      ‖(monicFromCoefficients n (scaledCoefficients n s a)).eval ζ‖ ≤ s ^ n * M := by
  intro ζ hζ
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [IsCriticalPoint, monicFromCoefficients_scaled n s hs.ne',
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
  have hcrit : IsCriticalPoint (monicFromCoefficients n a) ((s : ℂ)⁻¹ * ζ) := by
    simpa [IsCriticalPoint, hsc] using hζ
  rw [monicFromCoefficients_scaled n s hs.ne', eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (hM _ hcrit) (pow_nonneg hs.le n)
theorem exists_normalized_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) (ha : 1 < ‖a‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ‖scaledCoefficients n s a‖ = 1 := by
  have hcont := (continuous_scaledCoefficients n a).norm
  have hm : (1 : ℝ) ∈ Set.Icc (‖scaledCoefficients n 0 a‖) (‖scaledCoefficients n 1 a‖) := by
    simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
    exact ⟨by norm_num, ha.le⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn hm
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
  intro hz
  simp [← hz] at he
theorem norm_le_inv_pow_of_scaled_norm_one (n : ℕ) (s : ℝ) (hs : 0 < s)
    (hs1 : s ≤ 1) (a : Fin n → ℂ) (hnorm : ‖scaledCoefficients n s a‖ = 1) :
    ‖a‖ ≤ (s ^ n)⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hle := norm_le_pi_norm (scaledCoefficients n s a) j
  rw [hnorm] at hle
  have hc : s ^ (n - j.val) * ‖a j‖ ≤ 1 := by
    simpa [scaledCoefficients, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] using hle
  have hp : s ^ n ≤ s ^ (n - j.val) := pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _)
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (pow_pos hs n)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (a j))]
theorem exists_norm_bound_of_critical_values (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
    ∃ B : ℝ, ∀ a ∈ criticalBoundedCoefficients n M, ‖a‖ ≤ B := by
  obtain ⟨ε, hε, hgap⟩ := exists_critical_value_lower_bound n hn
  refine ⟨max 1 (M / ε), ?_⟩
  intro a ha
  by_cases ha1 : ‖a‖ ≤ 1
  · exact ha1.trans (le_max_left _ _)
  · obtain ⟨s, hs, hs1, hnorm⟩ := exists_normalized_scaledCoefficients n a (lt_of_not_ge ha1)
    obtain ⟨ζ, hζ, hζgap⟩ := hgap (scaledCoefficients n s a)
      (scaledCoefficients_centered n (by omega) s a ha.1) hnorm
    have hb := scaledCoefficients_critical_bound n s hs a M ha.2 ζ hζ
    have hεM : ε < s ^ n * M := hζgap.trans_le hb
    have hinv : (s ^ n)⁻¹ ≤ M / ε := by
      apply (le_div_iff₀ hε).mpr
      apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
      simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
    exact (norm_le_inv_pow_of_scaled_norm_one n s hs hs1 a hnorm).trans
      (hinv.trans (le_max_right _ _))
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators
namespace EHP
def circleFourierCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    (fun θ => f (circleMap 0 r θ)) k
theorem circle_parseval (f : ℂ → ℂ) (r : ℝ)
    (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
    HasSum (fun k : ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le, hθ.2⟩
  simpa only [circleFourierCoeff, Real.circleAverage, sub_zero]
    using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hlp
theorem fourier_two_pi_one (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp
  <;> ring
theorem fourier_two_pi_nat (k : ℕ) (θ : ℝ) :
    fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k := by
  induction k with
  | zero => simp [fourier_zero]
  | succ k hk =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, hk, fourier_two_pi_one, pow_succ]
theorem circleFourierCoeff_nonneg_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k *
      Real.circleAverage (fun z => f z / z ^ k) 0 r := by
  have hphase (θ : ℝ) :
      fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
    rw [fourier_neg, fourier_two_pi_nat, map_pow, ← Complex.exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add, smul_eq_mul]
    rw [mul_pow, mul_neg, Complex.exp_neg, inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k =
        Real.circleAverage (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r : ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circle_cauchy_coefficient (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    Real.circleAverage (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero, smul_eq_mul, pow_succ]
    field_simp
  rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp
theorem circleFourierCoeff_eq_taylor (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne', circle_cauchy_coefficient f r hr hf]
theorem circleFourierCoeff_negative_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ *
      Real.circleAverage (fun z => z ^ k * f z) 0 r := by
  have hphase (θ : ℝ) :
      fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
        ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
    rw [fourier_two_pi_nat]
    simp only [circleMap, zero_add, mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k : ℤ)) =
        Real.circleAverage (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r : ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circleFourierCoeff_negative_eq_zero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
    circleFourierCoeff f r (-(k : ℤ)) = 0 := by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H : Real.circleAverage (fun z => z ^ k * f z) 0 r = 0 := by
    have H := circleAverage_of_differentiable_on_off_countable
      (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
      (s := (∅ : Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne', zero_mul] using H
  rw [H, mul_zero]
theorem analytic_circle_parseval (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have H := (circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    circleFourierCoeff_eq_taylor f r hr hf, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  rw [← pow_mul]
  ring
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators
namespace EHP
theorem measurable_analytic_taylor_coeff {X : Type*} [MeasurableSpace X]
    (J : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β)) (k : ℕ) :
    Measurable (fun x => iteratedDeriv k (J x) 0 / (k.factorial : ℂ)) := by
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hnz (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
    have H : ‖circleMap 0 r θ‖ = r := by
      simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using
        (circleMap_mem_sphere' (0 : ℂ) r θ)
    intro he
    rw [he, norm_zero] at H
    linarith
  let g : ℝ → X → ℂ := fun θ x => J x (circleMap 0 r θ) / circleMap 0 r θ ^ k
  have hg : Measurable (Function.uncurry g) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      exact ((ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle).div
        ((continuous_circleMap 0 r).pow k) (fun θ => pow_ne_zero k (hnz θ))
    · intro θ
      exact (hm _ (hcircle θ)).div_const _
  have havg : Measurable (fun x => Real.circleAverage (fun β => J x β / β ^ k) 0 r) := by
    simp only [Real.circleAverage, intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos)]
    have hswap : StronglyMeasurable (Function.uncurry (fun x θ => g θ x)) := by
      exact (hg.comp measurable_swap).stronglyMeasurable
    exact hswap.integral_prod_right.measurable.const_smul _
  have he (x : X) := circle_cauchy_coefficient (J x) r hr
    ((ha x).mono (closedBall_subset_ball hrR)) k
  convert havg using 1
  funext x
  exact (he x).symm
theorem measurable_analytic_iterated_deriv {X : Type*} [MeasurableSpace X]
    (J : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β)) (k : ℕ) :
    Measurable (fun x => iteratedDeriv k (J x) 0) := by
  have H := (measurable_analytic_taylor_coeff J R hR ha hm k).mul_const (k.factorial : ℂ)
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simpa only [div_mul_cancel₀ _ hfac] using H
theorem measurable_normalized_sqrt_deriv {X : Type*} [MeasurableSpace X]
    (J H : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hH0 : ∀ x, H x 0 = 1)
    (hpow : ∀ x β, β ∈ ball (0 : ℂ) R → H x β ^ 2 = J x β) (m : ℕ) :
    Measurable (fun x => iteratedDeriv m (H x) 0) := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa only [iteratedDeriv_zero, hH0] using (measurable_const : Measurable (fun _ : X => (1 : ℂ)))
    | succ k =>
      have he (x : X) :
          iteratedDeriv (k + 1) (H x) 0 =
          (iteratedDeriv (k + 1) (J x) 0 -
            ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (H x) 0 * iteratedDeriv (k + 1 - (i + 1)) (H x) 0) / 2 := by
        have heq : (H x * H x) =ᶠ[𝓝 (0 : ℂ)] J x := by
          filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
          simpa only [Pi.mul_apply, ← pow_two] using hpow x β hβ
        have hmul := iteratedDeriv_mul (n := k + 1)
          ((hH x 0 h0).contDiffAt) ((hH x 0 h0).contDiffAt)
        rw [heq.iteratedDeriv_eq (k + 1), Finset.sum_range_succ, Finset.sum_range_succ'] at hmul
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, iteratedDeriv_zero,
          hH0, mul_one, one_mul, Nat.choose_zero_right, Nat.sub_zero] at hmul
        apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
        linear_combination -hmul
      have hm' : Measurable (fun x =>
          (iteratedDeriv (k + 1) (J x) 0 -
            ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (H x) 0 * iteratedDeriv (k + 1 - (i + 1)) (H x) 0) / 2) := by
        apply Measurable.div_const
        apply (measurable_analytic_iterated_deriv J R hR ha hm (k + 1)).sub
        apply Finset.measurable_sum
        intro i hi
        have hi' : i < k := Finset.mem_range.mp hi
        exact ((ih (i + 1) (by omega)).const_mul _).mul (ih (k + 1 - (i + 1)) (by omega))
      convert hm' using 1
      funext x
      exact he x
end EHP
end
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real
namespace EHP
theorem parameter_derivative_of_spatial_derivative
    (f g : ℂ → ℂ → ℂ) (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ β ∈ U, AnalyticOnNhd ℂ (f β) V)
    (hg : ∀ β ∈ U, AnalyticOnNhd ℂ (g β) V)
    (hder : ∀ β ∈ U, ∀ z ∈ V, HasDerivAt (fun t => f t z) (g β z) β)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ B : ℝ, ∀ t ∈ s, ∀ z ∈ V, ‖g t z‖ ≤ B)
    (β z : ℂ) (hβ : β ∈ U) (hz : z ∈ V) :
    HasDerivAt (fun t => deriv (f t) z) (deriv (g β) z) β := by
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hz)
  obtain ⟨s, hs, B, hB⟩ := hbound β hβ
  let k : ℂ → ℂ := fun w => 1 / (w - z) ^ 2
  have hks : ContinuousOn k (sphere z |ρ|) := by
    apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
    intro w hw
    apply pow_ne_zero _
    apply sub_ne_zero.mpr
    intro he
    change w = z at he
    subst w
    have hh : (0 : ℝ) = ρ := by
      simpa only [mem_sphere, dist_self, abs_of_pos hρ] using hw
    linarith
  have hsV : sphere z |ρ| ⊆ V := by
    rw [abs_of_pos hρ]
    exact sphere_subset_closedBall.trans hρV
  have hcf (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * f t w) (sphere z |ρ|) :=
    hks.mul ((hf t ht).continuousOn.mono hsV)
  have hcg (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * g t w) (sphere z |ρ|) :=
    hks.mul ((hg t ht).continuousOn.mono hsV)
  have hI := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := fun t w => k w * f t w) (F' := fun t w => k w * g t w)
    (c := z) (R := ρ) (bound := fun _ => (1 / ρ ^ 2) * B)
    (s := s ∩ U) (inter_mem hs (hU.mem_nhds hβ)) (by
      filter_upwards [hU.mem_nhds hβ] with t ht
      exact ((hcf t ht).comp_continuous (continuous_circleMap z ρ)
        (circleMap_mem_sphere' z ρ)).aestronglyMeasurable)
    (hcf β hβ).circleIntegrable'
    (((hcg β hβ).comp_continuous (continuous_circleMap z ρ)
      (circleMap_mem_sphere' z ρ)).aestronglyMeasurable) (by
      intro w hw t ht
      have hdist : ‖w - z‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
      simp only [norm_mul, k, norm_div, norm_one, norm_pow, hdist]
      exact mul_le_mul_of_nonneg_left (hB t ht.1 w (hsV hw)) (by positivity))
    (circleIntegrable_const _ z ρ) (by
      intro w hw t ht
      exact (hder t ht.2 w (hsV hw)).const_mul (k w))
  let C : ℂ := 2 * (Real.pi : ℂ) * I
  have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
  have hIf (t : ℂ) (ht : t ∈ U) :
      (∮ w in C(z, ρ), k w * f t w) = C * deriv (f t) z := by
    simpa only [k, C, smul_eq_mul] using
      ((hf t ht).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
  have hIg : (∮ w in C(z, ρ), k w * g β w) = C * deriv (g β) z := by
    simpa only [k, C, smul_eq_mul] using
      ((hg β hβ).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
  have H := hI.2.const_mul C⁻¹
  rw [hIg, ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hβ] with t ht
  rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem exists_entire_picard_iterates (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z
theorem picard_iterates_range (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)
theorem picard_iterates_difference (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := picard_iterates_range V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
    calc
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (M * r) * (L * r) ^ (k + 1) := by ring
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem uniform_limit_of_geometric_differences (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  case e'_6 => funext z; rfl
  funext k z
  simp only [Pi.add_apply]
  rw [Finset.sum_range_sub (fun i => F i z), hinit]
  abel
theorem exists_holomorphic_ode_of_bounds (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := exists_entire_picard_iterates V hV a
  have hdiff := picard_iterates_difference V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := uniform_limit_of_geometric_differences F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      picard_iterates_range V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))
theorem exists_holomorphic_ode (V : E → E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := exists_holomorphic_ode_of_bounds V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_on_closedBall (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    Set.EqOn f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))
theorem holomorphic_ode_eventually_unique (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
    hf.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (f 0)
      rw [hf0]
      exact hU)
  have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
    hg.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (g 0)
      rw [hg0]
      exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := holomorphic_ode_unique_on_closedBall (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H
theorem holomorphic_ode_unique (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact holomorphic_ode_eventually_unique V a hV f g
    (Filter.mem_of_superset (hU.mem_nhds h0) hf)
    (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0
end EHP
end
section
open Metric
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem exists_uniform_holomorphic_ode_radius_with_bounds (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
  have hK := isCompact_closedBall (0 : E) (B + 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (hV.continuousOn.mono (Set.subset_univ _))
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (Set.subset_univ _))
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := exists_holomorphic_ode_of_bounds V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H
theorem exists_uniform_holomorphic_ode_radius (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨f, h0, hf, _, _⟩ := H a ha
  exact ⟨f, h0, hf⟩
end EHP
end
section
open Metric Filter Set
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_at (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := holomorphic_ode_eventually_unique V (f c) (hV (f c) (mem_univ _))
    (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
    (by simp) (by simpa using hfg.symm)
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z - c) := by fun_prop
    simpa only [sub_self] using H.tendsto c
  have H' : f =ᶠ[𝓝 c] g := by
    filter_upwards [H.comp_tendsto ht] with z hz
    change f (c + (z - c)) = g (c + (z - c)) at hz
    have he : c + (z - c) = z := by ring
    simpa only [he] using hz
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'
theorem glue_holomorphic_ode {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H
theorem extend_holomorphic_ode_ball (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, Function.comp_apply] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    holomorphic_ode_unique_at V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
      have := dist_triangle (c : ℂ) z (d : ℂ)
      rw [dist_comm (c : ℂ) z] at this
      simp only [mem_ball] at hc hd
      linarith
    have hmc : m ∈ ball (c : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmd : m ∈ ball (d : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
    have he := holomorphic_ode_unique_at V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := glue_holomorphic_ode V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
  · intro z hz
    apply hg z
    obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
      simpa only [mem_ball, dist_comm, add_comm] using hz)
    exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
      by simpa only [mem_ball, dist_comm] using hcz⟩
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem exists_holomorphic_ode_on_ball_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := exists_holomorphic_ode V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
    induction k with
    | zero =>
      obtain ⟨f, hf0, hf⟩ := hex a hab
      refine ⟨f, hf0, fun z hz => hf z ?_⟩
      apply ball_subset_ball (min_le_left δ R)
      simpa only [Nat.cast_zero, zero_add, one_mul] using hz
    | succ k ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let r : ℝ := min (((k : ℝ) + 1) * δ) R
      have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
      obtain ⟨g, hgf, hg⟩ := extend_holomorphic_ode_ball V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
      refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
      apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
      dsimp [r]
      by_cases hk : ((k : ℝ) + 1) * δ ≤ R
      · rw [min_eq_left hk]
        have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
        push_cast at H ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge hk)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hkR : R ≤ ((k : ℝ) + 1) * δ := by
    have H := (div_lt_iff₀ hδ).mp hk
    nlinarith
  simpa only [min_eq_right hkR] using H k
theorem exists_holomorphic_ode_on_unitDisk_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ,
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
  classical
  have hex (R : {r : ℝ // 0 < r ∧ r < 1}) :
      ∃ f : ℂ → E, f 0 = a ∧
        ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
    obtain ⟨B, hB⟩ := hbound R R.property.1 R.property.2
    exact exists_holomorphic_ode_on_ball_of_bound V hV a R B R.property.1 hB
  choose F hF0 hF using hex
  have hcompat (R S : {r : ℝ // 0 < r ∧ r < 1}) (z : ℂ)
      (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
    have hmin : 0 < min R.val S.val := lt_min R.property.1 S.property.1
    have heq := holomorphic_ode_unique V a (hV a (mem_univ _)) (F R) (F S)
      (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hmin)
      (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
    exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
  obtain ⟨f, heq, hf⟩ := glue_holomorphic_ode V
    (fun R : {r : ℝ // 0 < r ∧ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
    F hF hcompat
  refine ⟨f, ?_, ?_⟩
  · let R : {r : ℝ // 0 < r ∧ r < 1} := ⟨1 / 2, by norm_num⟩
    exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    let R : {r : ℝ // 0 < r ∧ r < 1} :=
      ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
    exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)
end EHP
end
section
open Polynomial
namespace EHP
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def deformationRemainder (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem deformation_division (p : ℂ[X]) :
    p ^ 2 = p.derivative * deformationQuotient p + deformationRemainder p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem deformationRemainder_natDegree_lt (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (deformationRemainder p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [deformationRemainder, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHP
end
section
open Polynomial
namespace EHP
def universalMonic (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)
theorem universalMonic_monic (n : ℕ) : (universalMonic n).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
    (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_natDegree (n : ℕ) : (universalMonic n).natDegree = n := by
  rw [universalMonic, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
      (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalMonic n).map (MvPolynomial.eval a) = monicFromCoefficients n a := by
  ext j
  by_cases hj : j < n
  · simp [universalMonic, monicFromCoefficients, coeff_X_pow, hj.ne,
      Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · simp [universalMonic, monicFromCoefficients,
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]
def universalNormalizedDerivative (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) * (universalMonic n).derivative
theorem universalNormalizedDerivative_monic (n : ℕ) (hn : 0 < n) :
    (universalNormalizedDerivative n).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, (universalMonic_monic n).leadingCoeff,
    universalMonic_natDegree, one_mul]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
    ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem universalNormalizedDerivative_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalNormalizedDerivative n).map (MvPolynomial.eval a) =
      C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative := by
  simp only [universalNormalizedDerivative, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, ← derivative_map, universalMonic_specialize]
theorem polynomial_mod_C_mul (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    p % (C a * q) = p % q := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
  congr 1
  rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def universalTargetRemainder (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  (G.map MvPolynomial.C).comp (universalMonic n) %ₘ universalNormalizedDerivative n
theorem universalTargetRemainder_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetRemainder n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative := by
  rw [universalTargetRemainder, map_modByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [modByMonic_eq_mod _ hmon]
  exact polynomial_mod_C_mul _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
theorem analytic_targetRemainder_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative).coeff j)
      Set.univ := by
  have h := AnalyticOnNhd.eval_mvPolynomial ((universalTargetRemainder n G).coeff j)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetRemainder_specialize n hn G a)
  simpa only [coeff_map] using he.symm
end EHP
end
section
open Polynomial Metric
namespace EHP
def targetRemainder (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def targetVectorField (n : ℕ) (G : ℂ[X]) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (targetRemainder G (monicFromCoefficients n a)).coeff j
theorem analytic_targetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (targetVectorField n G) Set.univ :=
  AnalyticOnNhd.pi (fun j : Fin n => analytic_targetRemainder_coeff n hn G j)
theorem targetRemainder_natDegree_lt (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (targetRemainder G p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa only [targetRemainder, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem targetVectorField_top (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n → ℂ) :
    targetVectorField n G a ⟨n - 1, by omega⟩ = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa only [monicFromCoefficients_natDegree] using targetRemainder_natDegree_lt G
    (monicFromCoefficients n a) (by simpa only [monicFromCoefficients_natDegree])
theorem exists_local_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r →
        HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p := by
    subst n
    exact monicFromCoefficients_toFn p hp
  obtain ⟨r, hr, a, ha0, ha⟩ := exists_holomorphic_ode (targetVectorField n G)
    (analytic_targetVectorField n (by omega) G) a₀
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β := by
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  have htop (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
    have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
    rw [ha0] at H
    have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
      change p.coeff (n - 1) = 0
      simpa only [IsCentered, hd] using hc
    exact H.trans hc0
  refine ⟨r, hr, (fun β => monicFromCoefficients n (a β)), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _,
      (monicFromCoefficients_centered n (by omega) _).mpr (htop β hβ)⟩
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
end
section
open Polynomial
namespace EHP
theorem toFn_monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Polynomial.toFn n (monicFromCoefficients n a) = a := by
  funext j
  exact monicFromCoefficients_coeff_low n a j
theorem coefficient_trajectory_properties (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (a : ℂ → Fin n → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (h0 : 0 ∈ U) (hcenter : IsCentered (monicFromCoefficients n (a 0)))
    (ha : ∀ β ∈ U, HasDerivAt a (targetVectorField n G (a β)) β) :
    (∀ β ∈ U, IsCentered (monicFromCoefficients n (a β))) ∧
    (∀ j β, β ∈ U → HasDerivAt (fun t => (monicFromCoefficients n (a t)).coeff j)
      ((targetRemainder G (monicFromCoefficients n (a β))).coeff j) β) := by
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β :=
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  constructor
  · intro β hβ
    apply (monicFromCoefficients_centered n (by omega) _).mpr
    have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ h0
    exact H.trans ((monicFromCoefficients_centered n (by omega) _).mp hcenter)
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
end
section
open Polynomial
namespace EHP
def universalTargetQuotient (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) *
    ((G.map MvPolynomial.C).comp (universalMonic n) /ₘ universalNormalizedDerivative n)
theorem universalTargetQuotient_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetQuotient n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative := by
  rw [universalTargetQuotient, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, map_divByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [divByMonic_eq_div _ hmon, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]
theorem analytic_universal_eval (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
      Set.univ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
  | monomial j a =>
      have ha := AnalyticOnNhd.eval_continuousLinearMap
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) a
      have hz : AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => x.2) Set.univ :=
        fun x _ => (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt x
      simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)
theorem analytic_targetQuotient_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).eval x.2) Set.univ := by
  simpa only [universalTargetQuotient_specialize n hn G] using
    analytic_universal_eval n (universalTargetQuotient n G)
end EHP
end
section
open Polynomial Metric
namespace EHP
def coupledTargetVectorField (n : ℕ) (G : ℂ[X]) (x : (Fin n → ℂ) × ℂ) :
    (Fin n → ℂ) × ℂ :=
  (targetVectorField n G x.1,
    (G.comp (monicFromCoefficients n x.1) /
      (monicFromCoefficients n x.1).derivative).eval x.2)
theorem analytic_coupledTargetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (coupledTargetVectorField n G) Set.univ := by
  have ha : AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => targetVectorField n G x.1) Set.univ :=
    (analytic_targetVectorField n hn G).comp
      (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt x)
      (Set.mapsTo_univ _ _)
  exact ha.prod (analytic_targetQuotient_eval n hn G)
theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n) :
    monicFromCoefficients n (Polynomial.toFn n p) = p := by
  subst n
  exact monicFromCoefficients_toFn p hp
theorem exists_local_source_trajectory (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (r : ℝ) (hr : 0 < r)
    (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β)
    (z : ℂ) :
    ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
      ∀ β ∈ ball (0 : ℂ) ρ,
        HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hder j β hβ
  obtain ⟨s, hs, γ, hγ0, hγ⟩ := exists_holomorphic_ode (coupledTargetVectorField n G)
    (analytic_coupledTargetVectorField n (by omega) G) (a 0, z)
  let ρ : ℝ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := min_le_right _ _
  have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
    apply holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
      a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    · intro β hβ
      exact ha β (ball_subset_ball hρr hβ)
    · intro β hβ
      exact (hγ β (ball_subset_ball hρs hβ)).fst
    · rfl
    · simpa only [hγ0]
  refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
  · simpa only [hγ0]
  · intro β hβ
    have H := (hγ β (ball_subset_ball hρs hβ)).snd
    change HasDerivAt (fun β => (γ β).2)
      ((G.comp (monicFromCoefficients n (γ β).1) /
        (monicFromCoefficients n (γ β).1).derivative).eval (γ β).2) β at H
    have he : a β = (γ β).1 := heq hβ
    rwa [← he, haeq β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem polynomial_family_eval_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (F t).eval (φ t))
      (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
  have H := HasDerivAt.fun_sum (u := Finset.range N)
    (fun j hj => (hF j (Finset.mem_range.mp hj)).mul (hφ.pow j))
  simp only [Pi.mul_apply, Pi.pow_apply] at H
  have he : (∑ j ∈ Finset.range N,
      (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
      R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
    rw [Finset.sum_add_distrib, ← eval_eq_sum_range' hR,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N hN.self_of_nhds,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hN] with t ht
  exact eval_eq_sum_range' ht (φ t)
theorem polynomial_source_flow_eval (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X])
    (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    omega
  have H := polynomial_family_eval_hasDerivAt F (targetRemainder G (F β)) φ _ β (n + 1)
    (hdegree.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
    (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
  simpa only [eval_add, eval_mul, eval_comp, targetRemainder, add_comm] using he.symm
end EHP
end
section
namespace EHP
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
theorem mobius_denominator_ne_zero {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - β * w ≠ 0 := by
  intro h
  have hm : β * w = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖β * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
  simp [hm] at hlt
theorem mobius_inverse {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    mobius (-β) (mobius β w) = w := by
  have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
    dsimp [mobius]
    field_simp
    ring
  rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]
theorem mobius_parameter_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
  have h := (hasDerivAt_const β w).div
    ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  dsimp [mobius]
  field_simp [hw]
  ring
theorem norm_sq_one_add (z : ℂ) :
    ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring
theorem norm_eq_norm_one_add_iff (β u : ℂ) :
    ‖u‖ = ‖1 + β * u‖ ↔
      (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (1 + β * u)),
    norm_sq_one_add, norm_mul, mul_pow]
  constructor <;> intro h <;> nlinarith
theorem moving_circle_eq (β : ℂ) (hβ : ‖β‖ < 1) :
    mobius β '' {w : ℂ | ‖w‖ = 1} =
      {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (norm_eq_norm_one_add_iff β (mobius β w)).mp
    have hd := mobius_denominator_ne_zero hβ hw.le
    have he : mobius β w = w * (1 + β * mobius β w) := by
      have hcancel : mobius β w * (1 - β * w) = w := by
        exact div_mul_cancel₀ w hd
      linear_combination hcancel
    calc
      ‖mobius β w‖ = ‖w * (1 + β * mobius β w)‖ := congrArg norm he
      _ = ‖1 + β * mobius β w‖ := by rw [norm_mul, hw, one_mul]
  · intro h
    have he := (norm_eq_norm_one_add_iff β u).mpr h
    have hd : 1 + β * u ≠ 0 := by
      intro hz
      have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
      simp [hu] at hz
    refine ⟨mobius (-β) u, ?_, ?_⟩
    · dsimp [mobius]
      rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
    · simpa using mobius_inverse (β := -β) (w := u) (by simpa using hd)
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem riccati_solution_eq_mobius (f : ℂ → ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
    (hf0 : f 0 = w) (hpole : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
    Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
  apply holomorphic_ode_unique (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
    f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
  · intro β hβ
    exact mobius_parameter_hasDerivAt (hpole β hβ)
  · exact hf0
  · simp [mobius]
theorem mobius_denominator_ne_zero_of_norm_lt (β w : ℂ)
    (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
  have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
  have hnorm : ‖β * w‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β]
  intro he
  have hm : β * w = 1 := (sub_eq_zero.mp he).symm
  rw [hm, norm_one] at hnorm
  exact lt_irrefl _ hnorm
theorem exists_local_mobius_lift (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
        (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
        (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
  obtain ⟨r, hr, F, hF0, hF, hder⟩ := exists_local_polynomial_flow n hn (X ^ 2) p hp hd hc
  refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro z
    obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := exists_local_source_trajectory n hn (X ^ 2) F r hr
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hder z
    let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρs : ρ ≤ s := min_le_left _ _
    have hρr : ρ ≤ r := hρs.trans hsr
    have heval (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
        HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
      have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
      have hdeg : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
      simpa only [eval_pow, eval_X] using polynomial_source_flow_eval F φ (X ^ 2) β n hn
        hdeg (fun j => hder j β hb) (hφ β (ball_subset_ball hρs hβ))
    refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
    · intro β hβ
      simpa only [pow_comp, X_comp, deformationQuotient] using
        hφ β (ball_subset_ball hρs hβ)
    · apply riccati_solution_eq_mobius (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ heval
      · simp only [hF0, hφ0]
      · intro β hβ
        apply mobius_denominator_ne_zero_of_norm_lt
        have H : ‖β‖ < ρ := by simpa using hβ
        exact H.trans_le (min_le_right _ _)
end EHP
end
section
namespace EHP
theorem holomorphic_linear_ode_zero (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := holomorphic_ode_unique V (0, 0) hV
    (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
    (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
    (fun z _ => by simpa only [V, mul_zero] using!
      (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
    (by simp only [hf0]) rfl
  intro z hz
  exact congrArg Prod.snd (H hz)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem analytic_targetQuotient_derivative_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).derivative.eval x.2) Set.univ := by
  have H := analytic_universal_eval n (universalTargetQuotient n G).derivative
  simpa only [← derivative_map, universalTargetQuotient_specialize n hn G] using H
end EHP
end
section
open Polynomial
namespace EHP
theorem polynomial_iterate_derivative_add (m : ℕ) (p q : ℂ[X]) :
    Polynomial.derivative^[m] (p + q) =
      Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
theorem iterate_derivative_mul_eval_two (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p * q)).eval z =
      (Polynomial.derivative^[m] p).eval z * q.eval z +
        (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
  classical
  rw [iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hs]
  · simp [Function.iterate_zero_apply, Function.iterate_one, mul_assoc]
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj2 : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    rw [hp (m - j) (by omega)]
    simp
theorem iterate_derivative_sq_eval (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p ^ 2)).eval z =
      2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
  classical
  rw [pow_two, iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp
  rw [← Finset.sum_subset hs]
  · simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ m), Nat.choose_zero_right,
      Nat.sub_zero, Function.iterate_zero_apply, Nat.cast_one, one_mul,
      Nat.choose_self, Nat.sub_self, eval_one]
    ring
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj0 : j ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.1
    have hjne : j ≠ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.2
    rw [hp j (by omega) (by omega)]
    simp
theorem deformation_jet_algebra (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (deformationRemainder p)).eval z +
        (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
      (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
        (Polynomial.derivative^[m] p).eval z := by
  have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
    (deformation_division p)
  rw [polynomial_iterate_derivative_add, eval_add,
    iterate_derivative_sq_eval p z m hm hp,
    iterate_derivative_mul_eval_two p.derivative (deformationQuotient p) z m hm] at H
  · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
    linear_combination -H
  · intro j hj
    have he : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he]
    exact hp (j + 1) (by omega) (by omega)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem polynomial_family_jet_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N m : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((Polynomial.derivative^[m] R).eval (φ β) +
        (Polynomial.derivative^[m + 1] (F β)).eval (φ β) * φ') β := by
  have hN' : ∀ᶠ t in 𝓝 β, (Polynomial.derivative^[m] (F t)).natDegree < N := by
    filter_upwards [hN] with t ht
    exact (natDegree_iterate_derivative (F t) m).trans_lt ((Nat.sub_le _ _).trans_lt ht)
  have hR' : (Polynomial.derivative^[m] R).natDegree < N :=
    (natDegree_iterate_derivative R m).trans_lt ((Nat.sub_le _ _).trans_lt hR)
  have hcoeff (j : ℕ) : HasDerivAt
      (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
      ((Polynomial.derivative^[m] R).coeff j) β := by
    simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
      (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => Polynomial.derivative^[m] (F t))
    (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => hcoeff j) hφ
  simpa only [Function.iterate_succ_apply'] using H
theorem deformation_jet_hasDerivAt (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hlower : ∀ j, 1 ≤ j → j < m →
      (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
        (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (deformationRemainder (F β)).natDegree < n + 1 := by
    have H := deformationRemainder_natDegree_lt (F β) (by omega)
    omega
  have H := polynomial_family_jet_hasDerivAt F (deformationRemainder (F β)) φ _ β (n + 1) m
    (hdegree.mono (fun t ht => by omega)) hR hF hφ
  rwa [deformation_jet_algebra (F β) (φ β) m hm hlower] at H
theorem critical_jets_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (M : ℕ) (hinit : ∀ j, 1 ≤ j → j ≤ M →
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
    ∀ m, 1 ≤ m → m ≤ M → ∀ β ∈ U,
      (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) (X ^ 2)).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change ((X ^ 2).comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    simp only [haeq β hβ, pow_comp, X_comp, deformationQuotient]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hMm
    have hA : AnalyticAt ℂ
        (fun β => 2 * (F β).eval (φ β) -
          (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
      ((analyticOnNhd_const.mul heval).sub (analyticOnNhd_const.mul hQ)) 0 h0
    apply holomorphic_linear_ode_zero _ _ U hU hUc h0 hA _ (hinit m hm hMm)
    intro β hβ
    exact deformation_jet_hasDerivAt n hn F φ β m hm
      (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
      (fun j => hder j β hβ) (hφ β hβ)
      (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
theorem critical_multiplicity_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
      (F β).derivative.rootMultiplicity (φ β) := by
  let M := (F 0).derivative.rootMultiplicity (φ 0)
  have hinit (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
    have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
    change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
    exact H
  have H := critical_jets_along_source_trajectory n hn F φ U hU hUc h0 hF hder hφ M hinit
  intro β hβ
  by_cases hM : M = 0
  · change M ≤ _
    simp only [hM, Nat.zero_le]
  · have hneq : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
      rw [(hF β hβ).2]
      omega)
    have Hmult := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (p := (F β).derivative) (t := φ β) (n := M - 1) hneq (fun j hj => by
        change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
        rw [← Function.iterate_succ_apply]
        exact H (j + 1) (by omega) (by omega) β hβ)
    change M ≤ _
    omega
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem roots_map_of_multiplicity_bounds (p q : ℂ[X]) (f : ℂ → ℂ)
    (hd : p.natDegree = q.natDegree)
    (hinj : Set.InjOn f {z | z ∈ p.roots})
    (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
    p.roots.map f = q.roots := by
  classical
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro w
    by_cases hw : w ∈ p.roots.map f
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      rw [Multiset.count_map_eq_count f p.roots hinj z hz, count_roots, count_roots]
      exact hm z hz
    · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
  · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]
theorem finite_trajectories_eventually_injective (S : Finset ℂ) (φ : ℂ → ℂ → ℂ)
    (hinit : ∀ z ∈ S, φ z 0 = z) (hcont : ∀ z ∈ S, ContinuousAt (φ z) 0) :
    ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
  classical
  have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β → z = w := by
    apply (eventually_all_finset S).mpr
    intro z hz
    apply (eventually_all_finset S).mpr
    intro w hw
    by_cases hzw : z = w
    · exact Eventually.of_forall (fun _ _ => hzw)
    · have Hne := ((hcont z hz).ne_iff_eventually_ne (hcont w hw)).mp
        (by simpa only [hinit z hz, hinit w hw] using hzw)
      filter_upwards [Hne] with β hβ
      exact fun h => False.elim (hβ h)
  exact H
theorem exists_local_mobius_critical_values (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ᶠ β in 𝓝 (0 : ℂ),
        (F β).derivative.roots.map (F β).eval =
          p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
  classical
  obtain ⟨r, hr, F, hF0, hF, hder, hsource⟩ := exists_local_mobius_lift n hn p hp hd hc
  choose ρ hρ hρr φ hφ0 hφ hcomp using hsource
  let S := p.derivative.roots.toFinset
  have hcont (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
  have hinj := finite_trajectories_eventually_injective S φ
    (fun z _ => hφ0 z) (fun z _ => hcont z)
  have hballs : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
    (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
  refine ⟨r, hr, F, hF0, hF, hder, ?_⟩
  filter_upwards [hinj, hballs, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
  have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
      p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
    have H := critical_multiplicity_along_source_trajectory n hn F (φ z)
      (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
      (mem_ball_self (hρ z))
      (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
        (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
      (fun j t ht => hder j t (ball_subset_ball (hρr z) ht)) (hφ z)
      β (hballsβ z (by simpa [S] using hz))
    simpa only [hF0, hφ0 z] using H
  have hmap := roots_map_of_multiplicity_bounds p.derivative (F β).derivative
    (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
    (by simpa only [S, Multiset.coe_toFinset] using hinjβ) hm
  rw [← hmap, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro z hz
  exact hcomp z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial
namespace EHP
def universalCriticalResultant (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
  Polynomial.resultant (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n
def criticalResultant (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
  Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n
theorem universalCriticalResultant_specialize (n : ℕ) (a : Fin n → ℂ) (w : ℂ) :
    MvPolynomial.eval a (universalCriticalResultant n w) =
      criticalResultant n (monicFromCoefficients n a) w := by
  have h₁ := universalNormalizedDerivative_specialize n a
  have h₂ : (universalMonic n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
      monicFromCoefficients n a - C w := by
    rw [Polynomial.map_sub, universalMonic_specialize, Polynomial.map_C, MvPolynomial.eval_C]
  exact (resultant_map_map (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
      (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)
theorem analytic_criticalResultant (n : ℕ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun a : Fin n → ℂ => criticalResultant n (monicFromCoefficients n a) w)
      Set.univ := by
  simpa only [universalCriticalResultant_specialize] using
    AnalyticOnNhd.eval_mvPolynomial (universalCriticalResultant n w)
theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    criticalResultant n p w =
      (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
  have hn0 : 0 < p.natDegree := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm : C (n : ℂ)⁻¹ * p.derivative = normalizedDerivative p := by
    simp only [normalizedDerivative, hd]
  have hdegree : (p - C w).natDegree ≤ n := by
    simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
  have H := resultant_eq_prod_eval (normalizedDerivative p) (p - C w) n hdegree
    (IsAlgClosed.splits _)
  rw [normalizedDerivative_natDegree p hn0, hd,
    (normalizedDerivative_monic p hp hn0).leadingCoeff, one_pow, one_mul] at H
  change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
  rw [hnorm, H]
  simp only [normalizedDerivative, hd, roots_C_mul _ (inv_ne_zero hnc),
    eval_sub, eval_C]
theorem criticalResultant_eq_zero_of_critical (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
    criticalResultant n p (p.eval z) = 0 := by
  rw [criticalResultant_eq_product n (by omega) p hp hd]
  apply Multiset.prod_eq_zero
  apply Multiset.mem_map.mpr
  exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩
end EHP
end
section
open Polynomial
namespace EHP
theorem polynomial_flows_unique (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
    (F H : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ U, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ U → HasDerivAt (fun t => (H t).coeff j)
      ((targetRemainder G (H β)).coeff j) β)
    (hinit : F 0 = H 0) : Set.EqOn F H U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  let b : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (H β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have hbeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (b β) = H β :=
    monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hdF j β hβ
  have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (targetVectorField n G (b β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, hbeq β hβ] using! hdH j β hβ
  have hba : b 0 = a 0 := by simp only [a, b, hinit]
  have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
    (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
    a b U hU hUc h0 ha hb rfl hba
  intro β hβ
  rw [← haeq β hβ, ← hbeq β hβ, heq hβ]
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem analytic_multiset_product (s : Multiset ℂ) (f : ℂ → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
    AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
  | @cons z s ih =>
    have hz := hf z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
    simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs
theorem mobius_flow_local_critical_values (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β) :
    ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
      (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
  obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := exists_local_mobius_critical_values n hn
    (F 0) (hF 0 h0).1 (hF 0 h0).2 hcenter
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let ρ : ℝ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  have hsubr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsubU : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H
    (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    (fun β hβ => hF β (hsubU hβ))
    (fun β hβ => ⟨(hH β (hsubr hβ)).1, (hH β (hsubr hβ)).2.1⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hder j β (hsubU hβ)))
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hdH j β (hsubr hβ))) hH0.symm
  filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
  rw [heq hβ]
  exact hcvβ
theorem mobius_flow_critical_resultant (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (w : ℂ) :
    ∀ β ∈ U, criticalResultant n (F β) w =
      ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hl : AnalyticOnNhd ℂ (fun β => criticalResultant n (F β) w) U := by
    have H := (analytic_criticalResultant n w).comp ha (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change criticalResultant n (monicFromCoefficients n (a β)) w = _
    rw [haeq β hβ]
  have hr : AnalyticOnNhd ℂ
      (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
    apply analytic_multiset_product
    intro z hz
    apply AnalyticOnNhd.sub _ analyticOnNhd_const
    exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
      fun β hβ => (mobius_parameter_hasDerivAt (hpole β hβ z hz)).differentiableAt.differentiableWithinAt
      ).analyticOnNhd hU
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
  have hcv := mobius_flow_local_critical_values n hn F U hU h0 hF hcenter hder
  filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
  rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
  have H := congrArg (fun s : Multiset ℂ => (s.map (fun v => v - w)).prod) hcvβ
  simpa only [Multiset.map_map, Function.comp_apply] using H
theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
    ∃ z, IsCriticalPoint (F 0) z ∧ (F β).eval ζ = mobius β ((F 0).eval z) := by
  have H := mobius_flow_critical_resultant n hn F U hU hUc h0 hF hcenter hder hpole
    ((F β).eval ζ) β hβ
  rw [criticalResultant_eq_zero_of_critical n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
  obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
  exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Polynomial Metric
namespace EHP
theorem mobius_denominator_norm_lower (β v : ℂ) (r : ℝ)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    1 - r ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg β)).trans (by simpa using hβ)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith
theorem mobius_norm_bound (β v : ℂ) (r : ℝ) (hr : r < 1)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    ‖mobius β v‖ ≤ 1 / (1 - r) := by
  have hd := mobius_denominator_norm_lower β v r hβ hv
  have hp : 0 < 1 - r := by linarith
  have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
  simp only [mobius, norm_div]
  exact div_le_div₀ zero_le_one hv hp hd
theorem mobius_flow_critical_value_bound (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hinit : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
    ∀ β ∈ U, ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
  have hpole (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
      1 - β * (F 0).eval z ≠ 0 := by
    have hcv := hinit z ((mem_roots (derivative_ne_zero.mpr
      (by rw [(hF 0 h0).2]; omega))).mp hz)
    have H := mobius_denominator_norm_lower β ((F 0).eval z) r
      (by simpa using hUr hβ) hcv
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
  intro β hβ ζ hζ
  obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow n hn F U hU hUc h0 hF
    hcenter hder hpole β hβ ζ hζ
  rw [he]
  exact mobius_norm_bound β ((F 0).eval z) r hr (by simpa using hUr hβ) (hinit z hz)
theorem exists_mobius_flow_coefficient_bound (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : r < 1) :
    ∃ B : ℝ, ∀ (F : ℂ → ℂ[X]) (U : Set ℂ),
      IsOpen U → IsPreconnected U → 0 ∈ U →
      (∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1) →
      U ⊆ closedBall (0 : ℂ) r → ∀ β ∈ U, ‖Polynomial.toFn n (F β)‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_norm_bound_of_critical_values n hn (1 / (1 - r))
  refine ⟨B, ?_⟩
  intro F U hU hUc h0 hF hder hinit hUr β hβ
  apply hB
  have heq := monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
  change IsCentered (monicFromCoefficients n (Polynomial.toFn n (F β))) ∧ _
  rw [heq]
  exact ⟨(hF β hβ).2.2, mobius_flow_critical_value_bound n hn F U hU hUc h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder hinit r hr hUr β hβ⟩
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem exists_global_mobius_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p :=
    monicFromCoefficients_toFn_of_degree p n hp hd
  have hex := exists_holomorphic_ode_on_unitDisk_of_bound (targetVectorField n (X ^ 2))
    (analytic_targetVectorField n (by omega) (X ^ 2)) a₀
  obtain ⟨a, ha0, ha⟩ := hex (by
    intro R hR hR1
    obtain ⟨B, hB⟩ := exists_mobius_flow_coefficient_bound n hn R hR1
    refine ⟨B, ?_⟩
    intro r hr hrR f hf0 hf
    let F : ℂ → ℂ[X] := fun β => monicFromCoefficients n (f β)
    have hinit : F 0 = p := by simp only [F, hf0, ha₀]
    obtain ⟨hcen, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) f
      (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr)
      (by simpa only [hf0, ha₀]) hf
    have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
        (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) :=
      ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcen β hβ⟩
    have hder' : ∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β := by
      simpa only [F, targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
    have H := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      (mem_ball_self hr) hF hder' (by simpa only [hinit])
      ((ball_subset_ball hrR).trans ball_subset_closedBall)
    simpa only [F, toFn_monicFromCoefficients] using H)
  obtain ⟨hcenter, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) a
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self zero_lt_one) (by simpa only [ha0, ha₀]) ha
  refine ⟨fun β => monicFromCoefficients n (a β), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcenter β hβ⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
end EHP
end
section
open Polynomial
namespace EHP
theorem norm_source_le_coefficients_eval (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) (z : ℂ) :
    ‖z‖ ≤ ‖a‖ + ‖(monicFromCoefficients n a).eval z‖ + 1 := by
  let p := monicFromCoefficients n a
  let w := p.eval z
  let q := p - C w
  have hp : p.Monic := monicFromCoefficients_monic n a
  have hd : p.natDegree = n := monicFromCoefficients_natDegree n a
  have hq : q.Monic := hp.sub_of_left (degree_lt_degree (by simpa only [natDegree_C, hd]))
  have hqd : q.natDegree = n := by simp only [q, natDegree_sub_C, hd]
  have hroot : q.IsRoot z := by simp [q, w]
  have hc (j : ℕ) (hj : j ∈ Finset.range q.natDegree) :
      ‖q.coeff j‖₊ ≤ ‖a‖₊ + ‖w‖₊ := by
    have hjn : j < n := by simpa only [Finset.mem_range, hqd] using hj
    have hlow : p.coeff j = a ⟨j, hjn⟩ := monicFromCoefficients_coeff_low n a ⟨j, hjn⟩
    have H : ‖q.coeff j‖ ≤ ‖a‖ + ‖w‖ := by
      calc
        ‖q.coeff j‖ = ‖a ⟨j, hjn⟩ - (C w).coeff j‖ := by simp only [q, coeff_sub, hlow]
        _ ≤ ‖a ⟨j, hjn⟩‖ + ‖(C w).coeff j‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + ‖w‖ := add_le_add (norm_le_pi_norm a ⟨j, hjn⟩) (by
          by_cases hj0 : j = 0
          · simp only [hj0, coeff_C_zero, le_refl]
          · simp only [coeff_C_of_ne_zero hj0, norm_zero, norm_nonneg])
    exact_mod_cast H
  have H : q.cauchyBound ≤ ‖a‖₊ + ‖w‖₊ + 1 := by
    simp only [Polynomial.cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le hc) le_rfl
  have H' := hroot.norm_lt_cauchyBound hq.ne_zero
  exact_mod_cast H'.le.trans H
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem coupled_mobius_flow_properties (n : ℕ) (hn : 2 ≤ n)
    (γ : ℂ → (Fin n → ℂ) × ℂ) (r : ℝ) (hr : 0 < r)
    (hγ : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt γ (coupledTargetVectorField n (X ^ 2) (γ β)) β)
    (hc : IsCentered (monicFromCoefficients n (γ 0).1)) :
    (∀ β ∈ ball (0 : ℂ) r, IsCentered (monicFromCoefficients n (γ β).1)) ∧
    (∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (monicFromCoefficients n (γ t).1).coeff j)
        ((deformationRemainder (monicFromCoefficients n (γ β).1)).coeff j) β) ∧
    (∀ β ∈ ball (0 : ℂ) r,
      HasDerivAt (fun t => (monicFromCoefficients n (γ t).1).eval (γ t).2)
        (((monicFromCoefficients n (γ β).1).eval (γ β).2) ^ 2) β) := by
  obtain ⟨hcen, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) (fun t => (γ t).1)
    (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hc
    (fun β hβ => (hγ β hβ).fst)
  refine ⟨hcen, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro β hβ
    simpa only [eval_pow, eval_X] using
      polynomial_source_flow_eval (fun t => monicFromCoefficients n (γ t).1)
        (fun t => (γ t).2) (X ^ 2) β n hn
        (Eventually.of_forall (fun _ => monicFromCoefficients_natDegree n _))
        (fun j => hder j β hβ) (hγ β hβ).snd
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem source_trajectories_eq_of_eq_at (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ ψ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hψ : ∀ β ∈ U, HasDerivAt ψ ((deformationQuotient (F β)).eval (ψ β)) β)
    (β₀ : ℂ) (hβ₀ : β₀ ∈ U) (heq : φ β₀ = ψ β₀) : EqOn φ ψ U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n (X ^ 2) (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      haeq β hβ, deformationRemainder] using! hder j β hβ
  have hφpair (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => (a t, φ t))
        (coupledTargetVectorField n (X ^ 2) (a β, φ β)) β := by
    simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq β hβ, deformationQuotient]
      using! (ha β hβ).prodMk (hφ β hβ)
  have hψpair (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => (a t, ψ t))
        (coupledTargetVectorField n (X ^ 2) (a β, ψ β)) β := by
    simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq β hβ, deformationQuotient]
      using! (ha β hβ).prodMk (hψ β hβ)
  have H := holomorphic_ode_unique_at (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2))
    (fun t => (a t, φ t)) (fun t => (a t, ψ t)) U hU hUc β₀ hβ₀ hφpair hψpair
    (by rw [heq])
  intro β hβ
  exact congrArg Prod.snd (H hβ)
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem mobius_denominator_norm_lower_general (β v : ℂ) (r : ℝ) (hβ : ‖β‖ ≤ r) :
    1 - r * ‖v‖ ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hβ (norm_nonneg v)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith
theorem mobius_norm_bound_general (β v : ℂ) (r : ℝ) (hr : r * ‖v‖ < 1)
    (hβ : ‖β‖ ≤ r) : ‖mobius β v‖ ≤ ‖v‖ / (1 - r * ‖v‖) := by
  have hd := mobius_denominator_norm_lower_general β v r hβ
  simp only [mobius, norm_div]
  exact div_le_div₀ (norm_nonneg v) le_rfl (by linarith) hd
theorem exists_coupled_mobius_flow_on_ball (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖p.eval z‖ < 1) :
    ∃ γ : ℂ → (Fin n → ℂ) × ℂ, γ 0 = (Polynomial.toFn n p, z) ∧
      ∀ β ∈ ball (0 : ℂ) R, HasDerivAt γ (coupledTargetVectorField n (X ^ 2) (γ β)) β := by
  have hpcoeff := monicFromCoefficients_toFn_of_degree p n hp hd
  obtain ⟨B, hB⟩ := exists_mobius_flow_coefficient_bound n hn R hR1
  let C : ℝ := ‖p.eval z‖ / (1 - R * ‖p.eval z‖)
  apply exists_holomorphic_ode_on_ball_of_bound (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2)) (Polynomial.toFn n p, z)
    R (max B (B + C + 1)) hR
  intro r hr hrR γ hγ0 hγ
  let F : ℂ → ℂ[X] := fun β => monicFromCoefficients n (γ β).1
  have hF0 : F 0 = p := by simp only [F, hγ0, hpcoeff]
  have hφ0 : (γ 0).2 = z := by simp only [hγ0]
  obtain ⟨hcen, hder, heval⟩ := coupled_mobius_flow_properties n hn γ r hr hγ
    (by simpa only [hγ0, hpcoeff])
  have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) :=
    ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcen β hβ⟩
  have hcoef := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (mem_ball_self hr) hF hder (by simpa only [hF0])
    ((ball_subset_ball hrR).trans ball_subset_closedBall)
  have hid := riccati_solution_eq_mobius (fun t => (F t).eval (γ t).2) (p.eval z) r hr
    heval (by simp only [hF0, hφ0]) (by
      intro β hβ
      have hb : ‖β‖ ≤ R := (show ‖β‖ < r by simpa using hβ).le.trans hrR
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖p.eval z‖)
        (mobius_denominator_norm_lower_general β (p.eval z) R hb)))
  intro β hβ
  have haB : ‖(γ β).1‖ ≤ B := by simpa only [F, toFn_monicFromCoefficients] using hcoef β hβ
  have hvB : ‖(F β).eval (γ β).2‖ ≤ C := by
    have he : (F β).eval (γ β).2 = mobius β (p.eval z) := hid hβ
    rw [he]
    exact mobius_norm_bound_general β (p.eval z) R hz
      ((show ‖β‖ < r by simpa using hβ).le.trans hrR)
  apply norm_prod_le_iff.mpr
  refine ⟨haB.trans (le_max_left _ _), ?_⟩
  exact (norm_source_le_coefficients_eval n (by omega) (γ β).1 (γ β).2).trans
    ((add_le_add (add_le_add haB hvB) le_rfl).trans (le_max_right _ _))
theorem mobius_source_trajectory_on_ball (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    ∃ φ : ℂ → ℂ, φ 0 = z ∧
      (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
      (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  obtain ⟨γ, hγ0, hγ⟩ := exists_coupled_mobius_flow_on_ball n hn (F 0)
    (hF 0 h0).1 (hF 0 h0).2.1 (hF 0 h0).2.2 hcv R hR hR1 z hz
  let H : ℂ → ℂ[X] := fun β => monicFromCoefficients n (γ β).1
  have hH0 : H 0 = F 0 := by
    simp only [H, hγ0]
    exact monicFromCoefficients_toFn_of_degree (F 0) n (hF 0 h0).1 (hF 0 h0).2.1
  obtain ⟨_, hdH, hval⟩ := coupled_mobius_flow_properties n hn γ R hR hγ
    (by change IsCentered (H 0); rw [hH0]; exact (hF 0 h0).2.2)
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H (ball (0 : ℂ) R)
    isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
    (fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩)
    (fun _ _ => ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder j β (hsub hβ))
    (by simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder, H] using hdH) hH0.symm
  have hid := riccati_solution_eq_mobius (fun t => (H t).eval (γ t).2) ((F 0).eval z) R
    hR hval (by simp only [hH0, hγ0]) (by
      intro β hβ
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
        (mobius_denominator_norm_lower_general β ((F 0).eval z) R
          (show ‖β‖ < R by simpa using hβ).le)))
  refine ⟨fun β => (γ β).2, by simp only [hγ0], ?_, ?_⟩
  · intro β hβ
    have Hder : HasDerivAt (fun t => (γ t).2)
        ((deformationQuotient (H β)).eval (γ β).2) β := by
      simpa only [coupledTargetVectorField, pow_comp, X_comp, deformationQuotient, H]
        using (show HasDerivAt (fun t => (γ t).2)
          (coupledTargetVectorField n (X ^ 2) (γ β)).2 β from (hγ β hβ).snd)
    rwa [← heq hβ] at Hder
  · intro β hβ
    rw [heq hβ]
    exact hid hβ
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
theorem holomorphic_ode_stability (V : E → E) (f g : ℂ → E)
    (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
    (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ‖f β - g β‖ ≤ ‖f 0 - g 0‖ * Real.exp (‖β‖ * L) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * β ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right] at hβ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg β) ht.2).trans_lt hβ
  let u : ℝ → E := fun t => f ((t : ℂ) * β) - g ((t : ℂ) * β)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u (β • (V (f ((t : ℂ) * β)) - V (g ((t : ℂ) * β)))) t := by
    have htder : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
        using Complex.ofRealCLM.hasDerivAt.mul_const β
    simpa only [Function.comp_def, u] using!
      ((hf _ (hpath t ht)).sub (hg _ (hpath t ht))).scomp t htder
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (δ := ‖f 0 - g 0‖) (K := ‖β‖ * L) (ε := 0)
    (by simp [u]) (by
      intro t ht
      rw [norm_smul]
      have H := mul_le_mul_of_nonneg_left (hL _ (hpath t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
      simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
  simpa only [u, Complex.ofReal_one, one_mul, sub_zero, mul_one, gronwallBound_ε0] using H
theorem holomorphic_ode_reverse_stability (V : E → E) (f g : ℂ → E)
    (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
    (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ‖f 0 - g 0‖ ≤ ‖f β - g β‖ * Real.exp (‖β‖ * L) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - (t : ℂ)) * β ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right] at hβ ⊢
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
    exact (mul_le_of_le_one_left (norm_nonneg β) (by linarith [ht.1] : 1 - t ≤ 1)).trans_lt hβ
  let u : ℝ → E := fun t => f ((1 - (t : ℂ)) * β) - g ((1 - (t : ℂ)) * β)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u ((-β) •
        (V (f ((1 - (t : ℂ)) * β)) - V (g ((1 - (t : ℂ)) * β)))) t := by
    have htder : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) * β) (-β) t := by
      simpa only [Pi.sub_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
        zero_sub, neg_mul, one_mul]
        using! ((hasDerivAt_const t (1 : ℂ)).sub Complex.ofRealCLM.hasDerivAt).mul_const β
    simpa only [Function.comp_def, u] using!
      ((hf _ (hpath t ht)).sub (hg _ (hpath t ht))).scomp t htder
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (δ := ‖f β - g β‖) (K := ‖β‖ * L) (ε := 0)
    (by simp [u]) (by
      intro t ht
      rw [norm_smul, norm_neg]
      have H := mul_le_mul_of_nonneg_left (hL _ (hpath t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
      simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
  simpa only [u, Complex.ofReal_one, sub_self, zero_mul, sub_zero, mul_one,
    gronwallBound_ε0] using H
variable [CompleteSpace E] [ProperSpace E]
theorem exists_lipschitz_bound_on_bounded_states (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (B : ℝ) :
    ∃ L ≥ (0 : ℝ), ∀ x y : E, ‖x‖ ≤ B → ‖y‖ ≤ B →
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (subset_univ _))
  refine ⟨max L₀ 0, le_max_right _ _, ?_⟩
  intro x y hx hy
  exact (convex_closedBall (0 : E) B).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hV z (mem_univ _)).differentiableAt)
    (fun z hz => (hL₀ z hz).trans (le_max_left _ _))
    (by simpa using hy) (by simpa using hx)
end EHP
end
section
open Polynomial Metric Set
open scoped NNReal
namespace EHP
theorem coupled_of_polynomial_source_flows (n : ℕ) (F : ℂ → ℂ[X])
    (φ : ℂ → ℂ) (β : ℂ) (hF : (F β).Monic) (hd : (F β).natDegree = n)
    (hder : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    HasDerivAt (fun t => (Polynomial.toFn n (F t), φ t))
      (coupledTargetVectorField n (X ^ 2) (Polynomial.toFn n (F β), φ β)) β := by
  have haeq := monicFromCoefficients_toFn_of_degree (F β) n hF hd
  have ha : HasDerivAt (fun t => Polynomial.toFn n (F t))
      (targetVectorField n (X ^ 2) (Polynomial.toFn n (F β))) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      haeq, deformationRemainder] using! hder j
  simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq, deformationQuotient]
    using! ha.prodMk hφ
theorem source_family_bilipschitz (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (Φ β) {z | R * ‖(F 0).eval z‖ < 1} ∧
      ∀ z w : ℂ, R * ‖(F 0).eval z‖ < 1 → R * ‖(F 0).eval w‖ < 1 →
        ‖z - w‖ ≤ K * ‖Φ β z - Φ β w‖ := by
  obtain ⟨r, hβr, hrR⟩ := exists_between (show ‖β‖ < R by simpa using hβ)
  have hr : 0 < r := (norm_nonneg β).trans_lt hβr
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  let a : ℂ → Fin n → ℂ := fun t => Polynomial.toFn n (F t)
  have ha (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      ContinuousAt a t := by
    apply continuousAt_pi.mpr
    intro j
    exact (hder j t ht).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (fun t ht => (ha t (hsub ht)).continuousWithinAt)
  let C : ℝ := 1 / (R - r)
  let D : ℝ := max B (B + C + 1)
  let γ : ℂ → ℂ → (Fin n → ℂ) × ℂ := fun z t => (a t, Φ t z)
  have hγ (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) r) :
      HasDerivAt (γ z) (coupledTargetVectorField n (X ^ 2) (γ z t)) t := by
    have htR := (ball_subset_ball hrR.le) ht
    exact coupled_of_polynomial_source_flows n F (fun t => Φ t z) t
      (hF t htR).1 (hF t htR).2 (fun j => hder j t htR) (hΦ z hz t htR)
  have hbound (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) r) : ‖γ z t‖ ≤ D := by
    have htR := (ball_subset_ball hrR.le) ht
    have haB : ‖a t‖ ≤ B := hB t (ball_subset_closedBall ht)
    have hv : r * ‖(F 0).eval z‖ < 1 :=
      (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
    have hval : ‖(F t).eval (Φ t z)‖ ≤ C := by
      rw [hcomp z hz t htR]
      refine (mobius_norm_bound_general t ((F 0).eval z) r hv
        (show ‖t‖ < r by simpa using ht).le).trans ?_
      dsimp [C]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    have hrecon := monicFromCoefficients_toFn_of_degree (F t) n (hF t htR).1 (hF t htR).2
    have hzB : ‖Φ t z‖ ≤ B + C + 1 := by
      have H := norm_source_le_coefficients_eval n (by omega) (a t) (Φ t z)
      change ‖Φ t z‖ ≤ ‖a t‖ + ‖(monicFromCoefficients n (a t)).eval (Φ t z)‖ + 1 at H
      rw [show monicFromCoefficients n (a t) = F t from hrecon] at H
      exact H.trans (add_le_add (add_le_add haB hval) le_rfl)
    exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states
    (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2)) D
  have Hnorm (z w t : ℂ) : ‖γ z t - γ w t‖ = ‖Φ t z - Φ t w‖ := by
    simp only [γ, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  refine ⟨⟨Real.exp (‖β‖ * L), (Real.exp_pos _).le⟩, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have H := holomorphic_ode_stability (coupledTargetVectorField n (X ^ 2))
      (γ z) (γ w) r L (hγ z hz) (hγ w hw)
      (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β (by simpa using hβr)
    rw [Hnorm z w β, Hnorm z w 0, hΦ0 z hz, hΦ0 w hw] at H
    simp only [dist_eq_norm]
    change ‖Φ β z - Φ β w‖ ≤ Real.exp (‖β‖ * L) * ‖z - w‖
    simpa only [mul_comm] using H
  · intro z w hz hw
    have H := holomorphic_ode_reverse_stability (coupledTargetVectorField n (X ^ 2))
      (γ z) (γ w) r L (hγ z hz) (hγ w hw)
      (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β (by simpa using hβr)
    rw [Hnorm z w β, Hnorm z w 0, hΦ0 z hz, hΦ0 w hw] at H
    change ‖z - w‖ ≤ Real.exp (‖β‖ * L) * ‖Φ β z - Φ β w‖
    simpa only [mul_comm] using H
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem source_family_uniform_state_bound (n : ℕ) (hn : 1 ≤ n)
    (F : ℂ → ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hcoeff : ContinuousOn (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) R))
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
    ∃ D : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 →
      ‖(Polynomial.toFn n (F β), Φ β z)‖ ≤ D := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hcoeff.mono hsub)
  let C : ℝ := 1 / (R - r)
  refine ⟨max B (B + C + 1), ?_⟩
  intro β hβ z hz
  have hβR := hsub hβ
  have haB := hB β hβ
  have hv : r * ‖(F 0).eval z‖ < 1 :=
    (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
  have hval : ‖(F β).eval (Φ β z)‖ ≤ C := by
    rw [hcomp z hz β hβR]
    refine (mobius_norm_bound_general β ((F 0).eval z) r hv
      (by simpa using hβ)).trans ?_
    dsimp [C]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hzB : ‖Φ β z‖ ≤ B + C + 1 := by
    have H := norm_source_le_coefficients_eval n (by omega) (Polynomial.toFn n (F β)) (Φ β z)
    rw [monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] at H
    exact H.trans (add_le_add (add_le_add haB hval) le_rfl)
  exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
theorem source_velocity_uniform_bound (n : ℕ) (hn : 1 ≤ n)
    (F : ℂ → ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hcoeff : ContinuousOn (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) R))
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
    ∃ B : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 →
      ‖(deformationQuotient (F β)).eval (Φ β z)‖ ≤ B := by
  obtain ⟨D, hD⟩ := source_family_uniform_state_bound n hn F R r hrR Φ hF hcoeff hcomp
  have ha := analytic_targetQuotient_eval n (by omega) (X ^ 2)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : (Fin n → ℂ) × ℂ) D).exists_bound_of_continuousOn
    (ha.continuousOn.mono (subset_univ _))
  refine ⟨B, ?_⟩
  intro β hβ z hz
  have hβR := closedBall_subset_ball hrR hβ
  have H := hB (Polynomial.toFn n (F β), Φ β z) (by simpa using hD β hβ z hz)
  simpa only [pow_comp, X_comp, deformationQuotient,
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] using H
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology NNReal
namespace EHP
theorem analyticOnNhd_of_continuous_differentiable_off_countable
    (f : ℂ → ℂ) (U S : Set ℂ) (hU : IsOpen U) (hS : S.Countable)
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U \ S, DifferentiableAt ℂ f z) :
    AnalyticOnNhd ℂ f U := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (R := ⟨r, hr.le⟩) hS (hc.mono hsub)
    (fun w hw => hd w ⟨hsub (ball_subset_closedBall hw.1), hw.2⟩) hr).analyticAt
theorem analytic_polynomial_lift (P : ℂ[X]) (hn : 0 < P.natDegree)
    (f g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) (hg : AnalyticOnNhd ℂ g U)
    (hcomp : ∀ z ∈ U, P.eval (f z) = g z) : AnalyticOnNhd ℂ f U := by
  let S : Set ℂ := {z | z ∈ U ∧ P.derivative.eval (f z) = 0}
  have hcrit : {w : ℂ | P.derivative.eval w = 0}.Finite := by
    simpa only [IsRoot] using
      finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : P.derivative ≠ 0)
  have hS : S.Finite := hcrit.of_injOn (fun z hz => hz.2)
    (hinj.mono (fun z hz => hz.1))
  apply analyticOnNhd_of_continuous_differentiable_off_countable f U S hU hS.countable hf
  intro z hz
  have hne : P.derivative.eval (f z) ≠ 0 := fun H => hz.2 ⟨hz.1, H⟩
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) hne
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz.1]
    exact (hp.to_localInverse hne).hasDerivAt.differentiableAt
  have hce : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz.1)).tendsto.eventually
      (hp.eventually_left_inverse hne)
    filter_upwards [H, hU.mem_nhds hz.1] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact (hinv.comp z (hg z hz.1).differentiableAt).congr_of_eventuallyEq hce
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem exists_univalent_source_flow_on_ball (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ Φ : ℂ → ℂ → ℂ,
      (∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z) ∧
      (∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β) ∧
      (∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        (F β).eval (Φ β z) = mobius β ((F 0).eval z)) ∧
      (∀ β ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) ∧
      (∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) := by
  classical
  have hex (z : ℂ) : ∃ φ : ℂ → ℂ, R * ‖(F 0).eval z‖ < 1 →
      φ 0 = z ∧
      (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
      (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
    by_cases hz : R * ‖(F 0).eval z‖ < 1
    · obtain ⟨φ, hφ⟩ := mobius_source_trajectory_on_ball n hn F hF hder hcv R hR hR1 z hz
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ => z, fun H => (hz H).elim⟩
  choose φ hφ using hex
  let Φ : ℂ → ℂ → ℂ := fun β z => φ z β
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩
  have hder' := fun j β hβ => hder j β (hsub hβ)
  have hinj (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
      InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1} := by
    intro z hz w hw heq
    have H := source_trajectories_eq_of_eq_at n hn F (φ z) (φ w) (ball (0 : ℂ) R)
      isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hF' hder'
      (hφ z hz).2.1 (hφ w hw).2.1 β hβ heq
    simpa only [(hφ z hz).1, (hφ w hw).1] using H (mem_ball_self hR)
  refine ⟨Φ, fun z hz => (hφ z hz).1, fun z hz => (hφ z hz).2.1,
    fun z hz => (hφ z hz).2.2, ?_, hinj⟩
  intro β hβ
  obtain ⟨K, hK, _⟩ := source_family_bilipschitz n hn F R hR Φ hF' hder'
    (fun z hz => (hφ z hz).1) (fun z hz => (hφ z hz).2.1)
    (fun z hz => (hφ z hz).2.2) β hβ
  have hU : IsOpen {z : ℂ | R * ‖(F 0).eval z‖ < 1} :=
    isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
  apply analytic_polynomial_lift (F β) (by rw [(hF' β hβ).2]; omega)
    (Φ β) (fun z => mobius β ((F 0).eval z)) _ hU hK.continuousOn (hinj β hβ)
    ?_ (fun z hz => (hφ z hz).2.2 β hβ)
  intro z hz
  change R * ‖(F 0).eval z‖ < 1 at hz
  have hpole : 1 - β * (F 0).eval z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
      (mobius_denominator_norm_lower_general β ((F 0).eval z) R
        (show ‖β‖ < R by simpa using hβ).le))
  exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)).div
    (analyticAt_const.sub (analyticAt_const.mul
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)))) hpole
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem fiber_rootMultiplicity_eq (p : ℂ[X]) (hn : 0 < p.natDegree) (z v : ℂ)
    (hz : p.eval z = v) :
    (p - C v).rootMultiplicity z = p.derivative.rootMultiplicity z + 1 := by
  have hroot : (p - C v).IsRoot z := by simp only [IsRoot, eval_sub, eval_C, hz, sub_self]
  have hpos := (rootMultiplicity_pos (fiber_polynomial_ne_zero p hn v)).mpr hroot
  have H := derivative_rootMultiplicity_of_root hroot
  simp only [derivative_sub, derivative_C, sub_zero] at H
  omega
theorem mobius_source_fiber_roots (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (v : ℂ) (hv : R * ‖v‖ < 1) :
    (F 0 - C v).roots.map (Φ β) = (F β - C (mobius β v)).roots := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hdeg₀ : 0 < (F 0).natDegree := by rw [(hF 0 h0).2]; omega
  have hdegβ : 0 < (F β).natDegree := by rw [(hF β hβ).2]; omega
  have hroot (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : (F 0).eval z = v := by
    have H := (mem_roots (fiber_polynomial_ne_zero (F 0) hdeg₀ v)).mp hz
    simpa only [IsRoot, eval_sub, eval_C, sub_eq_zero] using H
  have hdom (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : R * ‖(F 0).eval z‖ < 1 := by
    rw [hroot z hz]
    exact hv
  apply roots_map_of_multiplicity_bounds
  · rw [natDegree_sub_C, natDegree_sub_C, (hF 0 h0).2, (hF β hβ).2]
  · exact (hinj β hβ).mono (fun z hz => hdom z hz)
  · intro z hz
    have heval : (F β).eval (Φ β z) = mobius β v := by
      rw [hcomp z (hdom z hz) β hβ, hroot z hz]
    rw [fiber_rootMultiplicity_eq (F 0) hdeg₀ z v (hroot z hz),
      fiber_rootMultiplicity_eq (F β) hdegβ (Φ β z) (mobius β v) heval]
    have H := critical_multiplicity_along_source_trajectory n hn F (fun t => Φ t z)
      (ball (0 : ℂ) R) isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected h0
      hF hder (hΦ z (hdom z hz)) β hβ
    rw [hΦ0 z (hdom z hz)] at H
    omega
theorem image_fiber_of_roots_map (p q : ℂ[X]) (hp : 0 < p.natDegree)
    (hq : 0 < q.natDegree) (φ : ℂ → ℂ) (v w : ℂ)
    (hmap : (p - C v).roots.map φ = (q - C w).roots) :
    φ '' {z | p.eval z = v} = {z | q.eval z = w} := by
  ext y
  have hp' := fiber_polynomial_ne_zero p hp v
  have hq' := fiber_polynomial_ne_zero q hq w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzroot : z ∈ (p - C v).roots := (mem_roots hp').mpr (by simpa [IsRoot, sub_eq_zero] using hz)
    have hyroot : φ z ∈ (q - C w).roots := hmap ▸ Multiset.mem_map_of_mem φ hzroot
    simpa only [mem_setOf_eq, IsRoot, eval_sub, eval_C, sub_eq_zero] using (mem_roots hq').mp hyroot
  · intro hy
    have hyroot : y ∈ (q - C w).roots := (mem_roots hq').mpr (by simpa [IsRoot, sub_eq_zero] using hy)
    rw [← hmap] at hyroot
    obtain ⟨z, hz, hzy⟩ := Multiset.mem_map.mp hyroot
    refine ⟨z, ?_, hzy⟩
    simpa only [mem_setOf_eq, IsRoot, eval_sub, eval_C, sub_eq_zero] using (mem_roots hp').mp hz
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology NNReal
namespace EHP
theorem derivative_ne_zero_of_lower_lipschitz (f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (K : ℝ) (z d : ℂ) (hz : z ∈ U) (hd : HasDerivAt f d z)
    (hlower : ∀ w ∈ U, ‖w - z‖ ≤ K * ‖f w - f z‖) : d ≠ 0 := by
  have H : 1 ≤ K * ‖d‖ := by
    apply ge_of_tendsto (hd.tendsto_slope.norm.const_mul K)
    filter_upwards [show U ∈ 𝓝[≠] z from nhdsWithin_le_nhds (hU.mem_nhds hz),
      self_mem_nhdsWithin] with w hw hwz
    have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    rw [slope_def_field, norm_div, ← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    simpa only [one_mul] using hlower w hw
  intro hd0
  simp only [hd0, norm_zero, mul_zero] at H
  linarith
theorem source_family_derivative_ne_zero (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
    deriv (Φ β) z ≠ 0 := by
  obtain ⟨K, _, hlow⟩ := source_family_bilipschitz n hn F R hR Φ hF hder hΦ0 hΦ hcomp β hβ
  apply derivative_ne_zero_of_lower_lipschitz (Φ β) {z | R * ‖(F 0).eval z‖ < 1}
    (isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const)
    K z (deriv (Φ β) z) hz (hanalytic β hβ z hz).differentiableAt.hasDerivAt
  exact fun w hw => hlow w z hw hz
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology Real BigOperators
namespace EHP
theorem square_root_circle_parseval (J H : ℂ → ℂ) (R r : ℝ) (hr : 0 < r)
    (hrR : r < R) (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun β => ‖J β‖) 0 r) := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have he : Real.circleAverage (fun β => ‖H β‖ ^ 2) 0 r =
      Real.circleAverage (fun β => ‖J β‖) 0 r := by
    apply Real.circleAverage_congr_sphere
    intro β hβ
    have hb : β ∈ ball (0 : ℂ) R :=
      hsub (sphere_subset_closedBall (by simpa only [abs_of_pos hr] using hβ))
    dsimp only
    rw [← norm_pow, hpow β hb]
  rw [← he]
  exact analytic_circle_parseval H r hr (hH.mono hsub)
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
theorem ofReal_circleAverage_norm (f : ℂ → ℂ) (r : ℝ)
    (hc : Continuous (fun θ => f (circleMap 0 r θ))) :
    ENNReal.ofReal (Real.circleAverage (fun β => ‖f β‖) 0 r) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖f (circleMap 0 r θ)‖ := by
  rw [Real.circleAverage, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal (hc.norm.intervalIntegrable 0 (2 * Real.pi)).1]
  exact Filter.Eventually.of_forall (fun θ => norm_nonneg _)
theorem integrated_normalized_sqrt_parseval {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (J H : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hH0 : ∀ x, H x 0 = 1)
    (hpow : ∀ x β, β ∈ ball (0 : ℂ) R → H x β ^ 2 = J x β) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ =
    ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
      ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
  have hR : 0 < R := hr.trans hrR
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hcont (x : X) : Continuous (fun θ => J x (circleMap 0 r θ)) :=
    (ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle
  have hjoint : Measurable (Function.uncurry (fun θ x => J x (circleMap 0 r θ))) :=
    measurable_uncurry_of_continuous_of_measurable hcont (fun θ => hm _ (hcircle θ))
  have hmcoeff (k : ℕ) : Measurable
      (fun x => ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2)) :=
    (((measurable_normalized_sqrt_deriv J H R hR ha hm hH hH0 hpow k).div_const _).norm.pow_const 2).ennreal_ofReal
  have hsum (x : X) :
      ENNReal.ofReal (Real.circleAverage (fun β => ‖J x β‖) 0 r) =
        ∑' k : ℕ, ENNReal.ofReal
          (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k)) := by
    have hs := square_root_circle_parseval (J x) (H x) R r hr hrR (hH x) (hpow x)
    rw [← hs.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable
  rw [lintegral_lintegral_swap hjoint.norm.ennreal_ofReal.aemeasurable]
  rw [← lintegral_const_mul' _ _ (by
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)))]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (Real.circleAverage (fun β => ‖J x β‖) 0 r) ∂μ := by
      apply lintegral_congr
      intro x
      exact (ofReal_circleAverage_norm (J x) r (hcont x)).symm
    _ = ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
        ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
      apply lintegral_congr
      intro x
      rw [hsum x]
      apply tsum_congr
      intro k
      rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    _ = ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
        ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
      rw [lintegral_tsum (fun k => ((hmcoeff k).const_mul _).aemeasurable)]
      apply tsum_congr
      intro k
      exact lintegral_const_mul _ (hmcoeff k)
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
theorem normalized_square_root_derivative_at_zero (J H : ℂ → ℂ) (R : ℝ)
    (hR : 0 < R) (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R)) (hH0 : H 0 = 1)
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
    deriv H 0 = deriv J 0 / 2 := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hd := (hH 0 h0).differentiableAt.hasDerivAt.pow 2
  have he : (fun β => H β ^ 2) =ᶠ[𝓝 (0 : ℂ)] J := by
    filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
    exact hpow β hβ
  have heq := (hd.congr_of_eventuallyEq he.symm).unique
    (hJ 0 h0).differentiableAt.hasDerivAt
  simp only [hH0, Nat.cast_ofNat, one_pow, mul_one] at heq
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simpa only [mul_comm] using heq
theorem analytic_jacobian_average_lower_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (J : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hinit : ∀ x, J x 0 = 1)
    (hne : ∀ x β, β ∈ ball (0 : ℂ) R → J x β ≠ 0) :
    μ univ + ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) ≤
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ := by
  have hR : 0 < R := hr.trans hrR
  choose H hH0 hHa hH using
    (fun x => exists_normalized_analytic_square_root (J x) R hR (ha x) (hne x) (hinit x))
  have hpow (x : X) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : H x β ^ 2 = J x β :=
    (hH x β hβ).1
  rw [integrated_normalized_sqrt_parseval μ J H R r hr hrR ha hm hHa hH0 hpow]
  let a : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (r ^ (2 * k)) *
    ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ
  have ha0 : a 0 = μ univ := by
    simp [a, hH0]
  have ha1 : a 1 = ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) := by
    have hfirst (x : X) : deriv (H x) 0 = deriv (J x) 0 / 2 :=
      normalized_square_root_derivative_at_zero (J x) (H x) R hR (ha x) (hHa x)
        (hH0 x) (hpow x)
    have hnorm (x : X) : ‖deriv (J x) 0 / (2 : ℂ)‖ ^ 2 = ‖deriv (J x) 0‖ ^ 2 / 4 := by
      rw [norm_div, Complex.norm_ofNat, div_pow]
      norm_num
    simp only [a, Nat.mul_one, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one,
      div_one, hfirst, hnorm]
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    ac_rfl
  have Hle := ENNReal.sum_le_tsum (f := a) ({0, 1} : Finset ℕ)
  simpa only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), ha0, ha1] using Hle
theorem analytic_jacobian_average_strict {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (J : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hinit : ∀ x, J x 0 = 1)
    (hne : ∀ x β, β ∈ ball (0 : ℂ) R → J x β ≠ 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) :
    μ univ < (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ := by
  have hp : 0 < ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) :=
    ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity), hpos⟩
  have H := analytic_jacobian_average_lower_bound μ J R r hr hrR ha hm hinit hne
  exact (ENNReal.lt_add_right (measure_ne_top μ univ) hp.ne').trans_le H
end EHP
end
section
open Metric Set Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [ProperSpace E]
theorem exists_uniform_holomorphic_ode_family (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (α : ℂ → E) (U : Set ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hα : ∀ z ∈ U, ‖α z‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ γ : ℂ → ℂ → E,
      ∀ z ∈ U, γ z 0 = α z ∧
        (∀ t ∈ ball (0 : ℂ) R, HasDerivAt (γ z) (V (γ z t)) t) ∧
        (∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B + 1) ∧
        (∀ t ∈ ball (0 : ℂ) R, ‖γ z t - α z‖ ≤ M * ‖t‖) := by
  classical
  obtain ⟨R, hR, M, hM, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  choose f hf0 hfd hfB hfdiff using (fun z : U => H (α z) (hα z z.property))
  let γ : ℂ → ℂ → E := fun z t => if hz : z ∈ U then f ⟨z, hz⟩ t else α z
  refine ⟨R, hR, M, hM, γ, fun z hz => ?_⟩
  simp only [γ, dif_pos hz]
  refine ⟨hf0 ⟨z, hz⟩, hfd ⟨z, hz⟩, ?_, hfdiff ⟨z, hz⟩⟩
  intro t ht
  calc
    ‖f ⟨z, hz⟩ t‖ ≤ ‖f ⟨z, hz⟩ t - α z‖ + ‖α z‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + B := add_le_add (hfB ⟨z, hz⟩ t (ball_subset_closedBall ht)) (hα z hz)
    _ = B + 1 := by ring
theorem bounded_ode_family_continuousOn (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (α : ℂ → E) (U : Set ℂ)
    (hα : ContinuousOn α U) (γ : ℂ → ℂ → E) (R B : ℝ)
    (h0 : ∀ z ∈ U, γ z 0 = α z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, HasDerivAt (γ z) (V (γ z t)) t)
    (hbound : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : ContinuousOn (fun z => γ z β) U := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV B
  intro z hz
  have H (w : ℂ) (hw : w ∈ U) :
      ‖γ w β - γ z β‖ ≤ ‖α w - α z‖ * Real.exp (‖β‖ * L) := by
    simpa only [h0 w hw, h0 z hz] using
      holomorphic_ode_stability V (γ w) (γ z) R L (hflow w hw) (hflow z hz)
        (fun t ht => hLip _ _ (hbound w hw t ht) (hbound z hz t ht)) β hβ
  have hlim : Tendsto (fun w => ‖α w - α z‖ * Real.exp (‖β‖ * L))
      (𝓝[U] z) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      ((hα z hz).tendsto.sub_const (α z)).norm.mul_const (Real.exp (‖β‖ * L))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact H w hw
theorem bounded_ode_family_injOn (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (α : ℂ → E) (U : Set ℂ)
    (hα : InjOn α U) (γ : ℂ → ℂ → E) (R B : ℝ)
    (h0 : ∀ z ∈ U, γ z 0 = α z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, HasDerivAt (γ z) (V (γ z t)) t)
    (hbound : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : InjOn (fun z => γ z β) U := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV B
  intro z hz w hw heq
  change γ z β = γ w β at heq
  apply hα hz hw
  have H := holomorphic_ode_reverse_stability V (γ z) (γ w) R L (hflow z hz) (hflow w hw)
    (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β hβ
  rw [h0 z hz, h0 w hw, heq, sub_self, norm_zero, zero_mul] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_uniform_polynomial_source_flow (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (s : ℝ) (hs : 0 < s)
    (hF : ∀ t ∈ ball (0 : ℂ) s, (F t).Monic ∧ (F t).natDegree = n)
    (hdF : ∀ j t, t ∈ ball (0 : ℂ) s → HasDerivAt (fun u => (F u).coeff j)
      ((targetRemainder G (F t)).coeff j) t)
    (U : Set ℂ) (B : ℝ) (hB : 0 ≤ B) (hUbound : ∀ z ∈ U, ‖z‖ ≤ B) :
    ∃ R > (0 : ℝ), R ≤ s ∧ ∃ M ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ D : ℝ,
    ∃ Φ : ℂ → ℂ → ℂ,
      (∀ z ∈ U, Φ 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun u => Φ u z) ((G.comp (F t) / (F t).derivative).eval (Φ t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, ContinuousOn (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, ∀ w ∈ U,
        ‖z - w‖ ≤ C * ‖Φ t z - Φ t w‖) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z - z‖ ≤ M * ‖t‖) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z‖ ≤ D) := by
  let a : ℂ → Fin n → ℂ := fun t => Polynomial.toFn n (F t)
  have haeq (t : ℂ) (ht : t ∈ ball (0 : ℂ) s) : monicFromCoefficients n (a t) = F t :=
    monicFromCoefficients_toFn_of_degree (F t) n (hF t ht).1 (hF t ht).2
  have ha (t : ℂ) (ht : t ∈ ball (0 : ℂ) s) :
      HasDerivAt a (targetVectorField n G (a t)) t := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq t ht] using! hdF j t ht
  let α : ℂ → (Fin n → ℂ) × ℂ := fun z => (a 0, z)
  let B₀ := max ‖a 0‖ B
  let V := coupledTargetVectorField n G
  have hV := analytic_coupledTargetVectorField n (by omega) G
  obtain ⟨r, hr, M, hM, γ, H⟩ := exists_uniform_holomorphic_ode_family V hV α U B₀
    ((norm_nonneg (a 0)).trans (le_max_left _ _)) (by
      intro z hz
      exact norm_prod_le_iff.mpr ⟨le_max_left _ _, (hUbound z hz).trans (le_max_right _ _)⟩)
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  have hRr : R ≤ r := min_le_left _ _
  have hRs : R ≤ s := min_le_right _ _
  have h0 : ∀ z ∈ U, γ z 0 = α z := fun z hz => (H z hz).1
  have hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (γ z) (V (γ z t)) t := fun z hz t ht => (H z hz).2.1 t (ball_subset_ball hRr ht)
  have hγB : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B₀ + 1 :=
    fun z hz t ht => (H z hz).2.2.1 t (ball_subset_ball hRr ht)
  have hfirst (z : ℂ) (hz : z ∈ U) (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      (γ z t).1 = a t := by
    have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (mem_univ _))
      a (fun u => (γ z u).1) (ball (0 : ℂ) R) isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
      (fun u hu => ha u (ball_subset_ball hRs hu)) (fun u hu => by
        simpa only [V, coupledTargetVectorField] using!
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt u (hflow z hz u hu))
      rfl (by simp only [h0 z hz, α])
    exact (heq ht).symm
  let Φ : ℂ → ℂ → ℂ := fun t z => (γ z t).2
  have hΦ0 : ∀ z ∈ U, Φ 0 z = z := by intro z hz; simp only [Φ, h0 z hz, α]
  have hnorm (z w t : ℂ) (hz : z ∈ U) (hw : w ∈ U) (ht : t ∈ ball (0 : ℂ) R) :
      ‖γ z t - γ w t‖ = ‖Φ t z - Φ t w‖ := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, hfirst z hz t ht, hfirst w hw t ht,
      sub_self, norm_zero, max_eq_right (norm_nonneg _), Φ]
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV (B₀ + 1)
  let C := Real.exp (R * L)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  refine ⟨R, hR, hRs, M, hM, C, hC, B₀ + 1, Φ, hΦ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz t ht
    have Hder := (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt t
      (hflow z hz t ht)
    simpa only [V, coupledTargetVectorField, hfirst z hz t ht,
      haeq t (ball_subset_ball hRs ht), Φ] using! Hder
  · intro t ht
    exact (bounded_ode_family_continuousOn V hV α U
      (continuous_const.prodMk continuous_id).continuousOn γ R (B₀ + 1) h0 hflow hγB t ht).snd
  · intro t ht z hz w hw hzw
    apply (bounded_ode_family_injOn V hV α U (fun z _ w _ h => congrArg Prod.snd h)
      γ R (B₀ + 1) h0 hflow hγB t ht) hz hw
    apply Prod.ext
    · rw [hfirst z hz t ht, hfirst w hw t ht]
    · exact hzw
  · intro t ht z hz w hw
    have Hrev := holomorphic_ode_reverse_stability V (γ z) (γ w) R L (hflow z hz) (hflow w hw)
      (fun u hu => hLip _ _ (hγB z hz u hu) (hγB w hw u hu)) t ht
    rw [hnorm z w 0 hz hw (mem_ball_self hR), hnorm z w t hz hw ht, hΦ0 z hz, hΦ0 w hw] at Hrev
    calc
      ‖z - w‖ ≤ ‖Φ t z - Φ t w‖ * Real.exp (‖t‖ * L) := Hrev
      _ ≤ ‖Φ t z - Φ t w‖ * C := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by simpa using (mem_ball.mp ht).le) hL)
      _ = C * ‖Φ t z - Φ t w‖ := mul_comm _ _
  · intro z hz t ht
    exact (norm_snd_le (γ z t - α z)).trans ((H z hz).2.2.2 t (ball_subset_ball hRr ht))
  · intro z hz t ht
    exact (norm_prod_le_iff.mp (hγB z hz t ht)).2
theorem polynomial_source_analytic_of_target_flow (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (Φ g : ℂ → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (U W : Set ℂ) (hU : IsOpen U)
    (hF : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n)
    (hdF : ∀ j t, t ∈ ball (0 : ℂ) R → HasDerivAt (fun u => (F u).coeff j)
      ((targetRemainder G (F t)).coeff j) t)
    (hΦ0 : ∀ z ∈ U, Φ 0 z = z)
    (hΦ : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) ((G.comp (F t) / (F t).derivative).eval (Φ t z)) t)
    (hcont : ∀ t ∈ ball (0 : ℂ) R, ContinuousOn (Φ t) U)
    (hinj : ∀ t ∈ ball (0 : ℂ) R, InjOn (Φ t) U)
    (hpW : MapsTo (F 0).eval U W)
    (hg0 : ∀ v ∈ W, g 0 v = v)
    (hg : ∀ v ∈ W, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => g u v) (G.eval (g t v)) t)
    (hgan : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (g t) W) :
    (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, (F t).eval (Φ t z) = g t ((F 0).eval z)) ∧
    (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U) := by
  have hcomp (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ U) :
      (F t).eval (Φ t z) = g t ((F 0).eval z) := by
    apply holomorphic_ode_unique G.eval ((F 0).eval z)
      ((AnalyticOnNhd.eval_polynomial G) _ (mem_univ _))
      (fun u => (F u).eval (Φ u z)) (fun u => g u ((F 0).eval z))
      (ball (0 : ℂ) R) isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
      _ (hg _ (hpW hz)) (by rw [hΦ0 z hz]) (hg0 _ (hpW hz)) ht
    intro u hu
    apply polynomial_source_flow_eval F (fun t => Φ t z) G u n hn _ (fun j => hdF j u hu) (hΦ z hz u hu)
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds hu) (fun v hv => (hF v hv).2)
  refine ⟨hcomp, fun t ht => ?_⟩
  apply analytic_polynomial_lift (F t) (by rw [(hF t ht).2]; omega)
    (Φ t) (fun z => g t ((F 0).eval z)) U hU (hcont t ht) (hinj t ht) _ (hcomp t ht)
  exact (hgan t ht).comp ((AnalyticOnNhd.eval_polynomial (F 0)).mono (subset_univ U)) hpW
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
def rationalLiftVectorField (N D : ℂ[X]) (x : ℂ × ℂ) : ℂ × ℂ :=
  (N.eval x.1 * x.2, -D.derivative.eval x.1 * N.eval x.1 * x.2 ^ 3)
theorem analytic_rationalLiftVectorField (N D : ℂ[X]) :
    AnalyticOnNhd ℂ (rationalLiftVectorField N D) univ := by
  intro x _
  have hz := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x
  have hy := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x
  have hN := hz.aeval_polynomial N
  have hD := hz.aeval_polynomial D.derivative
  exact (hN.mul hy).prod (((hD.neg).mul hN).mul (hy.pow 3))
theorem rationalLift_invariant (N D : ℂ[X]) (f : ℂ → ℂ × ℂ)
    (R : ℝ) (hR : 0 < R)
    (hf : ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt f (rationalLiftVectorField N D (f t)) t)
    (h0 : D.eval (f 0).1 * (f 0).2 = 1) :
    ∀ t ∈ ball (0 : ℂ) R, D.eval (f t).1 * (f t).2 = 1 := by
  let A : ℂ → ℂ := fun t =>
    -D.derivative.eval (f t).1 * N.eval (f t).1 * (f t).2 ^ 2
  let u : ℂ → ℂ := fun t => D.eval (f t).1 * (f t).2 - 1
  have hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ f (ball (0 : ℂ) R) from
      fun t ht => (hf t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hf0 := hfa 0 (mem_ball_self hR)
  have hz : AnalyticAt ℂ (fun t => (f t).1) 0 :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (f 0)).comp hf0
  have hy : AnalyticAt ℂ (fun t => (f t).2) 0 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (f 0)).comp hf0
  have hA : AnalyticAt ℂ A 0 :=
    (((hz.aeval_polynomial D.derivative).neg).mul (hz.aeval_polynomial N)).mul (hy.pow 2)
  have hu (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : HasDerivAt u (A t * u t) t := by
    have hz' := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hy' := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hd := ((D.hasDerivAt (f t).1).comp t hz').mul hy'
    convert hd.sub_const 1 using 1
    all_goals try with_reducible_and_instances rfl
    all_goals try dsimp [u, A, rationalLiftVectorField]
    all_goals ring
  have H := holomorphic_linear_ode_zero A u (ball (0 : ℂ) R) isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) hA hu
    (by simp only [u, h0, sub_self])
  intro t ht
  exact sub_eq_zero.mp (H t ht)
theorem rationalLift_scalar_equation (N D : ℂ[X]) (f : ℂ → ℂ × ℂ)
    (R : ℝ) (hR : 0 < R)
    (hf : ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt f (rationalLiftVectorField N D (f t)) t)
    (h0 : D.eval (f 0).1 * (f 0).2 = 1) :
    ∀ t ∈ ball (0 : ℂ) R,
      D.eval (f t).1 ≠ 0 ∧ (f t).2 = (D.eval (f t).1)⁻¹ ∧
      HasDerivAt (fun s => (f s).1) (N.eval (f t).1 / D.eval (f t).1) t := by
  intro t ht
  have H := rationalLift_invariant N D f R hR hf h0 t ht
  have hD : D.eval (f t).1 ≠ 0 := by
    intro h
    simp only [h, zero_mul, zero_ne_one] at H
  have hy : (f t).2 = (D.eval (f t).1)⁻¹ := by
    apply (mul_left_cancel₀ hD)
    rw [H, mul_inv_cancel₀ hD]
  refine ⟨hD, hy, ?_⟩
  simpa only [rationalLiftVectorField, hy, div_eq_mul_inv]
    using! (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
end EHP
end
section
open Metric Set Filter
open scoped Topology
namespace EHP
theorem scalar_flow_differentiableAt_regular (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (hV : AnalyticOnNhd ℂ V U)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun s => Φ s z) (V (Φ t z)) t)
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : z ∈ U) (hne : V z ≠ 0) :
    DifferentiableAt ℂ (Φ β) z := by
  let f : ℂ → ℂ := fun t => Φ t z
  have hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ f (ball (0 : ℂ) R) from
      fun t ht => (hflow z hz t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hf0 : f 0 = z := h0 z hz
  have hd0 : deriv f 0 = V z := by
    simpa only [f, h0 z hz] using (hflow z hz 0 (mem_ball_self hR)).deriv
  have hs : HasStrictDerivAt f (V z) 0 := by
    simpa only [hd0] using (hfa 0 (mem_ball_self hR)).hasStrictDerivAt
  let g : ℂ → ℂ := hs.localInverse f (V z) 0 hne
  have hg : HasStrictDerivAt g (V z)⁻¹ z := by
    simpa only [hf0] using hs.to_localInverse hne
  have hg0 : g z = 0 := by
    simpa only [hf0] using hs.eventually_left_inverse hne |>.self_of_nhds
  have hright : ∀ᶠ w in 𝓝 z, f (g w) = w := by
    simpa only [hf0] using hs.eventually_right_inverse hne
  have hgsmall : ∀ᶠ w in 𝓝 z, g w ∈ ball (0 : ℂ) R := by
    apply hg.hasDerivAt.continuousAt.tendsto.eventually
    change ball (0 : ℂ) R ∈ 𝓝 (g z)
    rw [hg0]
    exact isOpen_ball.mem_nhds (mem_ball_self hR)
  have hβgsmall : ∀ᶠ w in 𝓝 z, β + g w ∈ ball (0 : ℂ) R := by
    apply (continuousAt_const.add hg.hasDerivAt.continuousAt).tendsto.eventually
    change ball (0 : ℂ) R ∈ 𝓝 (β + g z)
    simpa only [hg0, add_zero] using isOpen_ball.mem_nhds hβ
  have heq : Φ β =ᶠ[𝓝 z] fun w => f (β + g w) := by
    filter_upwards [hU.mem_nhds hz, hright, hgsmall, hβgsmall] with w hw hr hgs hβgs
    let α := g w
    let T : Set ℂ := ball (0 : ℂ) R ∩ ball (-α) R
    have hT : IsOpen T := isOpen_ball.inter isOpen_ball
    have hTc : IsPreconnected T :=
      ((convex_ball (0 : ℂ) R).inter (convex_ball (-α) R)).isPreconnected
    have hT0 : (0 : ℂ) ∈ T := by
      refine ⟨mem_ball_self hR, ?_⟩
      simpa only [mem_ball, dist_eq_norm, zero_sub, neg_neg, α, sub_zero] using hgs
    have hTβ : β ∈ T := by
      refine ⟨hβ, ?_⟩
      simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, α, sub_zero] using hβgs
    have hshift (t : ℂ) (ht : t ∈ T) : t + α ∈ ball (0 : ℂ) R := by
      simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] using ht.2
    have H := holomorphic_ode_unique V w (hV w hw)
      (fun t => Φ t w) (fun t => f (t + α)) T hT hTc hT0
      (fun t ht => hflow w hw t ht.1) (fun t ht => by
        simpa only [mul_one] using!
          (hflow z hz (t + α) (hshift t ht)).comp t ((hasDerivAt_id t).add_const α))
      (h0 w hw) (by simpa only [zero_add, α] using hr)
    simpa only [α, add_comm] using H hTβ
  have H : DifferentiableAt ℂ (fun w => f (β + g w)) z := by
    have hf : DifferentiableAt ℂ f (β + g z) := by
      simpa only [hg0, add_zero] using (hfa β hβ).differentiableAt
    exact hf.comp z (hg.hasDerivAt.const_add β).differentiableAt
  exact H.congr_of_eventuallyEq heq
theorem scalar_flow_analyticOnNhd (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (hV : AnalyticOnNhd ℂ V U)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun s => Φ s z) (V (Φ t z)) t)
    (hzeros : {z ∈ U | V z = 0}.Countable)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hc : ContinuousOn (Φ β) U) :
    AnalyticOnNhd ℂ (Φ β) U := by
  apply analyticOnNhd_of_continuous_differentiable_off_countable (Φ β) U
    {z ∈ U | V z = 0} hU hzeros hc
  intro z hz
  exact scalar_flow_differentiableAt_regular V Φ U hU R hR hV h0 hflow β z hβ hz.1
    (fun H => hz.2 ⟨hz.1, H⟩)
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem rational_graph_norm_sub_le (D : ℂ[X]) (x y : ℂ × ℂ) (B C : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hDx : D.eval x.1 * x.2 = 1) (hDy : D.eval y.1 * y.2 = 1)
    (hLip : ‖D.eval y.1 - D.eval x.1‖ ≤ C * ‖y.1 - x.1‖) :
    ‖x - y‖ ≤ (1 + B ^ 2 * C) * ‖x.1 - y.1‖ := by
  have hx2 := (norm_prod_le_iff.mp hx).2
  have hy2 := (norm_prod_le_iff.mp hy).2
  have hid : x.2 - y.2 = x.2 * y.2 * (D.eval y.1 - D.eval x.1) := by
    calc
      x.2 - y.2 = x.2 * (D.eval y.1 * y.2) - y.2 * (D.eval x.1 * x.2) := by
        rw [hDy, hDx, mul_one, mul_one]
      _ = _ := by ring
  have h2 : ‖x.2 - y.2‖ ≤ B ^ 2 * C * ‖x.1 - y.1‖ := by
    rw [hid, norm_mul, norm_mul]
    calc
      ‖x.2‖ * ‖y.2‖ * ‖D.eval y.1 - D.eval x.1‖ ≤
          B * B * (C * ‖y.1 - x.1‖) := by gcongr
      _ = B ^ 2 * C * ‖x.1 - y.1‖ := by rw [norm_sub_rev y.1 x.1]; ring
  rw [Prod.norm_def]
  apply max_le
  · change ‖x.1 - y.1‖ ≤ _
    nlinarith [norm_nonneg (x.1 - y.1), mul_nonneg (sq_nonneg B) hC]
  · change ‖x.2 - y.2‖ ≤ _
    nlinarith [norm_nonneg (x.1 - y.1)]
theorem exists_regular_rational_flow (N D : ℂ[X]) (hN : N ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (hD : ∀ z ∈ U, D.eval z ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ z ∈ U, ‖(z, (D.eval z)⁻¹)‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ χ : ℂ → ℂ → ℂ,
      (∀ z ∈ U, χ 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun s => χ s z) (N.eval (χ t z) / D.eval (χ t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (χ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (χ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (χ t) z ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, D.eval (χ t z) ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖χ t z - z‖ ≤ M * ‖t‖) := by
  let α : ℂ → ℂ × ℂ := fun z => (z, (D.eval z)⁻¹)
  let V := rationalLiftVectorField N D
  have hV := analytic_rationalLiftVectorField N D
  obtain ⟨R, hR, M, hM, γ, H⟩ := exists_uniform_holomorphic_ode_family V hV α U B hB hbound
  let χ : ℂ → ℂ → ℂ := fun t z => (γ z t).1
  have h0 : ∀ z ∈ U, γ z 0 = α z := fun z hz => (H z hz).1
  have hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (γ z) (V (γ z t)) t := fun z hz => (H z hz).2.1
  have hγB : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B + 1 :=
    fun z hz => (H z hz).2.2.1
  have hi (z : ℂ) (hz : z ∈ U) : D.eval (γ z 0).1 * (γ z 0).2 = 1 := by
    rw [h0 z hz]
    exact mul_inv_cancel₀ (hD z hz)
  have heq (z : ℂ) (hz : z ∈ U) := rationalLift_scalar_equation N D (γ z) R hR
    (hflow z hz) (hi z hz)
  have hinv (z : ℂ) (hz : z ∈ U) := rationalLift_invariant N D (γ z) R hR
    (hflow z hz) (hi z hz)
  have hχ0 : ∀ z ∈ U, χ 0 z = z := by
    intro z hz
    simp only [χ, h0 z hz, α]
  have hχflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun s => χ s z) (N.eval (χ t z) / D.eval (χ t z)) t :=
    fun z hz t ht => (heq z hz t ht).2.2
  have hα : ContinuousOn α U := by
    exact continuousOn_id.prodMk (D.continuous.continuousOn.inv₀ hD)
  have hcontinuous (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : ContinuousOn (χ t) U := by
    exact (bounded_ode_family_continuousOn V hV α U hα γ R (B + 1)
      h0 hflow hγB t ht).fst
  have han (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : AnalyticOnNhd ℂ (χ t) U := by
    apply scalar_flow_analyticOnNhd (fun z => N.eval z / D.eval z) χ U hU R hR
      (fun z hz => ((AnalyticOnNhd.eval_polynomial N) z (mem_univ _)).div
        ((AnalyticOnNhd.eval_polynomial D) z (mem_univ _)) (hD z hz))
      hχ0 hχflow _ t ht (hcontinuous t ht)
    apply (finite_setOfPred_isRoot hN).countable.mono
    intro z hz
    exact (div_eq_zero_iff.mp hz.2).resolve_right (hD z hz.1)
  have hαinj : InjOn α U := fun z _ w _ h => congrArg Prod.fst h
  have hinj (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : InjOn (χ t) U := by
    intro z hz w hw hzw
    apply bounded_ode_family_injOn V hV α U hαinj γ R (B + 1) h0 hflow hγB t ht hz hw
    apply Prod.ext
    · exact hzw
    · rw [(heq z hz t ht).2.1, (heq w hw t ht).2.1]
      change (D.eval (χ t z))⁻¹ = (D.eval (χ t w))⁻¹
      rw [hzw]
  have hder (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ U) :
      deriv (χ t) z ≠ 0 := by
    obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV (B + 1)
    obtain ⟨C, hC, hDC⟩ := exists_lipschitz_bound_on_bounded_states D.eval
      (AnalyticOnNhd.eval_polynomial D) (B + 1)
    apply derivative_ne_zero_of_lower_lipschitz (χ t) U hU
      ((1 + (B + 1) ^ 2 * C) * Real.exp (‖t‖ * L)) z (deriv (χ t) z) hz
      (han t ht z hz).differentiableAt.hasDerivAt
    intro w hw
    have Hrev := holomorphic_ode_reverse_stability V (γ w) (γ z) R L
      (hflow w hw) (hflow z hz)
      (fun s hs => hLip _ _ (hγB w hw s hs) (hγB z hz s hs)) t ht
    have Hnorm := rational_graph_norm_sub_le D (γ w t) (γ z t) (B + 1) C
      (by linarith) hC (hγB w hw t ht) (hγB z hz t ht)
      (hinv w hw t ht) (hinv z hz t ht)
      (hDC _ _ (norm_prod_le_iff.mp (hγB z hz t ht)).1
        (norm_prod_le_iff.mp (hγB w hw t ht)).1)
    have Hinit : ‖w - z‖ ≤ ‖γ w 0 - γ z 0‖ := by
      rw [h0 w hw, h0 z hz]
      exact norm_fst_le (α w - α z)
    calc
      ‖w - z‖ ≤ ‖γ w 0 - γ z 0‖ := Hinit
      _ ≤ ‖γ w t - γ z t‖ * Real.exp (‖t‖ * L) := Hrev
      _ ≤ ((1 + (B + 1) ^ 2 * C) * ‖χ t w - χ t z‖) * Real.exp (‖t‖ * L) :=
        mul_le_mul_of_nonneg_right Hnorm (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨R, hR, M, hM, χ, hχ0, hχflow, han, hinj, hder,
    (fun z hz t ht => (heq z hz t ht).1), ?_⟩
  intro z hz t ht
  exact (norm_fst_le (γ z t - α z)).trans ((H z hz).2.2.2 t ht)
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem exists_polynomial_target_flow (G : ℂ[X]) (hG : G ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ z ∈ U, ‖z‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ g : ℂ → ℂ → ℂ,
      (∀ z ∈ U, g 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun s => g s z) (G.eval (g t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (g t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (g t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (g t) z ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖g t z - z‖ ≤ M * ‖t‖) := by
  obtain ⟨R, hR, M, hM, g, hg0, hg, hga, hgi, hgd, _, hclose⟩ :=
    exists_regular_rational_flow G 1 hG U hU (by intro z _; simp)
      (max B 1) (hB.trans (le_max_left _ _)) (by
        intro z hz
        simp only [eval_one, inv_one]
        exact norm_prod_le_iff.mpr ⟨(hbounded z hz).trans (le_max_left _ _),
          by simpa only [norm_one] using le_max_right B 1⟩)
  refine ⟨R, hR, M, hM, g, hg0, ?_, hga, hgi, hgd, hclose⟩
  intro z hz t ht
  simpa only [eval_one, div_one] using hg z hz t ht
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_general_target_deformation (n : ℕ) (hn : 2 ≤ n) (p G : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) (hG : G ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hUb : ∀ z ∈ U, ‖z‖ ≤ B) (hpU : ∀ z ∈ U, ‖p.eval z‖ ≤ A) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ D : ℝ,
    ∃ F : ℂ → ℂ[X], ∃ Φ g : ℂ → ℂ → ℂ,
      F 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n ∧ IsCentered (F t)) ∧
      (∀ j t, t ∈ ball (0 : ℂ) R → HasDerivAt (fun u => (F u).coeff j)
        ((targetRemainder G (F t)).coeff j) t) ∧
      (∀ z ∈ U, Φ 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun u => Φ u z) ((G.comp (F t) / (F t).derivative).eval (Φ t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (Φ t) z ≠ 0) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, (F t).eval (Φ t z) = g t (p.eval z)) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z - z‖ ≤ M * ‖t‖) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z‖ ≤ D) ∧
      (∀ v ∈ ball (0 : ℂ) (A + 1), g 0 v = v) ∧
      (∀ v ∈ ball (0 : ℂ) (A + 1), ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun u => g u v) (G.eval (g t v)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (g t) (ball (0 : ℂ) (A + 1))) := by
  obtain ⟨r₁, hr₁, F, hF0, hF, hdF⟩ := exists_local_polynomial_flow n hn G p hp hd hc
  obtain ⟨r₂, hr₂, _, _, g, hg0, hg, hga, _, _, _⟩ := exists_polynomial_target_flow G hG
    (ball (0 : ℂ) (A + 1)) isOpen_ball (A + 1) (by linarith)
    (fun v hv => by simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hv).le)
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hr1 : r ≤ r₁ := min_le_left _ _
  have hr2 : r ≤ r₂ := min_le_right _ _
  have hFr : ∀ t ∈ ball (0 : ℂ) r, (F t).Monic ∧ (F t).natDegree = n :=
    fun t ht => ⟨(hF t (ball_subset_ball hr1 ht)).1, (hF t (ball_subset_ball hr1 ht)).2.1⟩
  obtain ⟨R, hR, hRr, M, hM, C, _, D, Φ, hΦ0, hΦ, hΦc, hΦi, hΦlower, hΦclose, hΦb⟩ :=
    exists_uniform_polynomial_source_flow n hn G F r hr hFr
      (fun j t ht => hdF j t (ball_subset_ball hr1 ht)) U B hB hUb
  have hR1 : R ≤ r₁ := hRr.trans hr1
  have hR2 : R ≤ r₂ := hRr.trans hr2
  have hFR : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n :=
    fun t ht => hFr t (ball_subset_ball hRr ht)
  have hdFR := fun j t ht => hdF j t (ball_subset_ball hR1 ht)
  have hpW : MapsTo (F 0).eval U (ball (0 : ℂ) (A + 1)) := by
    intro z hz
    rw [hF0]
    simpa only [mem_ball, dist_zero_right] using (hpU z hz).trans_lt (lt_add_one A)
  obtain ⟨hcomp, hΦa⟩ := polynomial_source_analytic_of_target_flow n hn G F Φ g R hR
    U (ball (0 : ℂ) (A + 1)) hU hFR hdFR hΦ0 hΦ hΦc hΦi hpW hg0
    (fun v hv t ht => hg v hv t (ball_subset_ball hR2 ht))
    (fun t ht => hga t (ball_subset_ball hR2 ht))
  refine ⟨R, hR, M, hM, D, F, Φ, g, hF0,
    (fun t ht => hF t (ball_subset_ball hR1 ht)), hdFR, hΦ0, hΦ, hΦa, hΦi, ?_,
    (by simpa only [hF0] using hcomp), hΦclose, hΦb, hg0,
    (fun v hv t ht => hg v hv t (ball_subset_ball hR2 ht)),
    (fun t ht => hga t (ball_subset_ball hR2 ht))⟩
  intro t ht z hz
  exact derivative_ne_zero_of_lower_lipschitz (Φ t) U hU C z (deriv (Φ t) z) hz
    (hΦa t ht z hz).differentiableAt.hasDerivAt (fun w hw => hΦlower t ht w hw z hz)
end EHP
end
section
open Polynomial
namespace EHP
theorem exists_reduced_polynomial_fraction (A B : ℂ[X]) (hB : B ≠ 0) :
    ∃ N D d : ℂ[X], N * d = A ∧ D * d = B ∧ IsCoprime N D ∧
      D ≠ 0 ∧ d ≠ 0 := by
  let d := GCDMonoid.gcd A B
  have hd : d ≠ 0 := gcd_ne_zero_of_right hB
  refine ⟨A / d, B / d, d, ?_, ?_, isCoprime_div_gcd_div_gcd hB,
    right_div_gcd_ne_zero hB, hd⟩
  · simpa only [mul_comm] using EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left A B)
  · simpa only [mul_comm] using EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right A B)
theorem reduced_denominator_ne_zero (A B N D d : ℂ[X])
    (hA : A ≠ 0) (hB : B ≠ 0) (hN : N * d = A) (hD : D * d = B)
    (hc : IsCoprime N D) (ζ : ℂ)
    (hm : B.rootMultiplicity ζ ≤ A.rootMultiplicity ζ) : D.eval ζ ≠ 0 := by
  intro hz
  have hNz : N.eval ζ ≠ 0 := by
    intro hNz
    obtain ⟨a, b, hab⟩ := hc
    have H := congrArg (fun F : ℂ[X] => F.eval ζ) hab
    simp only [eval_add, eval_mul, hNz, hz, mul_zero, zero_add, eval_one,
      zero_ne_one] at H
  have hDN : D ≠ 0 := left_ne_zero_of_mul (hD ▸ hB)
  have hpos := (rootMultiplicity_pos hDN).mpr (show D.IsRoot ζ from hz)
  have hmN := rootMultiplicity_mul (x := ζ) (show N * d ≠ 0 from hN ▸ hA)
  have hmD := rootMultiplicity_mul (x := ζ) (show D * d ≠ 0 from hD ▸ hB)
  rw [hN, rootMultiplicity_eq_zero hNz, zero_add] at hmN
  rw [hD] at hmD
  omega
def equalityTarget (S : Finset ℂ) : ℂ[X] := ∏ v ∈ S, (X - C v)
theorem equalityTarget_eval_zero_iff (S : Finset ℂ) (w : ℂ) :
    (equalityTarget S).eval w = 0 ↔ w ∈ S := by
  classical
  simp [equalityTarget, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
theorem equalityTarget_comp_ne_zero (S : Finset ℂ) (p : ℂ[X])
    (hn : 0 < p.natDegree) : (equalityTarget S).comp p ≠ 0 := by
  classical
  simp only [equalityTarget, prod_comp, sub_comp, X_comp, C_comp]
  exact Finset.prod_ne_zero_iff.mpr (fun v _ => fiber_polynomial_ne_zero p hn v)
theorem fiber_dvd_equalityTarget_comp (S : Finset ℂ) (p : ℂ[X]) (v : ℂ)
    (hv : v ∈ S) : p - C v ∣ (equalityTarget S).comp p := by
  classical
  simp only [equalityTarget, prod_comp, sub_comp, X_comp, C_comp]
  exact Finset.dvd_prod_of_mem (fun w => p - C w) hv
theorem equality_reduced_denominator_on_lemniscate
    (p : ℂ[X]) (hn : 0 < p.natDegree) (S : Finset ℂ)
    (hS : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1 → p.eval ζ ∈ S)
    (N D d : ℂ[X]) (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (hc : IsCoprime N D)
    (ζ : ℂ) (hζ : ζ ∈ lemniscate p) : D.eval ζ ≠ 0 := by
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply reduced_denominator_ne_zero ((equalityTarget S).comp p) p.derivative N D d
    (equalityTarget_comp_ne_zero S p hn) hp' hN hD hc ζ
  by_cases hz : p.derivative.eval ζ = 0
  · have hmem := hS ζ hz hζ
    have hf : (p - C (p.eval ζ)).IsRoot ζ := by simp [IsRoot]
    have hm := derivative_rootMultiplicity_of_root hf
    simp only [derivative_sub, derivative_C, sub_zero] at hm
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd
      (equalityTarget_comp_ne_zero S p hn)
      (fiber_dvd_equalityTarget_comp S p (p.eval ζ) hmem) ζ
    omega
  · simp only [rootMultiplicity_eq_zero hz, Nat.zero_le]
theorem equality_reduced_field_identity (p : ℂ[X]) (S : Finset ℂ)
    (N D d : ℂ[X]) (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (z : ℂ) (hDz : D.eval z ≠ 0) :
    p.derivative.eval z * (N.eval z / D.eval z) =
      (equalityTarget S).eval (p.eval z) := by
  have hNe := congrArg (fun F : ℂ[X] => F.eval z) hN
  have hDe := congrArg (fun F : ℂ[X] => F.eval z) hD
  simp only [eval_mul, eval_comp] at hNe hDe
  rw [← hDe, ← hNe]
  field_simp
theorem exists_equality_target (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∃ S : Finset ℂ, ∀ v : ℂ, v ∈ S ↔ v ∈ criticalValues p ∧ ‖v‖ = 1 := by
  classical
  let T := criticalValues p ∩ {v : ℂ | ‖v‖ = 1}
  have hT : T.Finite := (criticalValues_finite p hn).inter_of_left _
  exact ⟨hT.toFinset, fun v => hT.mem_toFinset⟩
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_bounded_rational_neighborhood (D : ℂ[X]) (K : Set ℂ)
    (hK : IsCompact K) (hD : ∀ z ∈ K, D.eval z ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧
      (∀ z ∈ U, D.eval z ≠ 0) ∧
      ∃ B > (0 : ℝ), ∀ z ∈ U, ‖(z, (D.eval z)⁻¹)‖ ≤ B := by
  let α : ℂ → ℂ × ℂ := fun z => (z, (D.eval z)⁻¹)
  obtain ⟨T, hKT, hT, hbounded⟩ :=
    exists_isOpen_isBounded_image_of_isCompact_of_forall_continuousAt hK
      (fun z hz => continuousAt_id.prodMk (D.continuous.continuousAt.inv₀ (hD z hz)))
  obtain ⟨B, hB, hBbound⟩ := hbounded.exists_pos_norm_le
  let U := T ∩ {z | D.eval z ≠ 0}
  have hopen : IsOpen {z : ℂ | D.eval z ≠ 0} :=
    (isClosed_singleton.preimage D.continuous).isOpen_compl
  refine ⟨U, hT.inter hopen, (fun z hz => ⟨hKT hz, hD z hz⟩),
    (fun z hz => hz.2), B, hB, ?_⟩
  intro z hz
  exact hBbound _ (mem_image_of_mem _ hz.1)
theorem rational_flow_polynomial_projection (p G N D : ℂ[X]) (χ g : ℂ → ℂ)
    (R : ℝ) (hR : 0 < R)
    (hidentity : ∀ z, D.eval z ≠ 0 →
      p.derivative.eval z * (N.eval z / D.eval z) = G.eval (p.eval z))
    (hD : ∀ t ∈ ball (0 : ℂ) R, D.eval (χ t) ≠ 0)
    (hχ : ∀ t ∈ ball (0 : ℂ) R, HasDerivAt χ (N.eval (χ t) / D.eval (χ t)) t)
    (hg : ∀ t ∈ ball (0 : ℂ) R, HasDerivAt g (G.eval (g t)) t)
    (h0 : p.eval (χ 0) = g 0) :
    ∀ t ∈ ball (0 : ℂ) R, p.eval (χ t) = g t := by
  have heq := holomorphic_ode_unique G.eval (g 0)
    ((AnalyticOnNhd.eval_polynomial G) _ (mem_univ _))
    (fun t => p.eval (χ t)) g (ball (0 : ℂ) R) isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) (fun t ht => by
      simpa only [hidentity (χ t) (hD t ht)] using! (p.hasDerivAt (χ t)).comp t (hχ t ht))
    hg h0 rfl
  exact fun t ht => heq ht
end EHP
end
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real
namespace EHP
theorem moving_evaluation_hasDerivAt
    (f g : ℂ → ℂ → ℂ) (y y' : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (β : ℂ) (hβ : β ∈ U) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : ∀ t ∈ U, AnalyticOnNhd ℂ (f t) (closedBall (y β) ρ))
    (hg : ∀ t ∈ U, AnalyticOnNhd ℂ (g t) (closedBall (y β) ρ))
    (hft : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, HasDerivAt (fun u => f u w) (g t w) t)
    (hy : ∀ t ∈ U, HasDerivAt y (y' t) t)
    (hysmall : ∀ t ∈ U, ‖y t - y β‖ ≤ ρ / 2)
    (Bf Bg By : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hBy : 0 ≤ By)
    (hfb : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, ‖f t w‖ ≤ Bf)
    (hgb : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, ‖g t w‖ ≤ Bg)
    (hyb : ∀ t ∈ U, ‖y' t‖ ≤ By) :
    HasDerivAt (fun t => f t (y t)) (g β (y β) + deriv (f β) (y β) * y' β) β := by
  let c := y β
  let A : ℂ → ℂ → ℂ := fun t w => (w - y t)⁻¹ * f t w
  let A' : ℂ → ℂ → ℂ := fun t w =>
    y' t / (w - y t) ^ 2 * f t w + (w - y t)⁻¹ * g t w
  have hhalf : 0 < ρ / 2 := by positivity
  have hsphere : sphere c |ρ| ⊆ closedBall c ρ := by rw [abs_of_pos hρ]; exact sphere_subset_closedBall
  have hden (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      ρ / 2 ≤ ‖w - y t‖ := by
    have hn : ‖w - c‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
    have H := norm_add_le (w - y t) (y t - c)
    rw [sub_add_sub_cancel] at H
    have Hsmall := hysmall t ht
    change ‖y t - c‖ ≤ ρ / 2 at Hsmall
    linarith
  have hne (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) : w - y t ≠ 0 :=
    norm_pos_iff.mp (hhalf.trans_le (hden t ht w hw))
  have hAc (t : ℂ) (ht : t ∈ U) : ContinuousOn (A t) (sphere c |ρ|) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ (hne t ht)).mul
      ((hf t ht).continuousOn.mono hsphere)
  have hA'c (t : ℂ) (ht : t ∈ U) : ContinuousOn (A' t) (sphere c |ρ|) :=
    ((continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero 2 (hne t ht w hw))).mul
        ((hf t ht).continuousOn.mono hsphere)).add
      (((continuousOn_id.sub continuousOn_const).inv₀ (hne t ht)).mul
        ((hg t ht).continuousOn.mono hsphere))
  have hAd (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      HasDerivAt (fun u => A u w) (A' t w) t := by
    simpa only [A, A', Pi.inv_apply, neg_neg] using!
      (((hy t ht).const_sub w).inv (hne t ht w hw)).mul (hft t ht w (hsphere hw))
  have hAb (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      ‖A' t w‖ ≤ By / (ρ / 2) ^ 2 * Bf + (ρ / 2)⁻¹ * Bg := by
    have hdenw := hden t ht w hw
    have hfw := hfb t ht w (hsphere hw)
    have hgw := hgb t ht w (hsphere hw)
    have hyw := hyb t ht
    calc
      ‖A' t w‖ ≤ ‖y' t / (w - y t) ^ 2 * f t w‖ + ‖(w - y t)⁻¹ * g t w‖ := norm_add_le _ _
      _ = ‖y' t‖ / ‖w - y t‖ ^ 2 * ‖f t w‖ + ‖w - y t‖⁻¹ * ‖g t w‖ := by
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_inv]
      _ ≤ _ := by gcongr
  have H := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := A) (F' := A') (c := c) (R := ρ)
    (bound := fun _ => By / (ρ / 2) ^ 2 * Bf + (ρ / 2)⁻¹ * Bg)
    (s := U) (hU.mem_nhds hβ) (by
      filter_upwards [hU.mem_nhds hβ] with t ht
      exact ((hAc t ht).comp_continuous (continuous_circleMap c ρ)
        (circleMap_mem_sphere' c ρ)).aestronglyMeasurable)
    (hAc β hβ).circleIntegrable'
    (((hA'c β hβ).comp_continuous (continuous_circleMap c ρ)
      (circleMap_mem_sphere' c ρ)).aestronglyMeasurable)
    (fun w hw t ht => hAb t ht w hw) (circleIntegrable_const _ c ρ)
    (fun w hw t ht => hAd t ht w hw)
  let C : ℂ := 2 * (Real.pi : ℂ) * I
  have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
  have hIf (t : ℂ) (ht : t ∈ U) : (∮ w in C(c, ρ), A t w) = C * f t (y t) := by
    have hyinside : y t ∈ ball c ρ := by
      simp only [mem_ball, dist_eq_norm]
      exact (hysmall t ht).trans_lt (by linarith)
    simpa only [A, C, smul_eq_mul] using (hf t ht).differentiableOn.circleIntegral_sub_inv_smul hyinside
  have hkernel : ContinuousOn (fun w : ℂ => 1 / (w - c) ^ 2) (sphere c |ρ|) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero 2 (hne β hβ w hw))
  have hI2 : (∮ w in C(c, ρ), (1 / (w - c) ^ 2) * f β w) = C * deriv (f β) c := by
    simpa only [C, smul_eq_mul] using (hf β hβ).differentiableOn.deriv_eq_smul_circleIntegral hρ
  have hIg : (∮ w in C(c, ρ), (w - c)⁻¹ * g β w) = C * g β c := by
    simpa only [C, smul_eq_mul] using (hg β hβ).differentiableOn.circleIntegral_sub_inv_smul (mem_ball_self hρ)
  have hI' : (∮ w in C(c, ρ), A' β w) = C * (g β c + deriv (f β) c * y' β) := by
    have he : A' β = fun w => y' β * ((1 / (w - c) ^ 2) * f β w) + (w - c)⁻¹ * g β w := by
      funext w
      dsimp only [A', c]
      ring
    rw [he, circleIntegral.integral_add]
    · rw [circleIntegral.integral_const_mul, hI2, hIg]
      ring
    · exact (continuousOn_const.mul (hkernel.mul ((hf β hβ).continuousOn.mono hsphere))).circleIntegrable'
    · exact (((continuousOn_id.sub continuousOn_const).inv₀ (hne β hβ)).mul
        ((hg β hβ).continuousOn.mono hsphere)).circleIntegrable'
  have Hd := H.2.const_mul C⁻¹
  rw [hI', ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at Hd
  apply Hd.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hβ] with t ht
  rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
end EHP
end
section
open Metric Set Filter
open scoped Topology
namespace EHP
theorem parameter_chain_rule (f g : ℂ → ℂ → ℂ) (U V : Set ℂ)
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ t ∈ U, AnalyticOnNhd ℂ (f t) V)
    (hg : ∀ t ∈ U, AnalyticOnNhd ℂ (g t) V)
    (hft : ∀ t ∈ U, ∀ z ∈ V, HasDerivAt (fun u => f u z) (g t z) t)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ V, ‖f t z‖ ≤ Bf ∧ ‖g t z‖ ≤ Bg)
    (y : ℂ → ℂ) (hy : AnalyticOnNhd ℂ y U) (hyV : MapsTo y U V)
    (β : ℂ) (hβ : β ∈ U) :
    HasDerivAt (fun t => f t (y t)) (g β (y β) + deriv (f β) (y β) * deriv y β) β := by
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds (hyV hβ))
  obtain ⟨s, hs, Bf, Bg, hB⟩ := hbound β hβ
  have hclose : ∀ᶠ t in 𝓝 β, y t ∈ ball (y β) (ρ / 2) :=
    (hy β hβ).continuousAt.tendsto.eventually (ball_mem_nhds _ (by positivity))
  have hdclose : ∀ᶠ t in 𝓝 β, deriv y t ∈ ball (deriv y β) 1 :=
    (hy.deriv β hβ).continuousAt.tendsto.eventually (ball_mem_nhds _ (by norm_num))
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_ball.mem_iff.mp
    (inter_mem hs (inter_mem (hU.mem_nhds hβ) (inter_mem hclose hdclose)))
  have hsubU : ball β r ⊆ U := fun t ht => (hrsub ht).2.1
  apply moving_evaluation_hasDerivAt f g y (deriv y) (ball β r) isOpen_ball β
    (mem_ball_self hr) ρ hρ
    (fun t ht => (hf t (hsubU ht)).mono hρV)
    (fun t ht => (hg t (hsubU ht)).mono hρV)
    (fun t ht w hw => hft t (hsubU ht) w (hρV hw))
    (fun t ht => (hy t (hsubU ht)).differentiableAt.hasDerivAt)
    (fun t ht => by
      have H : y t ∈ ball (y β) (ρ / 2) := (hrsub ht).2.2.1
      exact (show ‖y t - y β‖ < ρ / 2 from by simpa only [mem_ball, dist_eq_norm] using H).le)
    (max Bf 0) (max Bg 0) (‖deriv y β‖ + 1)
    (le_max_right _ _) (le_max_right _ _) (by positivity)
    (fun t ht w hw => ((hB t (hrsub ht).1 w (hρV hw)).1).trans (le_max_left _ _))
    (fun t ht w hw => ((hB t (hrsub ht).1 w (hρV hw)).2).trans (le_max_left _ _))
  intro t ht
  have H : ‖deriv y t - deriv y β‖ < 1 := by
    have H : deriv y t ∈ ball (deriv y β) 1 := (hrsub ht).2.2.2
    simpa only [mem_ball, dist_eq_norm] using H
  exact (norm_le_norm_sub_add (deriv y t) (deriv y β)).trans (by linarith)
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem general_source_velocity_bound (n : ℕ) (hn : 0 < n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (Φ : ℂ → ℂ → ℂ) (U : Set ℂ) (R D : ℝ)
    (hF : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n)
    (hcoeff : ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R))
    (hbound : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, ‖Φ t z‖ ≤ D) :
    ∀ β ∈ ball (0 : ℂ) R, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ U, ‖Φ t z‖ ≤ Bf ∧
        ‖(G.comp (F t) / (F t).derivative).eval (Φ t z)‖ ≤ Bg := by
  intro β hβ
  obtain ⟨r, hβr, hrR⟩ := exists_between (show ‖β‖ < R by simpa only [mem_ball, dist_zero_right] using hβ)
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn (hcoeff.mono hsub)
  have ha := analytic_targetQuotient_eval n hn G
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin n → ℂ) × ℂ) (max B D)).exists_bound_of_continuousOn
    (ha.continuousOn.mono (subset_univ _))
  refine ⟨ball (0 : ℂ) r, isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hβr),
    D, C, ?_⟩
  intro t ht z hz
  have htR := hsub (ball_subset_closedBall ht)
  refine ⟨hbound t htR z hz, ?_⟩
  have hstate : ‖(Polynomial.toFn n (F t), Φ t z)‖ ≤ max B D :=
    norm_prod_le_iff.mpr ⟨(hB t (ball_subset_closedBall ht)).trans (le_max_left _ _),
      (hbound t htR z hz).trans (le_max_right _ _)⟩
  have H := hC (Polynomial.toFn n (F t), Φ t z) (by simpa only [mem_closedBall, dist_zero_right] using hstate)
  simpa only [monicFromCoefficients_toFn_of_degree (F t) n (hF t htR).1 (hF t htR).2] using H
end EHP
end
section
open Metric Set
namespace EHP
theorem autonomous_flow_add (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hV : AnalyticOnNhd ℂ V U) (R : ℝ)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (V (Φ t z)) t)
    (s t z : ℂ) (hs : s ∈ ball (0 : ℂ) R) (ht : t ∈ ball (0 : ℂ) R)
    (hst : t + s ∈ ball (0 : ℂ) R) (hz : z ∈ U) (hsz : Φ s z ∈ U) :
    Φ t (Φ s z) = Φ (t + s) z := by
  let T : Set ℂ := ball (0 : ℂ) R ∩ ball (-s) R
  have hR : 0 < R := lt_of_le_of_lt (dist_nonneg : 0 ≤ dist s 0) hs
  have hT0 : (0 : ℂ) ∈ T := by
    refine ⟨mem_ball_self hR, ?_⟩
    simpa only [mem_ball, dist_eq_norm, zero_sub, neg_neg, sub_zero] using hs
  have hTt : t ∈ T := by
    refine ⟨ht, ?_⟩
    simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] using hst
  have hshift (u : ℂ) (hu : u ∈ T) : u + s ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] using hu.2
  apply holomorphic_ode_unique V (Φ s z) (hV _ hsz)
    (fun u => Φ u (Φ s z)) (fun u => Φ (u + s) z) T
    (isOpen_ball.inter isOpen_ball)
    ((convex_ball (0 : ℂ) R).inter (convex_ball (-s) R)).isPreconnected
    hT0 (fun u hu => hflow _ hsz u hu.1) _ (h0 _ hsz) (by rw [zero_add]) hTt
  intro u hu
  simpa only [mul_one] using!
    (hflow z hz (u + s) (hshift u hu)).comp u ((hasDerivAt_id u).add_const s)
theorem autonomous_flow_inverse (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hV : AnalyticOnNhd ℂ V U) (R : ℝ)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (V (Φ t z)) t)
    (t z : ℂ) (ht : t ∈ ball (0 : ℂ) R) (hz : z ∈ U) (htz : Φ (-t) z ∈ U) :
    Φ t (Φ (-t) z) = z := by
  have hR : 0 < R := lt_of_le_of_lt (dist_nonneg : 0 ≤ dist t 0) ht
  have hneg : -t ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have H := autonomous_flow_add V Φ U hV R h0 hflow (-t) t z hneg ht
    (by simpa only [add_neg_cancel] using mem_ball_self hR) hz htz
  simpa only [add_neg_cancel, h0 z hz] using H
end EHP
end
section
open Metric Set
namespace EHP
theorem exists_buffered_neighborhood (K U : Set ℂ) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V L : Set ℂ, ∃ ρ > (0 : ℝ), IsOpen V ∧ K ⊆ V ∧
      IsCompact L ∧ L ⊆ U ∧ ∀ z ∈ V, closedBall z (2 * ρ) ⊆ L := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨thickening (δ / 4) K, cthickening δ K, δ / 4, by positivity,
    isOpen_thickening, self_subset_thickening (by positivity) K, hK.cthickening,
    hsub, ?_⟩
  intro z hz w hw
  obtain ⟨a, ha, hza⟩ := mem_thickening_iff.mp hz
  apply thickening_subset_cthickening δ K
  apply mem_thickening_iff.mpr
  refine ⟨a, ha, ?_⟩
  have hwz : dist w z ≤ 2 * (δ / 4) := mem_closedBall.mp hw
  exact (dist_triangle w z a).trans_lt (by linarith)
theorem buffered_ball_subset (U V L : Set ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hLU : L ⊆ U) (hbuffer : ∀ z ∈ V, closedBall z (2 * ρ) ⊆ L)
    (z x : ℂ) (hz : z ∈ V) (hx : dist x z ≤ ρ) :
    x ∈ L ∧ closedBall x ρ ⊆ U := by
  refine ⟨hbuffer z hz (mem_closedBall.mpr (by linarith)), ?_⟩
  intro w hw
  apply hLU
  apply hbuffer z hz
  apply mem_closedBall.mpr
  exact (dist_triangle w x z).trans (by have H := mem_closedBall.mp hw; linarith)
theorem analytic_derivative_bound_on_buffer (f : ℂ → ℂ) (U : Set ℂ)
    (hf : AnalyticOnNhd ℂ f U) (B ρ : ℝ) (hρ : 0 < ρ)
    (hb : ∀ z ∈ U, ‖f z‖ ≤ B) (x : ℂ) (hball : closedBall x ρ ⊆ U) :
    ‖deriv f x‖ ≤ B / ρ := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
  · refine ⟨(hf.differentiableOn.mono (ball_subset_closedBall.trans hball)), ?_⟩
    exact hf.continuousOn.mono (by simpa only [closure_ball x hρ.ne'] using hball)
  · exact fun z hz => hb z (hball (sphere_subset_closedBall hz))
end EHP
end
section
open Metric Set Filter
open scoped Topology
namespace EHP
def compensatedSource (Φ χ : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ := Φ t (χ (-t) z)
def compensatedVelocity (Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (Φ χ : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ :=
  Q t (compensatedSource Φ χ t z) - deriv (Φ t) (χ (-t) z) * W (χ (-t) z)
theorem compensatedSource_hasDerivAt (Φ χ Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (R : ℝ)
    (hΦa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U)
    (hQa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Q t) univ)
    (hΦ : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (Q t (Φ t z)) t)
    (hb : ∀ β ∈ ball (0 : ℂ) R, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ U, ‖Φ t z‖ ≤ Bf ∧ ‖Q t (Φ t z)‖ ≤ Bg)
    (hχ : ∀ z ∈ V, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => χ u z) (W (χ t z)) t)
    (hmap : ∀ t ∈ ball (0 : ℂ) R, MapsTo (χ t) V U)
    (z β : ℂ) (hz : z ∈ V) (hβ : β ∈ ball (0 : ℂ) R) :
    HasDerivAt (fun t => compensatedSource Φ χ t z)
      (compensatedVelocity Q W Φ χ β z) β := by
  have hneg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : -t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have hy (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      HasDerivAt (fun u => χ (-u) z) (-W (χ (-t) z)) t := by
    simpa only [mul_neg_one] using!
      (hχ z hz (-t) (hneg t ht)).comp t ((hasDerivAt_id t).neg)
  have hya : AnalyticOnNhd ℂ (fun t => χ (-t) z) (ball (0 : ℂ) R) :=
    DifferentiableOn.analyticOnNhd
      (fun t ht => (hy t ht).differentiableAt.differentiableWithinAt) isOpen_ball
  have H := parameter_chain_rule Φ (fun t w => Q t (Φ t w))
    (ball (0 : ℂ) R) U isOpen_ball hU hΦa
    (fun t ht => (hQa t ht).comp (hΦa t ht) (mapsTo_univ _ _))
    (fun t ht w hw => hΦ w hw t ht) hb
    (fun t => χ (-t) z) hya (fun t ht => hmap (-t) (hneg t ht) hz) β hβ
  simpa only [compensatedSource, compensatedVelocity, (hy β hβ).deriv,
    mul_neg, ← sub_eq_add_neg] using H
theorem compensatedSource_jacobian (Φ χ Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V) (R ρ B C : ℝ) (hρ : 0 < ρ)
    (hΦa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U)
    (hQa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Q t) univ)
    (hWa : AnalyticOnNhd ℂ W U)
    (hΦ : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (Q t (Φ t z)) t)
    (hb : ∀ β ∈ ball (0 : ℂ) R, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ U, ‖Φ t z‖ ≤ Bf ∧ ‖Q t (Φ t z)‖ ≤ Bg)
    (hχ : ∀ z ∈ V, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => χ u z) (W (χ t z)) t)
    (hχa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (χ t) V)
    (hmap : ∀ t ∈ ball (0 : ℂ) R, MapsTo (χ t) V U)
    (hbuffer : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, closedBall (χ t z) ρ ⊆ U)
    (hB : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, ‖Φ t z‖ ≤ B)
    (hC : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, ‖W (χ t z)‖ ≤ C)
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : z ∈ V) :
    HasDerivAt (fun t => deriv (compensatedSource Φ χ t) z)
      (deriv (compensatedVelocity Q W Φ χ β) z) β := by
  have hneg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : -t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have hf (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      AnalyticOnNhd ℂ (compensatedSource Φ χ t) V :=
    (hΦa t ht).comp (hχa (-t) (hneg t ht)) (hmap (-t) (hneg t ht))
  have hg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      AnalyticOnNhd ℂ (compensatedVelocity Q W Φ χ t) V := by
    exact ((hQa t ht).comp (hf t ht) (mapsTo_univ _ _)).sub
      (((hΦa t ht).deriv.comp (hχa (-t) (hneg t ht)) (hmap (-t) (hneg t ht))).mul
        (hWa.comp (hχa (-t) (hneg t ht)) (hmap (-t) (hneg t ht))))
  apply parameter_derivative_of_spatial_derivative
    (compensatedSource Φ χ) (compensatedVelocity Q W Φ χ)
    (ball (0 : ℂ) R) V isOpen_ball hV hf hg
    (fun t ht w hw => compensatedSource_hasDerivAt Φ χ Q W U V hU R hΦa hQa hΦ hb
      hχ hmap w t hw ht) _ β z hβ hz
  intro t ht
  obtain ⟨s, hs, _, Bg, hBg⟩ := hb t ht
  refine ⟨s ∩ ball (0 : ℂ) R, inter_mem hs (isOpen_ball.mem_nhds ht),
    Bg + (max B 0 / ρ) * max C 0, ?_⟩
  intro u hu w hw
  have hnu := hneg u hu.2
  have hJ := analytic_derivative_bound_on_buffer (Φ u) U (hΦa u hu.2) (max B 0) ρ hρ
    (fun x hx => (hB u hu.2 x hx).trans (le_max_left _ _)) (χ (-u) w)
    (hbuffer (-u) hnu w hw)
  have hW := (hC (-u) hnu w hw).trans (le_max_left C 0)
  calc
    ‖compensatedVelocity Q W Φ χ u w‖ ≤
        ‖Q u (Φ u (χ (-u) w))‖ + ‖deriv (Φ u) (χ (-u) w) * W (χ (-u) w)‖ :=
      norm_sub_le _ _
    _ ≤ Bg + (max B 0 / ρ) * max C 0 := by
      rw [norm_mul]
      exact add_le_add (hBg u hu.1 _ (hmap (-u) hnu hw)).2
        (mul_le_mul hJ hW (norm_nonneg _) (by positivity))
theorem compensatedSource_initial_jacobian (Φ χ : ℂ → ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hΦ0 : ∀ z ∈ U, Φ 0 z = z) (hχ0 : ∀ z ∈ V, χ 0 z = z)
    (z : ℂ) (hz : z ∈ V) : deriv (compensatedSource Φ χ 0) z = 1 := by
  have he : compensatedSource Φ χ 0 =ᶠ[𝓝 z] id := by
    filter_upwards [hV.mem_nhds hz] with w hw
    simp only [compensatedSource, neg_zero, hχ0 w hw, hΦ0 w (hVU hw), id_eq]
  exact he.deriv_eq.trans (hasDerivAt_id z).deriv
theorem compensatedVelocity_initial (Φ χ Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hVU : V ⊆ U)
    (hΦ0 : ∀ z ∈ U, Φ 0 z = z) (hχ0 : ∀ z ∈ V, χ 0 z = z)
    (z : ℂ) (hz : z ∈ V) :
    compensatedVelocity Q W Φ χ 0 z = Q 0 z - W z := by
  have he : Φ 0 =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds (hVU hz)] with w hw
    exact hΦ0 w hw
  have hJ : deriv (Φ 0) z = 1 := he.deriv_eq.trans (hasDerivAt_id z).deriv
  simp only [compensatedVelocity, compensatedSource, neg_zero, hχ0 z hz,
    hΦ0 z (hVU hz), hJ, one_mul]
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_fixed_level_deformation (n : ℕ) (hn : 2 ≤ n)
    (p G N D : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hG : G ≠ 0) (hN : N ≠ 0)
    (hD : ∀ z ∈ lemniscate p, D.eval z ≠ 0)
    (hidentity : ∀ z, D.eval z ≠ 0 →
      p.derivative.eval z * (N.eval z / D.eval z) = G.eval (p.eval z)) :
    ∃ R > (0 : ℝ), ∃ V : Set ℂ, ∃ F : ℂ → ℂ[X], ∃ Ψ : ℂ → ℂ → ℂ,
      IsOpen V ∧ lemniscate p ⊆ V ∧ F 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n ∧ IsCentered (F t)) ∧
      (∀ z ∈ V, Ψ 0 z = z) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Ψ t) V) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (Ψ t) V) ∧
      (∀ z ∈ V, AnalyticOnNhd ℂ (fun t => deriv (Ψ t) z) (ball (0 : ℂ) R)) ∧
      (∀ z ∈ V, deriv (Ψ 0) z = 1) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, deriv (Ψ t) z ≠ 0) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, (F t).eval (Ψ t z) = p.eval z) ∧
      (∀ z ∈ V, deriv (fun t => deriv (Ψ t) z) 0 =
        deriv (fun w => (((G.comp p / p.derivative) * D - N).eval w) / D.eval w) z) ∧
      ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R) := by
  have hn0 : 0 < p.natDegree := by omega
  obtain ⟨U, hU, hKU, hDU, B, hB, hUb⟩ :=
    exists_bounded_rational_neighborhood D (lemniscate p) (isCompact_lemniscate p hn0) hD
  have hzB (z : ℂ) (hz : z ∈ U) : ‖z‖ ≤ B :=
    (norm_fst_le (z, (D.eval z)⁻¹)).trans (hUb z hz)
  obtain ⟨A₀, hA₀⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    p.continuous.continuousOn
  let A := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hpU (z : ℂ) (hz : z ∈ U) : ‖p.eval z‖ ≤ A :=
    (hA₀ z (by simpa only [mem_closedBall, dist_zero_right] using hzB z hz)).trans (le_max_left _ _)
  obtain ⟨r₁, hr₁, _, _, BΦ, F, Φ, g, hF0, hF, hdF, hΦ0, hΦ, hΦa,
    hΦi, hΦd, hcomp, _, hΦB, hg0, hg, _⟩ :=
    exists_general_target_deformation n hn p G hp hd hc hG U hU B A hB.le hA hzB hpU
  obtain ⟨r₂, hr₂, M, hM, χ, hχ0, hχ, hχa, hχi, hχd, hχD, hχclose⟩ :=
    exists_regular_rational_flow N D hN U hU hDU B hB.le hUb
  obtain ⟨V, L, ρ, hρ, hV, hKV, hL, hLU, hbuffer⟩ :=
    exists_buffered_neighborhood (lemniscate p) U (isCompact_lemniscate p hn0) hU hKU
  have hVU : V ⊆ U := by
    intro z hz
    exact hLU (hbuffer z hz (mem_closedBall_self (by positivity)))
  let W : ℂ → ℂ := fun z => N.eval z / D.eval z
  have hWa : AnalyticOnNhd ℂ W U := by
    intro z hz
    exact ((AnalyticOnNhd.eval_polynomial N) z (mem_univ _)).div
      ((AnalyticOnNhd.eval_polynomial D) z (mem_univ _)) (hDU z hz)
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (hWa.continuousOn.mono hLU)
  let R := min r₁ (min r₂ (ρ / (M + 1)))
  have hR : 0 < R := lt_min hr₁ (lt_min hr₂ (div_pos hρ (by linarith)))
  have hR1 : R ≤ r₁ := min_le_left _ _
  have hR2 : R ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hRM : R ≤ ρ / (M + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hneg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : -t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have hχnear (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ V) :
      dist (χ t z) z ≤ ρ := by
    have htM : ‖t‖ ≤ ρ / (M + 1) :=
      (show ‖t‖ < R from by simpa only [mem_ball, dist_zero_right] using ht).le.trans hRM
    have htρ := (le_div_iff₀ (show 0 < M + 1 by linarith)).mp htM
    rw [dist_eq_norm]
    exact (hχclose z (hVU hz) t (ball_subset_ball hR2 ht)).trans (by nlinarith [norm_nonneg t])
  have hχbuffer (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ V) :
      χ t z ∈ L ∧ closedBall (χ t z) ρ ⊆ U :=
    buffered_ball_subset U V L ρ hρ.le hLU hbuffer z (χ t z) hz (hχnear t ht z hz)
  have hχmap (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : MapsTo (χ t) V U :=
    fun z hz => hLU (hχbuffer t ht z hz).1
  let Q : ℂ → ℂ → ℂ := fun t => (G.comp (F t) / (F t).derivative).eval
  have hFR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) := hF t (ball_subset_ball hR1 ht)
  have hΦaR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) := hΦa t (ball_subset_ball hR1 ht)
  have hχaR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :=
    (hχa t (ball_subset_ball hR2 ht)).mono hVU
  have hcoeff : ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hdF j t (ball_subset_ball hR1 ht)).continuousAt
  have hb := general_source_velocity_bound n (by omega) G F Φ U R BΦ
    (fun t ht => ⟨(hFR t ht).1, (hFR t ht).2.1⟩) hcoeff
    (fun t ht z hz => hΦB z hz t (ball_subset_ball hR1 ht))
  have hJ (t z : ℂ) (ht : t ∈ ball (0 : ℂ) R) (hz : z ∈ V) :=
    compensatedSource_jacobian Φ χ Q W U V hU hV R ρ BΦ C hρ hΦaR
      (fun t _ => AnalyticOnNhd.eval_polynomial _) hWa
      (fun w hw u hu => hΦ w hw u (ball_subset_ball hR1 hu)) hb
      (fun w hw u hu => hχ w (hVU hw) u (ball_subset_ball hR2 hu)) hχaR hχmap
      (fun u hu w hw => (hχbuffer u hu w hw).2)
      (fun u hu w hw => hΦB w hw u (ball_subset_ball hR1 hu))
      (fun u hu w hw => hC _ (hχbuffer u hu w hw).1) t z ht hz
  let Ψ := compensatedSource Φ χ
  have hΨa (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : AnalyticOnNhd ℂ (Ψ t) V :=
    (hΦaR t ht).comp (hχaR (-t) (hneg t ht)) (hχmap (-t) (hneg t ht))
  have hpW (z : ℂ) (hz : z ∈ U) : p.eval z ∈ ball (0 : ℂ) (A + 1) := by
    simpa only [mem_ball, dist_zero_right] using (hpU z hz).trans_lt (lt_add_one A)
  have hproj (z : ℂ) (hz : z ∈ U) (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      p.eval (χ t z) = g t (p.eval z) := by
    apply rational_flow_polynomial_projection p G N D (fun u => χ u z)
      (fun u => g u (p.eval z)) R hR hidentity
      (fun u hu => hχD z hz u (ball_subset_ball hR2 hu))
      (fun u hu => hχ z hz u (ball_subset_ball hR2 hu))
      (fun u hu => hg (p.eval z) (hpW z hz) u (ball_subset_ball hR1 hu))
      (by rw [hχ0 z hz, hg0 _ (hpW z hz)]) t ht
  refine ⟨R, hR, V, F, Ψ, hV, hKV, hF0, hFR, ?_, hΨa, ?_, ?_, ?_, ?_, ?_, ?_, hcoeff⟩
  · intro z hz
    simp only [Ψ, compensatedSource, neg_zero, hχ0 z (hVU hz), hΦ0 z (hVU hz)]
  · intro t ht z hz w hw he
    apply hχi (-t) (ball_subset_ball hR2 (hneg t ht)) (hVU hz) (hVU hw)
    exact hΦi t (ball_subset_ball hR1 ht) (hχmap (-t) (hneg t ht) hz)
      (hχmap (-t) (hneg t ht) hw) he
  · intro z hz
    exact DifferentiableOn.analyticOnNhd
      (fun t ht => (hJ t z ht hz).differentiableAt.differentiableWithinAt) isOpen_ball
  · intro z hz
    exact compensatedSource_initial_jacobian Φ χ U V hU hV hVU hΦ0
      (fun w hw => hχ0 w (hVU hw)) z hz
  · intro t ht z hz
    have hnt := hneg t ht
    have H := ((hΦaR t ht (χ (-t) z) (hχmap (-t) hnt hz)).differentiableAt.hasDerivAt).comp z
      (hχaR (-t) hnt z hz).differentiableAt.hasDerivAt
    change deriv (Φ t ∘ χ (-t)) z ≠ 0
    rw [H.deriv]
    exact mul_ne_zero (hΦd t (ball_subset_ball hR1 ht) _ (hχmap (-t) hnt hz))
      (hχd (-t) (ball_subset_ball hR2 hnt) z (hVU hz))
  · intro t ht z hz
    have hnt := hneg t ht
    change (F t).eval (Φ t (χ (-t) z)) = p.eval z
    rw [hcomp t (ball_subset_ball hR1 ht) _ (hχmap (-t) hnt hz), hproj z (hVU hz) (-t) hnt]
    apply autonomous_flow_inverse G.eval g (ball (0 : ℂ) (A + 1))
      ((AnalyticOnNhd.eval_polynomial G).mono (subset_univ _)) R hg0
      (fun w hw u hu => hg w hw u (ball_subset_ball hR1 hu)) t (p.eval z) ht (hpW z (hVU hz))
    rw [← hproj z (hVU hz) (-t) hnt]
    exact hpW _ (hχmap (-t) hnt hz)
  · intro z hz
    rw [(hJ 0 z (mem_ball_self hR) hz).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hV.mem_nhds hz] with w hw
    rw [compensatedVelocity_initial Φ χ Q W U V hU hVU hΦ0
      (fun a ha => hχ0 a (hVU ha)) w hw]
    dsimp only [Q, W]
    rw [hF0, eval_sub, eval_mul]
    field_simp [hDU w (hVU hw)]
end EHP
end
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem hausdorffMeasure_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi) :
    μH[1] ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hmeasureS : μH[1] S = ENNReal.ofReal (b - a) := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have h := hausdorffMeasure_image_eq_lintegral_deriv f df S hS
    (hmeasureS.trans_lt ENNReal.ofReal_lt_top) hinj (fun z _ => hderiv z)
    (fun z hz => by simp [df])
  rw [setLIntegral_congr_fun hS.measurableSet hnorm] at h
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [hmeasureS] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h
theorem hausdorffMeasure_unitCircle :
    μH[1] (Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  apply le_antisymm hausdorffMeasure_unitCircle_le
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) (𝓝[<] Real.pi)
      (𝓝 (ENNReal.ofReal (2 * Real.pi))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  apply le_of_tendsto ht
  have hpositive : ∀ᶠ r : ℝ in 𝓝[<] Real.pi, 0 < r :=
    (show ∀ᶠ r : ℝ in 𝓝 Real.pi, 0 < r from Ioi_mem_nhds Real.pi_pos).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpositive] with r hr hpos
  change r < Real.pi at hr
  have h := hausdorffMeasure_circleArc (-r) r (by linarith)
  rw [sub_neg_eq_add, ← two_mul] at h
  rw [← h]
  apply measure_mono
  rintro z ⟨t, ht, rfl⟩
  simp [Complex.norm_exp_ofReal_mul_I]
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_pos (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    0 < inverseSpeed p w := by
  obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
  let ζ : p.eval ⁻¹' {w} := ⟨z, hz⟩
  have H : 0 < (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ := by
    exact ENNReal.inv_pos.mpr ENNReal.coe_ne_top
  change 0 < ∑' q : p.eval ⁻¹' {w}, (‖p.derivative.eval q.1‖₊ : ℝ≥0∞)⁻¹
  exact H.trans_le (ENNReal.le_tsum (f := fun q : p.eval ⁻¹' {w} =>
    (‖p.derivative.eval q.1‖₊ : ℝ≥0∞)⁻¹) ζ)
theorem length_pos (p : ℂ[X]) (hn : 0 < p.natDegree) : 0 < length p := by
  rw [length_eq_inverseSpeed_circle p hn,
    lintegral_pos_iff_support (inverseSpeed_measurable p hn)]
  have H : Function.support (inverseSpeed p) = univ := by
    ext w
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (inverseSpeed_pos p hn w).ne'
  rw [H, Measure.restrict_apply_univ, hausdorffMeasure_unitCircle]
  exact ENNReal.ofReal_pos.mpr (by positivity)
theorem rational_derivative_energy_pos (p A D : ℂ[X])
    (hn : 0 < p.natDegree) (hD : D ≠ 0) (hW : wronskian A D ≠ 0) :
    0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun w => A.eval w / D.eval w) z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  let S : Set ℂ := {z | (wronskian A D).eval z = 0} ∪ {z | D.eval z = 0}
  have hS : S.Finite :=
    (show Set.Finite {z | (wronskian A D).eval z = 0} from
      finite_setOfPred_isRoot hW).union
    (show Set.Finite {z | D.eval z = 0} from finite_setOfPred_isRoot hD)
  letI : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hnull : μH[1] S = 0 := hS.measure_zero _
  let f : ℂ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖deriv (fun w => A.eval w / D.eval w) z‖ ^ 2)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((measurable_deriv _).norm.pow_const 2)
  have hpos (z : ℂ) (hz : z ∉ S) : 0 < f z := by
    have hzD : D.eval z ≠ 0 := fun h => hz (Or.inr h)
    have hzW : (wronskian A D).eval z ≠ 0 := fun h => hz (Or.inl h)
    have hd := ((A.hasDerivAt z).div (D.hasDerivAt z) hzD).deriv
    change deriv (fun w => A.eval w / D.eval w) z =
      (A.derivative.eval z * D.eval z - A.eval z * D.derivative.eval z) / D.eval z ^ 2 at hd
    have hnum : A.derivative.eval z * D.eval z - A.eval z * D.derivative.eval z ≠ 0 := by
      intro H
      apply hzW
      simp only [wronskian, eval_sub, eval_mul]
      rw [sub_eq_zero] at H ⊢
      exact H.symm
    have hdz : deriv (fun w => A.eval w / D.eval w) z ≠ 0 := by
      rw [hd]
      exact div_ne_zero hnum (pow_ne_zero _ hzD)
    exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hdz))
  have hmeasure : 0 < μH[1] (lemniscate p \ S) := by
    rw [measure_sdiff_null hnull]
    exact length_pos p hn
  apply (setLIntegral_pos_iff hf).mpr
  exact hmeasure.trans_le (measure_mono (fun z hz => ⟨(hpos z hz.2).ne', hz.1⟩))
theorem wronskian_ne_zero_of_coprime_denominator_root (A D : ℂ[X])
    (hc : IsCoprime A D) (hD : D ≠ 0) (ζ : ℂ) (hζ : D.eval ζ = 0) :
    wronskian A D ≠ 0 := by
  intro h
  have hd : D.derivative = 0 := (hc.wronskian_eq_zero_iff.mp h).2
  have hconst := eq_C_of_derivative_eq_zero hd
  rw [hconst, eval_C] at hζ
  apply hD
  rw [hconst, hζ, C_0]
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem coprime_quotient_velocity_numerator (N D Q : ℂ[X]) (h : IsCoprime N D) :
    IsCoprime (Q * D - N) D := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨-a, a * Q + b, ?_⟩
  calc
    -a * (Q * D - N) + (a * Q + b) * D = a * N + b * D := by ring
    _ = 1 := hab
theorem equality_denominator_at_off_circle_critical (p : ℂ[X]) (S : Finset ℂ)
    (hS : ∀ v ∈ S, ‖v‖ = 1) (N D d : ℂ[X])
    (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (ζ : ℂ) (hζ : IsCriticalPoint p ζ)
    (hoff : ‖p.eval ζ‖ ≠ 1) : D.eval ζ = 0 := by
  have hG : (equalityTarget S).eval (p.eval ζ) ≠ 0 := by
    rw [ne_eq, equalityTarget_eval_zero_iff]
    exact fun h => hoff (hS _ h)
  have hNe := congrArg (fun F : ℂ[X] => F.eval ζ) hN
  simp only [eval_mul, eval_comp] at hNe
  have hd : d.eval ζ ≠ 0 := (mul_ne_zero_iff.mp (hNe ▸ hG)).2
  have hDe := congrArg (fun F : ℂ[X] => F.eval ζ) hD
  change p.derivative.eval ζ = 0 at hζ
  rw [eval_mul, hζ] at hDe
  exact (mul_eq_zero.mp hDe).resolve_right hd
theorem equality_velocity_energy_pos (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Finset ℂ) (hS : ∀ v ∈ S, ‖v‖ = 1) (N D d Q : ℂ[X])
    (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (hc : IsCoprime N D)
    (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun w => (Q * D - N).eval w / D.eval w) z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  have hD0 : D ≠ 0 := left_ne_zero_of_mul
    (hD ▸ (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0))
  apply rational_derivative_energy_pos p (Q * D - N) D hn hD0
  exact wronskian_ne_zero_of_coprime_denominator_root _ D
    (coprime_quotient_velocity_numerator N D Q hc) hD0 ζ
    (equality_denominator_at_off_circle_critical p S hS N D d hN hD ζ hζ hoff)
end EHP
end
section
open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal
namespace EHP
theorem exists_length_increase_of_analytic_variation
    (p : ℂ[X]) (hn : 0 < p.natDegree) (F : ℂ → ℂ[X]) (Ψ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hcurve : lemniscate p ⊆ U) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hspatial : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Ψ t) U)
    (hinj : ∀ t ∈ ball (0 : ℂ) R, InjOn (Ψ t) U)
    (hparam : ∀ z ∈ lemniscate p, AnalyticOnNhd ℂ (fun t => deriv (Ψ t) z) (ball (0 : ℂ) R))
    (hinit : ∀ z ∈ lemniscate p, deriv (Ψ 0) z = 1)
    (hne : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ lemniscate p, deriv (Ψ t) z ≠ 0)
    (hmap : ∀ t ∈ ball (0 : ℂ) R, MapsTo (Ψ t) (lemniscate p) (lemniscate (F t)))
    (hpos : 0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ)) :
    ∃ t ∈ sphere (0 : ℂ) r, length p < length (F t) := by
  classical
  let J : lemniscate p → ℂ → ℂ := fun z t => deriv (Ψ t) z
  let μ : Measure (lemniscate p) := (μH[1] : Measure ℂ).comap Subtype.val
  have hs : MeasurableSet (lemniscate p) := (isCompact_lemniscate p hn).measurableSet
  have hmass : μ univ = length p := by
    rw [show μ univ = (μH[1] : Measure ℂ) (Subtype.val '' (univ : Set (lemniscate p))) from
      comap_subtype_coe_apply hs _ univ]
    simp only [image_univ, Subtype.range_coe, length]
  letI : IsFiniteMeasure μ := ⟨by rw [hmass]; exact length_lt_top p hn⟩
  have henergy : 0 < ∫⁻ z, ENNReal.ofReal (‖deriv (J z) 0‖ ^ 2) ∂μ := by
    rw [show (∫⁻ z, ENNReal.ofReal (‖deriv (J z) 0‖ ^ 2) ∂μ) =
      ∫⁻ z in lemniscate p,
        ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ) from
      by simpa only [J, μ] using!
        lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
          (fun z : ℂ => ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2))]
    exact hpos
  have H := analytic_jacobian_average_strict μ J R r hr hrR
    (fun z => hparam z z.property)
    (fun t _ => (measurable_deriv (Ψ t)).comp measurable_subtype_coe)
    (fun z => hinit z z.property) (fun z t ht => hne t ht z z.property) henergy
  rw [hmass] at H
  by_contra hno
  push Not at hno
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ sphere (0 : ℂ) r := by
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have htime (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R :=
    closedBall_subset_ball hrR (sphere_subset_closedBall (hcircle θ))
  have hupper (θ : ℝ) : (∫⁻ z, ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ) ≤ length p := by
    let t := circleMap 0 r θ
    have hlength := lemniscate_image_length p hn (Ψ t) (deriv (Ψ t))
      ((hinj t (htime θ)).mono hcurve)
      (fun z hz => (hspatial t (htime θ) z (hcurve hz)).hasStrictDerivAt)
      (hne t (htime θ))
    have hi : (∫⁻ z, ENNReal.ofReal ‖J z t‖ ∂μ) = μH[1] (Ψ t '' lemniscate p) := by
      rw [hlength]
      simpa only [J, μ, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal] using!
        lintegral_subtype_comap hs (fun z : ℂ => ENNReal.ofReal ‖deriv (Ψ t) z‖)
    rw [hi]
    exact (measure_mono (hmap t (htime θ)).image_subset).trans (hno t (hcircle θ))
  have hle : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ z, ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ) ≤
        length p := by
    calc
      _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ _θ in Ioc 0 (2 * Real.pi), length p) :=
        by gcongr; exact hupper _
      _ = length p := by
        simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_Ioc, sub_zero]
        rw [mul_left_comm, ENNReal.inv_mul_cancel
          (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ENNReal.ofReal_ne_top, mul_one]
  exact (not_lt_of_ge hle) H
end EHP
end
section
open Polynomial Metric Set MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem exists_longer_centered_near_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : IsCentered p) (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1)
    (s : Set (Fin n → ℂ)) (hs : s ∈ 𝓝 (Polynomial.toFn n p)) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧
      Polynomial.toFn n q ∈ s ∧ length p < length q := by
  have hn0 : 0 < p.natDegree := by omega
  obtain ⟨S, hS⟩ := exists_equality_target p hn0
  have hSunit : ∀ v ∈ S, ‖v‖ = 1 := fun v hv => ((hS v).mp hv).2
  have hScover : ∀ a, IsCriticalPoint p a → ‖p.eval a‖ = 1 → p.eval a ∈ S := by
    intro a ha ha1
    exact (hS _).mpr ⟨⟨a, ha, rfl⟩, ha1⟩
  let G := equalityTarget S
  have hGp : G.comp p ≠ 0 := equalityTarget_comp_ne_zero S p hn0
  have hG : G ≠ 0 := by
    intro he
    exact hGp (by rw [he, zero_comp])
  obtain ⟨N, D, d, hN, hD, hcop, _, _⟩ :=
    exists_reduced_polynomial_fraction (G.comp p) p.derivative (derivative_ne_zero.mpr hn0.ne')
  have hN0 : N ≠ 0 := left_ne_zero_of_mul (hN ▸ hGp)
  obtain ⟨R, hR, V, F, Ψ, hV, hcurve, hF0, hF, hΨ0, hΨa, hΨi, hJ, hJ0, hJne, hcomp, hJ1, hcoeff⟩ :=
    exists_fixed_level_deformation n hn p G N D hp hd hc hG hN0
      (equality_reduced_denominator_on_lemniscate p hn0 S hScover N D d hN hD hcop)
      (equality_reduced_field_identity p S N D d hN hD)
  have hpos : 0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
    have he : (∫⁻ z in lemniscate p,
        ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
        ∫⁻ z in lemniscate p, ENNReal.ofReal
          (‖deriv (fun w => (((G.comp p / p.derivative) * D - N).eval w) / D.eval w) z‖ ^ 2)
            ∂(μH[1] : Measure ℂ) := by
      apply setLIntegral_congr_fun (isClosed_lemniscate p).measurableSet
      intro z hz
      dsimp only
      rw [hJ1 z (hcurve hz)]
    rw [he]
    exact equality_velocity_energy_pos p hn0 S hSunit N D d (G.comp p / p.derivative)
      hN hD hcop ζ hζ hoff
  have hFs : s ∈ 𝓝 (Polynomial.toFn n (F 0)) := by simpa only [hF0] using hs
  have hnear := (hcoeff.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))).eventually hFs
  obtain ⟨δ, hδ, hδsub⟩ := nhds_basis_ball.mem_iff.mp hnear
  let r := min (R / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos hδ)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hrδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨t, ht, hlong⟩ := exists_length_increase_of_analytic_variation p hn0 F Ψ V hcurve
    R r hr hrR hΨa hΨi
    (fun z hz => hJ z (hcurve hz)) (fun z hz => hJ0 z (hcurve hz))
    (fun t ht z hz => hJne t ht z (hcurve hz)) (by
      intro t ht z hz
      change ‖(F t).eval (Ψ t z)‖ = 1
      rw [hcomp t ht z (hcurve hz)]
      exact hz) hpos
  have htR : t ∈ ball (0 : ℂ) R :=
    closedBall_subset_ball hrR (sphere_subset_closedBall ht)
  exact ⟨F t, (hF t htR).1, (hF t htR).2.1, (hF t htR).2.2,
    hδsub (closedBall_subset_ball hrδ (sphere_subset_closedBall ht)), hlong⟩
theorem exists_longer_centered_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : IsCentered p) (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧ length p < length q := by
  obtain ⟨q, hq, hdq, hcq, _, hlong⟩ := exists_longer_centered_near_of_off_circle_critical
    n hn p hp hd hc ζ hζ hoff univ (univ_mem : univ ∈ 𝓝 (Polynomial.toFn n p))
  exact ⟨q, hq, hdq, hcq, hlong⟩
theorem isCriticalPoint_comp_translate (p : ℂ[X]) (a ζ : ℂ) :
    IsCriticalPoint (p.comp (X + C a)) (ζ - a) ↔ IsCriticalPoint p ζ := by
  simp only [IsCriticalPoint, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
theorem exists_longer_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ length p < length q := by
  obtain ⟨hpc, hdc, hcc, hlc⟩ := centeredPolynomial_spec p hp (by omega)
  have hζc : IsCriticalPoint (centeredPolynomial p) (ζ - centeringShift p) :=
    (isCriticalPoint_comp_translate p (centeringShift p) ζ).mpr hζ
  have heval : (centeredPolynomial p).eval (ζ - centeringShift p) = p.eval ζ := by
    simp only [centeredPolynomial, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
  obtain ⟨q, hq, hdq, _, hlong⟩ := exists_longer_centered_of_off_circle_critical n hn
    (centeredPolynomial p) hpc (hdc.trans hd) hcc (ζ - centeringShift p) hζc (by simpa only [heval] using hoff)
  exact ⟨q, hq, hdq, by simpa only [hlc] using hlong⟩
theorem critical_values_on_unit_circle_of_maximal
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hmax : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p) :
    ∀ v ∈ criticalValues p, ‖v‖ = 1 := by
  rintro v ⟨ζ, hζ, rfl⟩
  by_contra hoff
  obtain ⟨q, hq, hdq, hlong⟩ := exists_longer_of_off_circle_critical n hn p hp hd ζ hζ hoff
  exact (not_lt_of_ge (hmax q hq hdq)) hlong
end EHP
end
section
open Polynomial
namespace EHP
def affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)
theorem affineNormalizedPolynomial_natDegree (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    (affineNormalizedPolynomial p a b).natDegree = p.natDegree := by
  simp [affineNormalizedPolynomial, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
    natDegree_comp, natDegree_C_mul_X a ha]
theorem affineNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (a b : ℂ) (ha : a ≠ 0) : (affineNormalizedPolynomial p a b).Monic := by
  have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
    rw [add_comm, leadingCoeff_add_of_degree_lt
      (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
    one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]
theorem affineNormalizedPolynomial_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).eval z =
      (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, eval_comp]
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate
namespace EHP
theorem moving_circle_norm_equation (β u : ℂ) (hβ : ‖β‖ < 1) :
    u ∈ mobius β '' sphere (0 : ℂ) 1 ↔
      ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ = 1 := by
  have hs : sphere (0 : ℂ) 1 = {w : ℂ | ‖w‖ = 1} := by
    ext w; simp only [mem_sphere, dist_zero_right, mem_ofPred_eq]
  rw [hs, moving_circle_eq β hβ]
  change (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 ↔ _
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have he : ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ ^ 2 - 1 =
      (1 - ‖β‖ ^ 2) * ((1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re - 1) := by
    change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - conj β‖ ^ 2 - 1 = _
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, zero_add]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), one_pow]
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at he
    linarith
  · intro h
    rw [h, sub_self] at he
    have H := (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt ht)
    linarith
def circleNormalizedPolynomial (p : ℂ[X]) (β : ℂ) (a : ℝ) : ℂ[X] :=
  affineNormalizedPolynomial p (a : ℂ)⁻¹ 0 - C (star β)
theorem circleNormalizedPolynomial_eval (p : ℂ[X]) (β z : ℂ) (a : ℝ) :
    (circleNormalizedPolynomial p β a).eval z =
      (a : ℂ) ^ p.natDegree * p.eval ((a : ℂ)⁻¹ * z) - star β := by
  simp only [circleNormalizedPolynomial, eval_sub, eval_C, affineNormalizedPolynomial_eval,
    inv_pow, inv_inv, add_zero]
theorem circleNormalizedPolynomial_natDegree (p : ℂ[X]) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    (circleNormalizedPolynomial p β a).natDegree = p.natDegree := by
  rw [circleNormalizedPolynomial, natDegree_sub_C,
    affineNormalizedPolynomial_natDegree p _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))]
theorem circleNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    (circleNormalizedPolynomial p β a).Monic := by
  have hdeg := affineNormalizedPolynomial_natDegree p (a : ℂ)⁻¹ 0
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
  change (affineNormalizedPolynomial p (a : ℂ)⁻¹ 0 - C (star β)).leadingCoeff = 1
  rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.mp (by simpa only [hdeg] using hn)))]
  exact affineNormalizedPolynomial_monic p hp _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
theorem circleNormalizedPolynomial_lemniscate (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
    (a : ℝ) (ha : 0 < a) (hpow : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
    lemniscate (circleNormalizedPolynomial p β a) =
      (fun z : ℂ => (a : ℂ) * z) '' (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpowc : (a : ℂ) ^ p.natDegree = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hpow
  ext z
  simp only [mem_lemniscate, circleNormalizedPolynomial_eval, hpowc]
  constructor
  · intro hz
    refine ⟨(a : ℂ)⁻¹ * z, ?_, ?_⟩
    · exact (moving_circle_norm_equation β _ hβ).mpr hz
    · simp only [← mul_assoc, mul_inv_cancel₀ hac, one_mul]
  · rintro ⟨w, hw, rfl⟩
    simpa only [← mul_assoc, inv_mul_cancel₀ hac, one_mul] using
      (moving_circle_norm_equation β (p.eval w) hβ).mp hw
theorem circleNormalizedPolynomial_length (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
    (a : ℝ) (ha : 0 < a) (hpow : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
    length (circleNormalizedPolynomial p β a) =
      ENNReal.ofReal a * μH[1] (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
  rw [length, circleNormalizedPolynomial_lemniscate p β hβ a ha hpow]
  have he : (fun z : ℂ => (a : ℂ) * z) ''
      (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
      (a : ℂ) • (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
    rfl
  rw [he, Measure.hausdorffMeasure_smul₀ zero_le_one (Complex.ofReal_ne_zero.mpr ha.ne')]
  simp only [NNReal.rpow_one, NNReal.smul_def, smul_eq_mul]
  congr 1
  apply NNReal.eq
  simp only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    Real.coe_toNNReal a ha.le]
def circleNormalizationScale (n : ℕ) (β : ℂ) : ℝ :=
  (1 - ‖β‖ ^ 2) ^ ((n : ℝ)⁻¹)
theorem circleNormalizationScale_spec (n : ℕ) (hn : 0 < n) (β : ℂ) (hβ : ‖β‖ < 1) :
    0 < circleNormalizationScale n β ∧
      circleNormalizationScale n β ^ n = 1 - ‖β‖ ^ 2 := by
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  exact ⟨Real.rpow_pos_of_pos ht _, Real.rpow_inv_natCast_pow ht.le hn.ne'⟩
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem source_flow_lemniscate_image (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    Φ β '' lemniscate (F 0) = (F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1) := by
  have hfib (v : ℂ) (hv : ‖v‖ = 1) :
      Φ β '' {z | (F 0).eval z = v} = {z | (F β).eval z = mobius β v} := by
    apply image_fiber_of_roots_map
    · rw [(hF 0 (mem_ball_self hR)).2]; omega
    · rw [(hF β hβ).2]; omega
    · exact mobius_source_fiber_roots n hn F R hR Φ hF hder hΦ0 hΦ hcomp hinj β hβ v
        (by simpa only [hv, mul_one] using hR1)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hv : ‖(F 0).eval z‖ = 1 := hz
    refine ⟨(F 0).eval z, by simpa only [mem_sphere, dist_zero_right] using hv, ?_⟩
    exact (hcomp z (by simpa only [hv, mul_one] using hR1) β hβ).symm
  · rintro ⟨v, hv, heq⟩
    have hv' : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hv
    have hw : w ∈ {z | (F β).eval z = mobius β v} := heq.symm
    rw [← hfib v hv'] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    refine ⟨z, ?_, rfl⟩
    change ‖(F 0).eval z‖ = 1
    rw [show (F 0).eval z = v from hz, hv']
theorem source_flow_length_formula (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
      ∫⁻ z in lemniscate (F 0), (‖deriv (Φ β) z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  rw [← source_flow_lemniscate_image n hn F R hR hR1 Φ hF hder hΦ0 hΦ hcomp hinj β hβ]
  have hdom (z : ℂ) (hz : z ∈ lemniscate (F 0)) : R * ‖(F 0).eval z‖ < 1 := by
    rw [show ‖(F 0).eval z‖ = 1 from hz, mul_one]
    exact hR1
  apply lemniscate_image_length (F 0) (by rw [(hF 0 (mem_ball_self hR)).2]; omega)
    (Φ β) (deriv (Φ β)) ((hinj β hβ).mono hdom)
  · intro z hz
    exact (hanalytic β hβ z (hdom z hz)).hasStrictDerivAt
  · intro z hz
    exact source_family_derivative_ne_zero n hn F R hR Φ hF hder hΦ0 hΦ hcomp
      hanalytic β z hβ (hdom z hz)
end EHP
end
section
open Complex Metric Set Filter
open scoped Topology
namespace EHP
theorem derivative_zero_of_normalized_re_max (f : ℂ → ℂ) (d : ℂ)
    (x R : ℝ) (hR : 0<R) (hd : HasDerivAt f d 0)
    (hmax : ∀ β:ℂ, ‖β‖<R →
      (1-‖β‖^2)^x*(f β).re≤(f 0).re) : d=0 := by
  have hscale : HasDerivAt (fun t:ℝ=>(1-t^2)^x) 0 0 := by
    have hh := ((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).rpow_const
      (p:=x) (Or.inl (by norm_num))
    simpa using hh
  have hdir (a:ℂ) (ha:‖a‖=1) : (d*a).re=0 := by
    have hd' : HasDerivAt (fun z:ℂ=>f (a*z)) (d*a) 0 := by
      have hdf : HasDerivAt f d (a*(0:ℂ)) := by simpa using hd
      simpa using! hdf.comp 0 ((hasDerivAt_id (0:ℂ)).const_mul a)
    have hdreal : HasDerivAt (fun t:ℝ=>(f (a*(t:ℂ))).re) (d*a).re 0 := by
      exact hd'.real_of_complex
    have H : HasDerivAt (fun t:ℝ=>(1-t^2)^x*(f (a*(t:ℂ))).re) (d*a).re 0 := by
      simpa using! hscale.mul hdreal
    have hm : IsLocalMax (fun t:ℝ=>(1-t^2)^x*(f (a*(t:ℂ))).re) 0 := by
      filter_upwards [ball_mem_nhds (0:ℝ) hR] with t ht
      have hn : ‖a*(t:ℂ)‖=|t| := by
        rw [norm_mul,ha,one_mul,Complex.norm_real,Real.norm_eq_abs]
      have hlt : ‖a*(t:ℂ)‖<R := by
        rw [hn]
        simpa only [mem_ball,Real.dist_eq,sub_zero] using ht
      have hh := hmax (a*(t:ℂ)) hlt
      simpa only [hn,sq_abs,ofReal_zero,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),
        sub_zero,Real.one_rpow,one_mul] using hh
    exact hm.hasDerivAt_eq_zero H
  apply Complex.ext
  · simpa using hdir 1 norm_one
  · have hh := hdir I norm_I
    simpa using hh
end EHP
end
section
open Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem spatial_derivative_integral_hasDerivAt
    (f g : ℂ → ℂ → ℂ) (U V K : Set ℂ) (μ : Measure ℂ)
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K⊆V)
    (hμ : μ K≠⊤)
    (hf : ∀ β∈U, AnalyticOnNhd ℂ (f β) V)
    (hg : ∀ β∈U, AnalyticOnNhd ℂ (g β) V)
    (hder : ∀ β∈U, ∀ z∈V, HasDerivAt (fun t=>f t z) (g β z) β)
    (hbound : ∀ β∈U, ∃ s∈𝓝 β, ∃ B:ℝ, ∀ t∈s, ∀ z∈V, ‖g t z‖≤B)
    (β : ℂ) (hβ : β∈U) :
    HasDerivAt (fun t=>∫ z in K, deriv (f t) z ∂μ)
      (∫ z in K, deriv (g β) z ∂μ) β := by
  obtain ⟨W,L,ρ,hρ,hW,hKW,hL,hLV,hbuffer⟩ :=
    exists_buffered_neighborhood K V hK hV hKV
  obtain ⟨s,hs,B,hB⟩ := hbound β hβ
  have hfc (t:ℂ) (ht:t∈U) : ContinuousOn (deriv (f t)) K :=
    ((hf t ht).deriv.continuousOn).mono hKV
  have hgc (t:ℂ) (ht:t∈U) : ContinuousOn (deriv (g t)) K :=
    ((hg t ht).deriv.continuousOn).mono hKV
  have hfi (t:ℂ) (ht:t∈U) : IntegrableOn (deriv (f t)) K μ :=
    (hfc t ht).integrableOn_of_subset_isCompact hK hK.measurableSet (Subset.refl _) hμ
  have hgi (t:ℂ) (ht:t∈U) : IntegrableOn (deriv (g t)) K μ :=
    (hgc t ht).integrableOn_of_subset_isCompact hK hK.measurableSet (Subset.refl _) hμ
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ.restrict K) (F:=fun t z=>deriv (f t) z)
    (F':=fun t z=>deriv (g t) z) (bound:=fun _=>B/ρ)
    (s:=s∩U) (inter_mem hs (hU.mem_nhds hβ)) ?_ (hfi β hβ)
    (hgi β hβ).aestronglyMeasurable ?_ (integrableOn_const hμ) ?_).2
  · filter_upwards [hU.mem_nhds hβ] with t ht
    exact (hfi t ht).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    intro t ht
    exact analytic_derivative_bound_on_buffer (g t) V (hg t ht.2) B ρ hρ
      (hB t ht.1) z
      ((closedBall_subset_closedBall (by linarith)).trans ((hbuffer z (hKW hz)).trans hLV))
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    intro t ht
    exact parameter_derivative_of_spatial_derivative f g U V hU hV hf hg hder hbound
      t z ht.2 (hKV hz)
end EHP
end
section
open Polynomial Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem source_jacobian_integral_hasDerivAt_zero
    (n : ℕ) (hn : 2≤n) (F : ℂ→ℂ[X]) (R:ℝ) (hR:0<R) (hR1:R<1)
    (Φ:ℂ→ℂ→ℂ)
    (hF : ∀ β∈ball (0:ℂ) R, (F β).Monic ∧ (F β).natDegree=n)
    (hder : ∀ j β, β∈ball (0:ℂ) R → HasDerivAt (fun t=>(F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R*‖(F 0).eval z‖<1 → Φ 0 z=z)
    (hΦ : ∀ z, R*‖(F 0).eval z‖<1 → ∀ β∈ball (0:ℂ) R,
      HasDerivAt (fun t=>Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R*‖(F 0).eval z‖<1 → ∀ β∈ball (0:ℂ) R,
      (F β).eval (Φ β z)=mobius β ((F 0).eval z))
    (han : ∀ β∈ball (0:ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R*‖(F 0).eval z‖<1}) :
    HasDerivAt (fun β=>∫ z in lemniscate (F 0), deriv (Φ β) z ∂(μH[1]:Measure ℂ))
      (∫ z in lemniscate (F 0), (deformationQuotient (F 0)).derivative.eval z
        ∂(μH[1]:Measure ℂ)) 0 := by
  let U := ball (0:ℂ) R
  let V := {z:ℂ | R*‖(F 0).eval z‖<1}
  let g := fun β z => (deformationQuotient (F β)).eval (Φ β z)
  have h0 : (0:ℂ)∈U := mem_ball_self hR
  have hV : IsOpen V := isOpen_lt
    (continuous_const.mul (F 0).continuous.norm) continuous_const
  have hn0 : 0<(F 0).natDegree := by rw [(hF 0 h0).2]; omega
  have hK := isCompact_lemniscate (F 0) hn0
  have hKV : lemniscate (F 0)⊆V := by
    intro z hz
    change R*‖(F 0).eval z‖<1
    rw [show ‖(F 0).eval z‖=1 from hz,mul_one]
    exact hR1
  have hg (β:ℂ) (hβ:β∈U) : AnalyticOnNhd ℂ (g β) V :=
    (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (deformationQuotient (F β))).comp
      (han β hβ) (mapsTo_univ _ _)
  have hcoeff : ContinuousOn (fun β=>Polynomial.toFn n (F β)) U := by
    intro β hβ
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hder j β hβ).continuousAt
  have hb (β:ℂ) (hβ:β∈U) :
      ∃ s∈𝓝 β, ∃ B:ℝ, ∀ t∈s, ∀ z∈V, ‖g t z‖≤B := by
    obtain ⟨r,hβr,hrR⟩ := exists_between (show ‖β‖<R by simpa [U] using hβ)
    obtain ⟨B,hB⟩ := source_velocity_uniform_bound n (by omega) F R r hrR Φ
      hF hcoeff hcomp
    refine ⟨ball (0:ℂ) r,isOpen_ball.mem_nhds (by simpa using hβr),B,?_⟩
    exact fun t ht z hz=>hB t (ball_subset_closedBall ht) z hz
  have hi := spatial_derivative_integral_hasDerivAt Φ g U V (lemniscate (F 0))
    (μH[1]:Measure ℂ) isOpen_ball hV hK hKV (length_lt_top (F 0) hn0).ne
    han hg (fun β hβ z hz=>hΦ z hz β hβ) hb 0 h0
  have he : (∫ z in lemniscate (F 0), deriv (g 0) z ∂(μH[1]:Measure ℂ)) =
      ∫ z in lemniscate (F 0), (deformationQuotient (F 0)).derivative.eval z
        ∂(μH[1]:Measure ℂ) := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    have heq : g 0 =ᶠ[𝓝 z] (deformationQuotient (F 0)).eval := by
      filter_upwards [hV.mem_nhds (hKV hz)] with w hw
      dsimp only [g]
      rw [hΦ0 w hw]
    exact heq.deriv_eq.trans ((deformationQuotient (F 0)).hasDerivAt z).deriv
  rw [he] at hi
  exact hi
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem exists_mobius_deformation (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ F : ℂ → ℂ[X], ∃ Φ : ℂ → ℂ → ℂ,
      F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      (∀ z, R * ‖p.eval z‖ < 1 → Φ 0 z = z) ∧
      (∀ z, R * ‖p.eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β) ∧
      (∀ z, R * ‖p.eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        (F β).eval (Φ β z) = mobius β (p.eval z)) ∧
      (∀ β ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ β) {z | R * ‖p.eval z‖ < 1}) ∧
      (∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖p.eval z‖ < 1}) ∧
      (∀ β ∈ ball (0 : ℂ) R, ∀ z, R * ‖p.eval z‖ < 1 → deriv (Φ β) z ≠ 0) ∧
      (∀ β ∈ ball (0 : ℂ) R,
        Φ β '' lemniscate p = (F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) ∧
      (∀ β ∈ ball (0 : ℂ) R,
        μH[1] ((F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
          ∫⁻ z in lemniscate p, (‖deriv (Φ β) z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) := by
  obtain ⟨F, hF0, hF, hder⟩ := exists_global_mobius_polynomial_flow n hn p hp hd hc hcv
  obtain ⟨Φ, hΦ0, hΦ, hcomp, han, hinj⟩ := exists_univalent_source_flow_on_ball
    n hn F hF hder (by simpa only [hF0]) R hR hR1
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩
  have hder' := fun j β hβ => hder j β (hsub hβ)
  refine ⟨F, Φ, hF0, hF, hder, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hF0] using hΦ0
  · simpa only [hF0] using hΦ
  · simpa only [hF0] using hcomp
  · simpa only [hF0] using han
  · simpa only [hF0] using hinj
  · intro β hβ z hz
    exact source_family_derivative_ne_zero n hn F R hR Φ hF' hder' hΦ0 hΦ hcomp
      han β z hβ (by simpa only [hF0] using hz)
  · intro β hβ
    simpa only [hF0] using source_flow_lemniscate_image n hn F R hR hR1 Φ hF' hder'
      hΦ0 hΦ hcomp hinj β hβ
  · intro β hβ
    simpa only [hF0] using source_flow_length_formula n hn F R hR hR1 Φ hF' hder'
      hΦ0 hΦ hcomp han hinj β hβ
end EHP
end
section
open Polynomial Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem maximizer_first_moment_zero (n:ℕ) (hn:2≤n) (p:ℂ[X]) (hp:p.Monic)
    (hd:p.natDegree=n) (hc:IsCentered p)
    (hm:∀ q:ℂ[X], q.Monic → q.natDegree=n → length q≤length p) :
    (∫ z in lemniscate p, (deformationQuotient p).derivative.eval z
      ∂(μH[1]:Measure ℂ))=0 := by
  have hn0 : 0<p.natDegree := by omega
  have hunit := critical_values_on_unit_circle_of_maximal n hn p hp hd hm
  have hcv (ζ:ℂ) (hζ:IsCriticalPoint p ζ) : ‖p.eval ζ‖=1 := hunit _ ⟨ζ,hζ,rfl⟩
  obtain ⟨F,Φ,hF0,hF,hder,hΦ0,hΦ,hcomp,han,hinj,hne,himage,hlen⟩ :=
    exists_mobius_deformation n hn p hp hd hc (fun ζ hζ=>(hcv ζ hζ).le)
      (1/2) (by norm_num) (by norm_num)
  have hsub : ball (0:ℂ) (1/2:ℝ)⊆ball 0 1 := ball_subset_ball (by norm_num)
  have hF' (β:ℂ) (hβ:β∈ball (0:ℂ) (1/2:ℝ)) :
      (F β).Monic ∧ (F β).natDegree=n := ⟨(hF β (hsub hβ)).1,(hF β (hsub hβ)).2.1⟩
  let f : ℂ→ℂ := fun β=>∫ z in lemniscate p, deriv (Φ β) z ∂(μH[1]:Measure ℂ)
  have hdf : HasDerivAt f
      (∫ z in lemniscate p, (deformationQuotient p).derivative.eval z
        ∂(μH[1]:Measure ℂ)) 0 := by
    have hh := source_jacobian_integral_hasDerivAt_zero n hn F (1/2)
      (by norm_num) (by norm_num) Φ hF' (fun j β hβ=>hder j β (hsub hβ))
      (by simpa only [hF0] using hΦ0) (by simpa only [hF0] using hΦ)
      (by simpa only [hF0] using hcomp) (by simpa only [hF0] using han)
    simpa only [hF0] using hh
  have hV : IsOpen {z:ℂ | (1/2:ℝ)*‖p.eval z‖<1} :=
    isOpen_lt (continuous_const.mul p.continuous.norm) continuous_const
  have hdom (z:ℂ) (hz:z∈lemniscate p) : (1/2:ℝ)*‖p.eval z‖<1 := by
    rw [show ‖p.eval z‖=1 from hz]
    norm_num
  have hJ0 (z:ℂ) (hz:z∈lemniscate p) : deriv (Φ 0) z=1 := by
    have he : Φ 0 =ᶠ[𝓝 z] id := by
      filter_upwards [hV.mem_nhds (hdom z hz)] with w hw
      exact hΦ0 w hw
    exact he.deriv_eq.trans (hasDerivAt_id z).deriv
  have hf0 : f 0=((length p).toReal:ℂ) := by
    dsimp only [f]
    rw [setIntegral_congr_fun (isClosed_lemniscate p).measurableSet hJ0]
    simp [length,Measure.real,Measure.restrict_apply_univ]
  apply derivative_zero_of_normalized_re_max f _ ((n:ℝ)⁻¹) (1/2)
    (by norm_num) hdf
  intro β hβ
  have hβR : β∈ball (0:ℂ) (1/2:ℝ) := by simpa using hβ
  have hβ1 : ‖β‖<1 := hβ.trans (by norm_num)
  let a := circleNormalizationScale n β
  have ha : 0<a := (circleNormalizationScale_spec n (by omega) β hβ1).1
  let q := circleNormalizedPolynomial (F β) β a
  have hq : q.Monic ∧ q.natDegree=n := by
    refine ⟨circleNormalizedPolynomial_monic (F β) (hF' β hβR).1
      (by rw [(hF' β hβR).2]; omega) β a ha.ne',?_⟩
    exact (circleNormalizedPolynomial_natDegree (F β) β a ha.ne').trans (hF' β hβR).2
  have hlenq : length q=ENNReal.ofReal a*
      ∫⁻ z in lemniscate p, (‖deriv (Φ β) z‖₊:ℝ≥0∞) ∂(μH[1]:Measure ℂ) := by
    rw [circleNormalizedPolynomial_length (F β) β hβ1 a ha
      (by rw [(hF' β hβR).2]; exact (circleNormalizationScale_spec n (by omega) β hβ1).2),
      hlen β hβR]
  have hmax := ENNReal.toReal_mono (length_lt_top p hn0).ne (hm q hq.1 hq.2)
  rw [hlenq,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le] at hmax
  have hint : (∫ z in lemniscate p, ‖deriv (Φ β) z‖ ∂(μH[1]:Measure ℂ))=
      (∫⁻ z in lemniscate p, (‖deriv (Φ β) z‖₊:ℝ≥0∞) ∂(μH[1]:Measure ℂ)).toReal := by
    simpa only [enorm_eq_nnnorm] using integral_norm_eq_lintegral_enorm
      ((measurable_deriv (Φ β)).aestronglyMeasurable :
        AEStronglyMeasurable (deriv (Φ β)) ((μH[1]:Measure ℂ).restrict (lemniscate p)))
  rw [←hint] at hmax
  have hre : (f β).re≤∫ z in lemniscate p, ‖deriv (Φ β) z‖ ∂(μH[1]:Measure ℂ) :=
    (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)
  have hh := (mul_le_mul_of_nonneg_left hre ha.le).trans hmax
  rw [hf0,ofReal_re]
  exact hh
end EHP
end

end

open Polynomial MeasureTheory in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro n hn p hp hd hc hmax
  have h := EHP.maximizer_first_moment_zero n hn p hp hd
    (by simpa only [EHP.IsCentered, hd] using hc) hmax
  show (∫ z in EHP.lemniscate p, (C (1 / 2 : ℂ) * (EHP.deformationQuotient p).derivative).eval z
    ∂(μH[1] : Measure ℂ)) = 0
  simp only [eval_mul, eval_C]
  rw [integral_const_mul, h, mul_zero]
