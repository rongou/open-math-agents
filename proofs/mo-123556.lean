import OMAStatements.S_mo_123556

open MeasureTheory ProbabilityTheory OMA.S_mo_123556
open scoped BigOperators

namespace OMA

private theorem barycenter_apply {d N : ℕ} (X : Sample d N) (w : Fin N → ℝ) :
    barycenter X w = ∑ i : Fin N, w i • X i.succ := by
  simp [barycenter, LinearMap.sum_apply]

private theorem vertex_mem_hull {d N : ℕ} (X : Sample d N) (i : Fin N) :
    X i.succ ∈ hull X := by
  classical
  refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
  simp [barycenter_apply, Pi.single_apply, ite_smul]

private theorem continuous_hullDist {d N : ℕ} (i : Fin N) (shift : Vec d) :
    Continuous (fun X : Sample d N ↦ hullDist X shift) := by
  let f (X : Sample d N) (w : Fin N → ℝ) :=
    dist (X 0 + shift) (∑ j : Fin N, w j • X j.succ)
  have hc : Continuous (Function.uncurry f) := by
    dsimp [f, Function.uncurry]
    fun_prop
  convert (isCompact_stdSimplex ℝ (Fin N)).continuous_sInf (f := f) hc using 1
  funext X
  have hh : (hull X).Nonempty := ⟨_, vertex_mem_hull X i⟩
  have he : f X '' stdSimplex ℝ (Fin N) = (dist (X 0 + shift) ·) '' hull X := by
    rw [hull, Set.image_image]
    simp only [f, barycenter_apply]
  rw [he, hullDist, (Metric.isGLB_infDist hh).csInf_eq (hh.image _)]

private theorem integrable_hullDist {d N : ℕ} (i : Fin N)
    (cov : Matrix (Fin d) (Fin d) ℝ) (shift : Vec d) :
    Integrable (fun X : Sample d N ↦ hullDist X shift) (joint N cov) := by
  have : IsProbabilityMeasure (joint N cov) := by
    unfold joint
    infer_instance
  have eval_integrable (j : Fin (N + 1)) :
      Integrable (fun X : Sample d N ↦ X j) (joint N cov) :=
    integrable_eval (μ := fun _ ↦ multivariateGaussian 0 cov) IsGaussian.integrable_id
  have hb : Integrable (fun X : Sample d N ↦ ‖X 0 + shift - X i.succ‖) (joint N cov) :=
    (((eval_integrable 0).add (integrable_const shift)).sub (eval_integrable i.succ)).norm
  refine hb.mono' (continuous_hullDist i shift).aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
  rw [hullDist, Real.norm_of_nonneg Metric.infDist_nonneg, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (vertex_mem_hull X i)

/-- The midpoint of two nearest hull points bounds the distance at the midpoint query. -/
private theorem hullDist_midpoint {d N : ℕ} (i : Fin N) (X : Sample d N) (s : Vec d) :
    hullDist X 0 ≤ (1 / 2 : ℝ) * (hullDist X s + hullDist X (-s)) := by
  have hk : IsCompact (hull X) :=
    (isCompact_stdSimplex ℝ (Fin N)).image (barycenter X).continuous_of_finiteDimensional
  have hn : (hull X).Nonempty := ⟨_, vertex_mem_hull X i⟩
  obtain ⟨y, hy, dy⟩ := hk.exists_infDist_eq_dist hn (X 0 + s)
  obtain ⟨z, hz, dz⟩ := hk.exists_infDist_eq_dist hn (X 0 + -s)
  have hc : Convex ℝ (hull X) := (convex_stdSimplex ℝ (Fin N)).linear_image (barycenter X)
  have hm : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z ∈ hull X :=
    hc hy hz (by norm_num) (by norm_num) (by norm_num)
  simp only [hullDist, add_zero, dy, dz, dist_eq_norm]
  calc
    Metric.infDist (X 0) (hull X) ≤ ‖X 0 - ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z)‖ :=
      Metric.infDist_le_dist_of_mem hm |>.trans_eq (dist_eq_norm _ _)
    _ = ‖(1 / 2 : ℝ) • ((X 0 + s - y) + (X 0 + -s - z))‖ := by
      congr 1
      module
    _ ≤ (1 / 2 : ℝ) * (‖X 0 + s - y‖ + ‖X 0 + -s - z‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      gcongr
      exact norm_add_le _ _

private theorem gaussian_neg {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    MeasurePreserving (fun x : Vec d ↦ -x) (multivariateGaussian 0 cov)
      (multivariateGaussian 0 cov) := by
  refine ⟨by fun_prop, ?_⟩
  have hneg : Measurable (fun x : Vec d ↦ -x) := by fun_prop
  have : IsProbabilityMeasure ((multivariateGaussian (0 : Vec d) cov).map (fun x ↦ -x)) :=
    Measure.isProbabilityMeasure_map hneg.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [show (fun x : Vec d ↦ -x) = ((-1 : ℝ) • ·) by simp, charFun_map_smul]
  simp [IsGaussian.charFun_eq']

private theorem hullDist_neg {d N : ℕ} (X : Sample d N) (s : Vec d) :
    hullDist (fun j ↦ -X j) s = hullDist X (-s) := by
  have hh : hull (fun j ↦ -X j) = (fun y ↦ -y) '' hull X := by
    simp [hull, Set.image_image, barycenter_apply, smul_neg, Finset.sum_neg_distrib]
  rw [hullDist, hh, ← show -(X 0 + -s) = -X 0 + s by simp [add_comm],
    Metric.infDist_image isometry_neg]
  rfl

private theorem integral_hullDist_neg {d N : ℕ} (i : Fin N)
    (cov : Matrix (Fin d) (Fin d) ℝ) (s : Vec d) :
    (∫ X, hullDist X (-s) ∂(joint N cov)) = ∫ X, hullDist X s ∂(joint N cov) := by
  have hp : MeasurePreserving (fun (X : Sample d N) j ↦ -X j) (joint N cov) (joint N cov) :=
    measurePreserving_pi _ _ (fun _ ↦ gaussian_neg cov)
  have hm := integral_map hp.aemeasurable
    (continuous_hullDist (d := d) i s).aestronglyMeasurable
  rw [hp.map_eq] at hm
  simpa only [hullDist_neg] using hm.symm

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_123556.main := by
  intro d N _ hN cov _ s
  let i : Fin N := ⟨0, hN⟩
  have h0 := integrable_hullDist i cov 0
  have hs := integrable_hullDist i cov s
  have hn := integrable_hullDist i cov (-s)
  refine ⟨h0, hs, ?_⟩
  calc
    (∫ X, hullDist X 0 ∂(joint N cov)) ≤
        ∫ X, (1 / 2 : ℝ) * (hullDist X s + hullDist X (-s)) ∂(joint N cov) :=
      integral_mono h0 ((hs.add hn).const_mul _) (fun X ↦ hullDist_midpoint i X s)
    _ = ∫ X, hullDist X s ∂(joint N cov) := by
      rw [integral_const_mul, integral_add hs hn, integral_hullDist_neg i cov s]
      ring
