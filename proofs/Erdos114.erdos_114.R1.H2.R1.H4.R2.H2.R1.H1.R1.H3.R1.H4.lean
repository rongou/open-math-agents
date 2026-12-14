import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1
import Mathlib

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
section SqGeomBackport
open Filter
theorem hasSum_sq_mul_geometric_of_norm_lt_one {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ ↦ (n:ℝ) ^ 2 * r ^ n) (r * (1 + r) / (1 - r) ^ 3) := by
  have hs : Summable (fun n : ℕ ↦ (n:ℝ) ^ 2 * r ^ n) := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h0 := hasSum_geometric_of_norm_lt_one hr
  have hr1 : r < 1 := (le_abs_self r).trans_lt (by simpa [Real.norm_eq_abs] using hr)
  have hne : (1 - r) ≠ 0 := by linarith
  set S := ∑' n : ℕ, (n:ℝ)^2 * r^n
  have hS := hs.hasSum
  have hshift : HasSum (fun n : ℕ ↦ ((n:ℝ)+1)^2 * r^(n+1)) S := by
    have := (hasSum_nat_add_iff' 1).mpr hS
    simpa using this
  have hcomb : HasSum (fun n : ℕ ↦ ((n:ℝ)+1)^2 * r^(n+1)) (r * (S + 2 * (r / (1-r)^2) + (1-r)⁻¹)) := by
    have := ((hS.add (h1.mul_left 2)).add h0).mul_left r
    convert this using 1
    all_goals try with_reducible_and_instances rfl
    funext n; ring
  have heq := hshift.unique hcomb
  have hS' : S = r*(1+r)/(1-r)^3 := by
    rw [eq_div_iff (pow_ne_zero 3 hne)]
    have e2 : r * (S + 2 * (r / (1-r)^2) + (1-r)⁻¹) * (1-r)^2 = r * S * (1-r)^2 + 2*r^2 + r*(1-r) := by
      field_simp
    have : S * (1-r)^2 = r * S * (1-r)^2 + 2*r^2 + r*(1-r) := by rw [← e2, ← heq]
    linear_combination this
  rw [← hS']; exact hS
end SqGeomBackport
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def realBetaIntegral (s t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (t - 1)
theorem beta_kernel_ofReal (s t x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1) =
      ((x ^ (s - 1) * (1 - x) ^ (t - 1) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.1,
    ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_mul]
theorem realBetaIntegral_convergent (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    IntervalIntegrable (fun x : ℝ => x ^ (s - 1) * (1 - x) ^ (t - 1)) volume 0 1 := by
  have H := Complex.betaIntegral_convergent (u := (s : ℂ)) (v := (t : ℂ)) hs ht
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  apply H.1.re.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [beta_kernel_ofReal s t x ⟨hx.1.le, hx.2⟩]
  rfl
theorem realBetaIntegral_complex (s t : ℝ) :
    Complex.betaIntegral (s : ℂ) (t : ℂ) = (realBetaIntegral s t : ℂ) := by
  rw [realBetaIntegral, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  exact intervalIntegral.integral_congr fun x hx =>
    beta_kernel_ofReal s t x (by simpa only [uIcc_of_le zero_le_one] using hx)
theorem realBetaIntegral_eq_gamma (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    realBetaIntegral s t = Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) := by
  apply Complex.ofReal_injective
  rw [← realBetaIntegral_complex, Complex.betaIntegral_eq_Gamma_mul_div _ _ hs ht]
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.Gamma_ofReal]
theorem realBetaIntegral_pos (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    0 < realBetaIntegral s t := by
  rw [realBetaIntegral_eq_gamma s t hs ht]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))
    (Real.Gamma_pos_of_pos (add_pos hs ht))
theorem choose_shift_eq_pochhammer (a : ℝ) (k : ℕ) :
    Ring.choose (a + k - 1) k = (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) := by
  rw [← Ring.multichoose_eq]
  apply (eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0)).mpr
  have H := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a k
  simpa only [nsmul_eq_mul, ascPochhammer_smeval_cast, ascPochhammer_smeval_eq_eval, mul_comm] using H
theorem hasSum_pochhammer_rpow (a u : ℝ) (hu : |u| < 1) :
    HasSum (fun k : ℕ => (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) * u ^ k)
      (1 / (1 - u) ^ a) := by
  have H := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum
    (show u ∈ Metric.eball (0 : ℝ) 1 from by simpa [enorm_eq_nnnorm] using! hu)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    choose_shift_eq_pochhammer, zero_add] using H
end EHP
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def pochhammerCoefficient (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / (k.factorial : ℝ)
theorem pochhammerCoefficient_pos (a : ℝ) (ha : 0 < a) (k : ℕ) :
    0 < pochhammerCoefficient a k :=
  div_pos (ascPochhammer_pos k a ha) (by positivity)
end EHP
end
section
open MvPolynomial
open scoped BigOperators
namespace EHP
theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
        MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simpa only [map_mul, eval_X, hsum] using! HasDerivAt.mul hP (hf j)
def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P
theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (pderiv 1 P) (t z) (y z) * y') z := by
  have H := mvPolynomial_curve_hasDerivAt P (fun w => ![t w, y w]) ![t', y'] z
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bivariateEval] using H
theorem bivariateEval_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : MvPolynomial (Fin 2) ℂ) (t y : E → ℂ) (z : E)
    (ht : AnalyticAt ℂ t z) (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (fun w => bivariateEval P (t w) (y w)) z := by
  apply AnalyticAt.aeval_mvPolynomial
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption
theorem bivariateEval_continuous (P : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun x : ℂ × ℂ => bivariateEval P x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (bivariateEval_analyticAt P Prod.fst Prod.snd x
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)).continuousAt
end EHP
end
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
def model (n : ℕ) : ℂ[X] := X ^ n - 1
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
end EHP
end
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}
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
open Polynomial Filter
open scoped Topology
namespace EHP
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
theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff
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
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem monic_sub_C_of_positive_degree (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
  hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem norm_le_of_monic_eval_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ R : ℝ) (hC : 0 ≤ C₀) (hR : 0 ≤ R)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ R) :
    ‖z‖ ≤ C₀ + R + 1 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + R, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + R
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_sub, coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le (fun j hj => hcoeff j (Finset.mem_range.mp hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  exact_mod_cast H
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
def homogenizedPolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
    MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j
theorem homogenizedPolynomial_eval (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y = (p.scaleRoots t).eval y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaleRoots, eval_finsetSum, eval_monomial]
theorem homogenizedPolynomial_eval_zero (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
    bivariateEval (homogenizedPolynomial p) 0 y = y ^ p.natDegree := by
  rw [homogenizedPolynomial_eval, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X]
theorem homogenizedPolynomial_partial_y (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y =
      (p.scaleRoots t).derivative.eval y := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
  simp only [homogenizedPolynomial_eval, mul_zero, mul_one, zero_add] at H
  exact H.unique ((p.scaleRoots t).hasDerivAt y)
theorem homogenizedPolynomial_eval_nonzero (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    bivariateEval (homogenizedPolynomial p) t y = t ^ p.natDegree * p.eval (y / t) := by
  rw [homogenizedPolynomial_eval]
  have he : t * (y / t) = y := by field_simp
  conv_lhs => rw [← he, scaleRoots_eval_mul]
theorem scaleRoots_derivative_eval_mul (p : ℂ[X]) (t y : ℂ) :
    (p.scaleRoots t).derivative.eval (t * y) * t =
      t ^ p.natDegree * p.derivative.eval y := by
  have H₁ := ((p.scaleRoots t).hasDerivAt (t * y)).comp y ((hasDerivAt_id y).const_mul t)
  have H₂ := (p.hasDerivAt y).const_mul (t ^ p.natDegree)
  simp only [mul_one, Function.comp_def] at H₁
  have he : (fun y => (p.scaleRoots t).eval (t * y)) =
      (fun y => t ^ p.natDegree * p.eval y) := funext (fun y => scaleRoots_eval_mul p y t)
  rw [he] at H₁
  exact H₁.unique H₂
theorem homogenizedPolynomial_partial_ne_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (t y : ℂ) (ht : ‖t‖ < 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y ≠ 0 := by
  rw [homogenizedPolynomial_partial_y]
  by_cases ht0 : t = 0
  · subst t
    rw [homogenizedPolynomial_eval_zero p hp] at hy
    have hy0 : y ≠ 0 := by intro he; rw [he, zero_pow hn.ne'] at hy; exact zero_ne_one hy
    rw [scaleRoots_zero, hp.leadingCoeff, one_smul, derivative_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hy0)
  · intro hzero
    have he : t * (y / t) = y := by field_simp
    have H := scaleRoots_derivative_eval_mul p t (y / t)
    rw [he, hzero, zero_mul] at H
    have hd : p.derivative.eval (y / t) = 0 :=
      (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht0)
    have hv := hcv (y / t) hd
    rw [homogenizedPolynomial_eval_nonzero p t y ht0] at hy
    have hnorm := congrArg norm hy
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow : ‖t‖ ^ p.natDegree < 1 := pow_lt_one₀ (norm_nonneg t) ht hn.ne'
    have Hle := mul_le_mul_of_nonneg_left hv (pow_nonneg (norm_nonneg t) p.natDegree)
    rw [mul_one, hnorm] at Hle
    exact (not_lt_of_ge Hle) hpow
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
theorem homogenized_root_norm_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    ‖y‖ ≤ ‖Polynomial.toFn p.natDegree p‖ + 2 := by
  have H := norm_le_of_monic_eval_le (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    ‖Polynomial.toFn p.natDegree p‖ 1 (norm_nonneg _) zero_le_one
    (fun j hj => ?_) y (by rw [← homogenizedPolynomial_eval, hy, norm_one])
  · linarith
  · rw [coeff_scaleRoots, norm_mul, norm_pow]
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg t) ht)).trans
    exact norm_le_pi_norm (Polynomial.toFn p.natDegree p)
      ⟨j, by simpa only [natDegree_scaleRoots] using hj⟩
theorem homogenized_implicit_bounds (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t y : ℂ, ‖t‖ ≤ R →
      bivariateEval (homogenizedPolynomial p) t y = 1 →
      ‖y‖ ≤ B ∧
      ‖(bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y)⁻¹‖ ≤ B := by
  let S : Set (ℂ × ℂ) := {x | ‖x.1‖ ≤ R ∧ bivariateEval (homogenizedPolynomial p) x.1 x.2 = 1}
  let C₀ : ℝ := ‖Polynomial.toFn p.natDegree p‖ + 2
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_eq (bivariateEval_continuous (homogenizedPolynomial p)) continuous_const)
  have hS : IsCompact S :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) C₀)).of_isClosed_subset
      hSclosed (by
        intro x hx
        exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.1,
          by simpa only [mem_closedBall, dist_zero_right, C₀] using
            homogenized_root_norm_le p hp hn x.1 x.2 (hx.1.trans hR1.le) hx.2⟩)
  have hne (x : ℂ × ℂ) (hx : x ∈ S) :
      bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2 ≠ 0 :=
    homogenizedPolynomial_partial_ne_zero p hp hn hcv x.1 x.2 (hx.1.trans_lt hR1) hx.2
  have hc : ContinuousOn (fun x : ℂ × ℂ =>
      (bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2)⁻¹) S :=
    (bivariateEval_continuous _).continuousOn.inv₀ hne
  obtain ⟨B, hB, hbound⟩ := (hS.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨max C₀ B, hB.le.trans (le_max_right _ _), ?_⟩
  intro t y ht hy
  refine ⟨(homogenized_root_norm_le p hp hn t y (ht.trans hR1.le) hy).trans
    (le_max_left _ _), ?_⟩
  exact (hbound _ ⟨(t, y), ⟨ht, hy⟩, rfl⟩).trans (le_max_right _ _)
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
  all_goals try with_reducible_and_instances rfl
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
open MvPolynomial Metric Set
open scoped Topology
namespace EHP
def implicitPolynomialVectorField (P : MvPolynomial (Fin 2) ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let A := bivariateEval (pderiv 0 P) (x 0) (x 1)
  let B₀ := bivariateEval (pderiv 0 (pderiv 1 P)) (x 0) (x 1)
  let B₁ := bivariateEval (pderiv 1 (pderiv 1 P)) (x 0) (x 1)
  ![1, -A * x 2, -(x 2)^2 * (B₀ + B₁ * (-A * x 2))]
theorem implicitPolynomialVectorField_analytic (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (implicitPolynomialVectorField P) univ := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  have ht := (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hy := (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hq := (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hA := bivariateEval_analyticAt (pderiv 0 P) (fun x : Fin 3 → ℂ => x 0)
    (fun x => x 1) x ht hy
  have hB₀ := bivariateEval_analyticAt (pderiv 0 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  have hB₁ := bivariateEval_analyticAt (pderiv 1 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  fin_cases i
  · exact analyticAt_const
  · exact hA.neg.mul hq
  · exact (hq.pow 2).neg.mul (hB₀.add (hB₁.mul (hA.neg.mul hq)))
theorem implicitPolynomialFlow_invariants (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (f : ℂ → Fin 3 → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf0 : f 0 = ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹])
    (hf : ∀ z ∈ U, HasDerivAt f (implicitPolynomialVectorField P (f z)) z) :
    ∀ z ∈ U, f z 0 = z ∧ bivariateEval P z (f z 1) = bivariateEval P 0 a ∧
      f z 2 * bivariateEval (pderiv 1 P) z (f z 1) = 1 := by
  have hcoord (i : Fin 3) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun t => f t i) (implicitPolynomialVectorField P (f z) i) z :=
    (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z (hf z hz)
  have ht (z : ℂ) (hz : z ∈ U) : f z 0 = z := by
    have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt (fun t => f t 0 - t) 0 w := by
      simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, sub_self] using!
        (hcoord 0 w hw).sub (hasDerivAt_id w)
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, sub_zero, sub_eq_zero] using H
  let Q := pderiv 1 P
  let W : ℂ → ℂ := fun z => bivariateEval (pderiv 0 Q) (f z 0) (f z 1) +
    bivariateEval (pderiv 1 Q) (f z 0) (f z 1) *
      (-bivariateEval (pderiv 0 P) (f z 0) (f z 1) * f z 2)
  have hQ (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval Q (f z 0) (f z 1)) (W z) z := by
    simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, W, Q] using
      bivariateEval_hasDerivAt Q (fun z => f z 0) (fun z => f z 1) _ _ z
        (hcoord 0 z hz) (hcoord 1 z hz)
  have hprod (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
        ((-f z 2 * W z) * (f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)) z := by
    convert! ((hcoord 2 z hz).mul (hQ z hz)).sub_const 1 using 1
    simp [implicitPolynomialVectorField, W, Q]
    ring
  have ha (i : Fin 3) : AnalyticAt ℂ (fun z => f z i) 0 :=
    ((show DifferentiableOn ℂ (fun z => f z i) U from
      fun z hz => (hcoord i z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU) 0 h0
  have hWa : AnalyticAt ℂ W 0 :=
    (bivariateEval_analyticAt (pderiv 0 Q) _ _ _ (ha 0) (ha 1)).add
      ((bivariateEval_analyticAt (pderiv 1 Q) _ _ _ (ha 0) (ha 1)).mul
        ((bivariateEval_analyticAt (pderiv 0 P) _ _ _ (ha 0) (ha 1)).neg.mul (ha 2)))
  have hzero := holomorphic_linear_ode_zero (fun z => -f z 2 * W z)
    (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
    U hU hUc h0 ((ha 2).neg.mul hWa) hprod
    (by simp [hf0, Q, hpartial])
  have hmul (z : ℂ) (hz : z ∈ U) :
      f z 2 * bivariateEval Q (f z 0) (f z 1) = 1 := sub_eq_zero.mp (hzero z hz)
  have hPder (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval P (f z 0) (f z 1)) 0 z := by
    convert bivariateEval_hasDerivAt P (fun z => f z 0) (fun z => f z 1) _ _ z
      (hcoord 0 z hz) (hcoord 1 z hz) using 1
    simp only [implicitPolynomialVectorField, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    have H := hmul z hz
    dsimp only [Q] at H
    linear_combination bivariateEval (pderiv 0 P) (f z 0) (f z 1) * H
  intro z hz
  refine ⟨ht z hz, ?_, ?_⟩
  · have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hPder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hPder w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, Matrix.cons_val_one, ht z hz] using H
  · simpa only [Q, ht z hz] using hmul z hz
theorem exists_polynomial_implicit_function_on_disk (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t y : ℂ, ‖t‖ ≤ R → bivariateEval P t y = bivariateEval P 0 a →
        ‖y‖ ≤ B ∧ ‖(bivariateEval (pderiv 1 P) t y)⁻¹‖ ≤ B) :
    ∃ g : ℂ → ℂ, g 0 = a ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval P t (g t) = bivariateEval P 0 a ∧
        bivariateEval (pderiv 1 P) t (g t) ≠ 0 := by
  let init : Fin 3 → ℂ := ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹]
  obtain ⟨f, hf0, hf⟩ := exists_holomorphic_ode_on_unitDisk_of_bound
    (implicitPolynomialVectorField P) (implicitPolynomialVectorField_analytic P) init (by
      intro R hR hR1
      obtain ⟨B, hB, hBbound⟩ := hbound R hR hR1
      refine ⟨max 1 B, ?_⟩
      intro r hr hrR f hf0 hf z hz
      have hinv := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) r)
        isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf0 hf z hz
      have hzR : ‖z‖ ≤ R := (show ‖z‖ < r by simpa only [mem_ball, dist_zero_right] using hz).le.trans hrR
      obtain ⟨hy, hq⟩ := hBbound z (f z 1) hzR hinv.2.1
      have hqeq : f z 2 = (bivariateEval (pderiv 1 P) z (f z 1))⁻¹ := by
        have hne : bivariateEval (pderiv 1 P) z (f z 1) ≠ 0 := by
          intro he; rw [he, mul_zero] at hinv; exact zero_ne_one hinv.2.2
        apply (mul_eq_one_iff_eq_inv₀ hne).mp
        exact hinv.2.2
      apply (pi_norm_le_iff_of_nonneg (le_max_left 1 B |>.trans' zero_le_one)).mpr
      intro i
      fin_cases i
      · change ‖f z 0‖ ≤ max 1 B
        rw [hinv.1]
        exact (hzR.trans hR1.le).trans (le_max_left _ _)
      · exact hy.trans (le_max_right _ _)
      · change ‖f z 2‖ ≤ max 1 B
        rw [hqeq]
        exact hq.trans (le_max_right _ _))
  have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  refine ⟨fun t => f t 1, ?_, ?_, ?_⟩
  · simp [hf0, init]
  · exact (show DifferentiableOn ℂ (fun t => f t 1) (ball (0 : ℂ) 1) from
      fun t ht => (hd t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  · intro t ht
    have H := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hf0 hf t ht
    refine ⟨H.2.1, ?_⟩
    intro he
    have heq := H.2.2
    rw [he, mul_zero] at heq
    exact zero_ne_one heq
end EHP
end
section
open MvPolynomial Metric Set Filter
open scoped Topology
namespace EHP
def implicitRootState (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  ![z, g z, (bivariateEval (pderiv 1 P) z (g z))⁻¹]
theorem implicit_root_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt g (-bivariateEval (pderiv 0 P) z (g z) *
      (bivariateEval (pderiv 1 P) z (g z))⁻¹) z := by
  have hd := bivariateEval_hasDerivAt P (fun t => t) g 1 (deriv g z) z
    (hasDerivAt_id z) hg.differentiableAt.hasDerivAt
  have hz := (hasDerivAt_const z b).congr_of_eventuallyEq heq
  have H := hd.unique hz
  simp only [mul_one] at H
  have hder : deriv g z = -bivariateEval (pderiv 0 P) z (g z) *
      (bivariateEval (pderiv 1 P) z (g z))⁻¹ := by
    apply (mul_right_cancel₀ hne)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    linear_combination H
  rw [← hder]
  exact hg.differentiableAt.hasDerivAt
theorem implicitRootState_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt (implicitRootState P g)
      (implicitPolynomialVectorField P (implicitRootState P g z)) z := by
  have hd := implicit_root_hasDerivAt P g b z hg heq hne
  have hQ := bivariateEval_hasDerivAt (pderiv 1 P) (fun t => t) g 1 _ z
    (hasDerivAt_id z) hd
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [implicitRootState, implicitPolynomialVectorField] using! hasDerivAt_id z
  · simpa [implicitRootState, implicitPolynomialVectorField] using hd
  · convert! hQ.inv hne using 1
    simp [implicitRootState, implicitPolynomialVectorField, mul_one, inv_pow, div_eq_mul_inv]
    ring
theorem polynomial_implicit_root_unique (P : MvPolynomial (Fin 2) ℂ)
    (g h : ℂ → ℂ) (b : ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hg : AnalyticOnNhd ℂ g U) (hh : AnalyticOnNhd ℂ h U)
    (hgP : ∀ z ∈ U, bivariateEval P z (g z) = b)
    (hhP : ∀ z ∈ U, bivariateEval P z (h z) = b)
    (hgQ : ∀ z ∈ U, bivariateEval (pderiv 1 P) z (g z) ≠ 0)
    (hhQ : ∀ z ∈ U, bivariateEval (pderiv 1 P) z (h z) ≠ 0)
    (c : ℂ) (hc : c ∈ U) (hgh : g c = h c) : EqOn g h U := by
  have H := holomorphic_ode_unique_at (implicitPolynomialVectorField P)
    (implicitPolynomialVectorField_analytic P) (implicitRootState P g) (implicitRootState P h)
    U hU hUc c hc
    (fun z hz => implicitRootState_hasDerivAt P g b z (hg z hz)
      (Filter.mem_of_superset (hU.mem_nhds hz) hgP) (hgQ z hz))
    (fun z hz => implicitRootState_hasDerivAt P h b z (hh z hz)
      (Filter.mem_of_superset (hU.mem_nhds hz) hhP) (hhQ z hz))
    (by simp only [implicitRootState, hgh])
  intro z hz
  exact congrArg (fun x : Fin 3 → ℂ => x 1) (H hz)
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
open Polynomial Filter
open scoped Topology
namespace EHP
def reciprocalCoordinate (p : ℂ[X]) (t : ℂ) : ℂ :=
  t / (p.reverse.eval t) ^ ((p.natDegree : ℂ)⁻¹)
theorem reverse_eval_zero (p : ℂ[X]) (hp : p.Monic) : p.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]
theorem reciprocalCoordinate_zero (p : ℂ[X]) : reciprocalCoordinate p 0 = 0 := by
  simp [reciprocalCoordinate]
theorem reciprocalCoordinate_hasStrictDerivAt (p : ℂ[X]) (hp : p.Monic) :
    HasStrictDerivAt (reciprocalCoordinate p) 1 0 := by
  have hroot := (p.reverse.hasStrictDerivAt 0).cpow_const
    (c := (p.natDegree : ℂ)⁻¹) (by simp [reverse_eval_zero p hp, Complex.slitPlane])
  simpa [reciprocalCoordinate, reverse_eval_zero p hp] using!
    (hasStrictDerivAt_id (0 : ℂ)).div hroot (by simp [reverse_eval_zero p hp])
theorem reciprocalCoordinate_analyticAt (p : ℂ[X]) (hp : p.Monic) :
    AnalyticAt ℂ (reciprocalCoordinate p) 0 := by
  have hpoly : AnalyticAt ℂ p.reverse.eval 0 :=
    AnalyticOnNhd.eval_polynomial p.reverse 0 (Set.mem_univ _)
  exact analyticAt_id.div
    (hpoly.cpow analyticAt_const (by simp [reverse_eval_zero p hp, Complex.slitPlane]))
    (by simp [reverse_eval_zero p hp])
theorem reverse_eval_inverse (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) :
    p.reverse.eval t * t⁻¹ ^ p.natDegree = p.eval t⁻¹ := by
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  simpa using p.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹
theorem reciprocalCoordinate_power (p : ℂ[X]) (hn : 0 < p.natDegree)
    (t : ℂ) (ht : t ≠ 0) :
    p.eval t⁻¹ = (reciprocalCoordinate p t)⁻¹ ^ p.natDegree := by
  rw [reciprocalCoordinate, inv_div, div_pow,
    Complex.cpow_nat_inv_pow _ hn.ne', ← reverse_eval_inverse p t ht]
  rw [div_eq_mul_inv, inv_pow]
theorem exists_inverse_reciprocalCoordinate (p : ℂ[X]) (hp : p.Monic) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ HasStrictDerivAt g 1 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), reciprocalCoordinate p (g t) = t) ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), g (reciprocalCoordinate p t) = t) := by
  have ha := reciprocalCoordinate_analyticAt p hp
  have hd := reciprocalCoordinate_hasStrictDerivAt p hp
  have hdval : deriv (reciprocalCoordinate p) 0 = 1 := hd.hasDerivAt.deriv
  have hdn : deriv (reciprocalCoordinate p) 0 ≠ 0 := by rw [hdval]; exact one_ne_zero
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hdn
  have hg0 : g (reciprocalCoordinate p 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hga : AnalyticAt ℂ g 0 := by
    simpa [reciprocalCoordinate_zero] using ha.analyticAt_localInverse hdn
  have hgd : HasStrictDerivAt g 1 0 := by
    simpa [hdval, reciprocalCoordinate_zero] using ha.hasStrictDerivAt.to_localInverse hdn
  refine ⟨g, hga, ?_, hgd, ?_, ?_⟩
  · simpa [reciprocalCoordinate_zero] using hg0
  · simpa [reciprocalCoordinate_zero] using ha.hasStrictDerivAt.eventually_right_inverse hdn
  · exact ha.hasStrictDerivAt.eventually_left_inverse hdn
theorem exists_inverse_multiplier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 1 ∧
      HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ * B t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨g, hga, hg0, hgd, hright, hleft⟩ := exists_inverse_reciprocalCoordinate p hp
  let r : ℂ → ℂ := fun t => (p.reverse.eval (g t)) ^ ((p.natDegree : ℂ)⁻¹)
  let B : ℂ → ℂ := fun t => (r t)⁻¹
  have hr0 : r 0 = 1 := by simp [r, hg0, reverse_eval_zero p hp]
  have hqa : AnalyticAt ℂ (fun t => p.reverse.eval (g t)) 0 :=
    (AnalyticOnNhd.eval_polynomial p.reverse (g 0) (Set.mem_univ _)).comp hga
  have hra : AnalyticAt ℂ r 0 := hqa.cpow analyticAt_const
    (by simp [hg0, reverse_eval_zero p hp, Complex.slitPlane])
  have hba : AnalyticAt ℂ B 0 := hra.inv (by rw [hr0]; exact one_ne_zero)
  have hqderiv : p.reverse.derivative.eval 0 = p.nextCoeff := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [coeff_one_reverse]
  have hrderiv : HasStrictDerivAt r (p.nextCoeff / p.natDegree) 0 := by
    have h := ((p.reverse.hasStrictDerivAt (g 0)).comp 0 hgd).cpow_const
      (c := (p.natDegree : ℂ)⁻¹)
      (by simp [hg0, reverse_eval_zero p hp, Complex.slitPlane])
    simpa [r, hg0, reverse_eval_zero p hp, hqderiv, div_eq_mul_inv, mul_comm] using! h
  have hbderiv : HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 := by
    simpa [B, hr0, Pi.div_apply, one_div] using!
      (hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div hrderiv
        (by rw [hr0]; exact one_ne_zero)
  refine ⟨B, hba, by simp [B, hr0], hbderiv, ?_⟩
  have hrnonzero : ∀ᶠ t in 𝓝 (0 : ℂ), r t ≠ 0 :=
    hra.continuousAt.eventually_ne (by rw [hr0]; exact one_ne_zero)
  filter_upwards [hright, hrnonzero] with t ht hr ht0
  have hg : g t ≠ 0 := by
    intro hgz
    rw [hgz, reciprocalCoordinate_zero] at ht
    exact ht0 ht.symm
  have hgt : g t / r t = t := ht
  have hgt' : t⁻¹ * B t = (g t)⁻¹ := by
    dsimp [B]
    calc
      t⁻¹ * (r t)⁻¹ = (g t / r t)⁻¹ * (r t)⁻¹ := congrArg (fun z : ℂ => z⁻¹ * (r t)⁻¹) hgt.symm
      _ = (g t)⁻¹ := by rw [inv_div]; field_simp
  rw [hgt', reciprocalCoordinate_power p hn (g t) hg, ht]
theorem exists_centered_inverse_remainder (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ + t * A t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨B, hBa, hB0, hBd, hpower⟩ := exists_inverse_multiplier p hp hn
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos hn]
    exact hcenter
  have hBderiv : deriv B 0 = 0 := by
    rw [hBd.hasDerivAt.deriv, hnext]
    simp
  obtain ⟨A, hAa, hA⟩ := hBa.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨A, hAa, ?_⟩
  filter_upwards [hpower, hA] with t ht hBt ht0
  have hexp : B t = 1 + t ^ 2 * A t := by
    simpa [Finset.sum_range_succ, iteratedDeriv_one, hB0, hBderiv] using hBt
  have harg : t⁻¹ * B t = t⁻¹ + t * A t := by
    rw [hexp]
    field_simp
  rw [← harg]
  exact ht ht0
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
theorem exists_exterior_multiplier_on_unitDisk (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval (homogenizedPolynomial p) t (g t) = 1 ∧
        bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t (g t) ≠ 0 := by
  have hinit : bivariateEval (homogenizedPolynomial p) 0 1 = 1 := by
    rw [homogenizedPolynomial_eval_zero p hp, one_pow]
  have hpartial := homogenizedPolynomial_partial_ne_zero p hp hn hcv 0 1
    (by norm_num) hinit
  obtain ⟨g, hg0, hga, hg⟩ := exists_polynomial_implicit_function_on_disk
    (homogenizedPolynomial p) 1 hpartial (by
      intro R hR hR1
      simpa only [hinit] using homogenized_implicit_bounds p hp hn hcv R hR hR1)
  exact ⟨g, hg0, hga, by simpa only [hinit] using hg⟩
theorem homogenizedPolynomial_homogeneous (p : ℂ[X]) (s t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) (s * t) (s * y) =
      s ^ p.natDegree * bivariateEval (homogenizedPolynomial p) t y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ p.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
  calc
    p.coeff j * (s * t) ^ (p.natDegree - j) * (s * y) ^ j =
        s ^ (p.natDegree - j + j) * (p.coeff j * t ^ (p.natDegree - j) * y ^ j) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ = _ := by rw [Nat.sub_add_cancel hjn]
theorem exterior_multiplier_rotated_branch_eq (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (ω : ℂ) (hω : ω ^ p.natDegree = 1) (t : ℂ) (ht : ‖t‖ < 1)
    (he : g t = ω * g (t / ω)) : ω = 1 := by
  have hωnorm : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hω hn.ne'
  have hω0 : ω ≠ 0 := by intro h; rw [h, zero_pow hn.ne'] at hω; exact zero_ne_one hω
  have hdiv (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : z / ω ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_div, hωnorm, div_one] using hz
  let h : ℂ → ℂ := fun z => ω * g (z / ω)
  have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := by
    intro z hz
    have hd : AnalyticAt ℂ (fun z : ℂ => z / ω) z :=
      analyticAt_id.div analyticAt_const hω0
    exact analyticAt_const.mul ((hga _ (hdiv z hz)).comp
      (f := fun z : ℂ => z / ω) (x := z) hd)
  have hh (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      bivariateEval (homogenizedPolynomial p) z (h z) = 1 := by
    have H := homogenizedPolynomial_homogeneous p ω (z / ω) (g (z / ω))
    have hez : ω * (z / ω) = z := by field_simp
    rw [hez, hω, hg _ (hdiv z hz), one_mul] at H
    exact H
  have H := polynomial_implicit_root_unique (homogenizedPolynomial p) g h 1
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hga hha hg hh
    (fun z hz => homogenizedPolynomial_partial_ne_zero p hp hn hcv z (g z)
      (by simpa only [mem_ball, dist_zero_right] using hz) (hg z hz))
    (fun z hz => homogenizedPolynomial_partial_ne_zero p hp hn hcv z (h z)
      (by simpa only [mem_ball, dist_zero_right] using hz) (hh z hz))
    t (by simpa only [mem_ball, dist_zero_right] using ht) he
  have H0 := H (mem_ball_self zero_lt_one : (0 : ℂ) ∈ ball 0 1)
  simpa only [h, hg0, zero_div, mul_one] using H0.symm
end EHP
end
section
open Polynomial Filter Metric Asymptotics
open scoped Topology
namespace EHP
def inverseFromRemainder (A : ℂ → ℂ) (w : ℂ) : ℂ :=
  w + w⁻¹ * A w⁻¹
theorem inverseFromRemainder_analyticAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) : AnalyticAt ℂ (inverseFromRemainder A) w := by
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw
  exact analyticAt_id.add (hi.mul (hA.comp hi))
theorem inverseFromRemainder_hasStrictDerivAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) :
    HasStrictDerivAt (inverseFromRemainder A)
      (1 + (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) w := by
  have hi := hasStrictDerivAt_inv hw
  convert! (hasStrictDerivAt_id w).add (hi.mul (hA.hasStrictDerivAt.comp w hi)) using 1
  simp only [inv_pow, Function.comp_apply]
  ring
theorem inverseFromRemainder_injective_at_infinity (A : ℂ → ℂ)
    (hA : AnalyticAt ℂ A 0) :
    ∃ R : ℝ, 0 < R ∧ Set.InjOn (inverseFromRemainder A) {w | R ≤ ‖w‖} := by
  let G : ℂ → ℂ := fun t => t / (1 + t ^ 2 * A t)
  have hG : HasStrictDerivAt G 1 0 := by
    simpa [G] using! (hasStrictDerivAt_id (0 : ℂ)).fun_div
      ((hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).add
        (((hasStrictDerivAt_id (0 : ℂ)).pow 2).mul hA.hasStrictDerivAt)) (by simp)
  let H := hG.localInverse G 1 0 one_ne_zero
  have hleft : ∀ᶠ t in 𝓝 (0 : ℂ), H (G t) = t := hG.eventually_left_inverse one_ne_zero
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.mem_iff.mp (hi.eventually hleft)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro w hw v hv heq
  change max R 1 ≤ ‖w‖ at hw
  change max R 1 ≤ ‖v‖ at hv
  have hw0 : w ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hw
    linarith [le_max_right R 1]
  have hv0 : v ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hv
    linarith [le_max_right R 1]
  have hfactor (z : ℂ) (hz : z ≠ 0) :
      inverseFromRemainder A z = z * (1 + (z⁻¹)^2 * A z⁻¹) := by
    dsimp only [inverseFromRemainder]
    field_simp
  have hGinv (z : ℂ) (hz : z ≠ 0) :
      G z⁻¹ = (inverseFromRemainder A z)⁻¹ := by
    rw [hfactor z hz, mul_inv_rev]
    simp only [G, div_eq_mul_inv, mul_comm]
  apply inv_injective
  calc
    w⁻¹ = H (G w⁻¹) := (hR ((le_max_left R 1).trans hw)).symm
    _ = H (G v⁻¹) := by rw [hGinv w hw0, hGinv v hv0, heq]
    _ = v⁻¹ := hR ((le_max_left R 1).trans hv)
theorem inverseFromRemainder_asymptotics (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) :
    (fun w => inverseFromRemainder A w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
    (fun w => deriv (inverseFromRemainder A) w - 1) =O[Bornology.cobounded ℂ]
      (fun w : ℂ => (w⁻¹)^2) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hAa := hA.continuousAt.tendsto.comp hi
  have hAd := hA.deriv.continuousAt.tendsto.comp hi
  constructor
  · have h := (isBigO_refl (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ)).mul (hAa.isBigO_one ℂ)
    simpa [inverseFromRemainder] using h
  · have hc : Tendsto (fun w : ℂ => -(A w⁻¹ + w⁻¹ * deriv A w⁻¹))
        (Bornology.cobounded ℂ) (𝓝 (-A 0)) := by
      simpa using (hAa.add (hi.mul hAd)).neg
    have h := (isBigO_refl (fun w : ℂ => (w⁻¹)^2) (Bornology.cobounded ℂ)).mul
      (hc.isBigO_one ℂ)
    have heq : (fun w => deriv (inverseFromRemainder A) w - 1) =ᶠ[Bornology.cobounded ℂ]
        (fun w => (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) := by
      have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
        eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
      filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hzero
      rw [(inverseFromRemainder_hasStrictDerivAt A w hzero hw).hasDerivAt.deriv]
      ring
    exact (h.congr' heq.symm (Filter.Eventually.of_forall fun w => mul_one _))
theorem exists_centered_exterior_inverse (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ f : ℂ → ℂ,
      (∃ R : ℝ, 0 < R ∧ Set.InjOn f {w | R ≤ ‖w‖}) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, p.eval (f w) = w ^ p.natDegree) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, AnalyticAt ℂ f w) ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨A, hA, hpower⟩ := exists_centered_inverse_remainder p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
    eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
  refine ⟨inverseFromRemainder A, inverseFromRemainder_injective_at_infinity A hA,
    ?_, ?_, (inverseFromRemainder_asymptotics A hA).1,
    (inverseFromRemainder_asymptotics A hA).2⟩
  · filter_upwards [hi.eventually hpower, hne] with w hw hw0
    simpa [inverseFromRemainder] using hw (inv_ne_zero hw0)
  · filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hw0
    exact inverseFromRemainder_analyticAt A w hw0 hw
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
theorem regular_fiber_nodup (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : (p - C w).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra h
  have hmult : 1 < (p - C w).rootMultiplicity z := by omega
  obtain ⟨hz, hdz⟩ := (one_lt_rootMultiplicity_iff_isRoot (fiber_polynomial_ne_zero p hn w)).mp hmult
  apply hw
  refine ⟨z, ?_, ?_⟩
  · simpa [IsCriticalPoint, IsRoot] using hdz
  · simpa [IsRoot, sub_eq_zero] using hz
theorem fiber_finite (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    Set.Finite {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)
theorem regular_fiber_ncard (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : {z : ℂ | p.eval z = w}.ncard = p.natDegree := by
  classical
  have hset : {z : ℂ | p.eval z = w} = ↑(p - C w).roots.toFinset := by
    ext z
    simp [mem_roots (fiber_polynomial_ne_zero p hn w), IsRoot, sub_eq_zero]
  rw [hset, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (regular_fiber_nodup p hn w hw),
    ← (IsAlgClosed.splits (p - C w)).natDegree_eq_card_roots, natDegree_sub_C]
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
open Polynomial MeasureTheory Metric
open scoped ENNReal NNReal
namespace EHP
theorem im_eq_zero_iff_sq_eq_norm_sq (z : ℂ) :
    z.im = 0 ↔ z ^ 2 = (‖z‖ : ℂ) ^ 2 := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    nlinarith [Complex.sq_norm_sub_sq_re z]
  constructor
  · intro hz
    apply Complex.ext
    · simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, hz]
      nlinarith
    · simp [pow_two, hz]
  · intro hz
    have hr := congrArg Complex.re hz
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at hr
    nlinarith [sq_nonneg z.im]
def radialSegment (u : ℂ) (R : ℝ) : Set ℂ :=
  (fun r : ℝ => u * (r : ℂ)) '' Set.Icc 0 R
theorem radialSegment_length (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) :
    μH[1] (radialSegment u R) = ENNReal.ofReal R := by
  have hi : Isometry (fun r : ℝ => u * (r : ℂ)) := by
    apply isometry_iff_dist_eq.mpr
    intro r s
    simp only [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, hu, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [radialSegment, hi.hausdorffMeasure_image (Or.inl (by norm_num))]
  simp [hausdorffMeasure_real, Real.volume_Icc]
theorem radialSegments_inter_subset_zero (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (R : ℝ) : radialSegment u R ∩ radialSegment v R ⊆ {0} := by
  rintro z ⟨⟨r, hr, rfl⟩, s, hs, heq⟩
  have hrs : s = r := by
    have h := congrArg norm heq
    simpa [norm_mul, hu, hv, abs_of_nonneg hr.1, abs_of_nonneg hs.1] using h
  subst s
  by_cases hr0 : r = 0
  · simp [hr0]
  · exfalso
    exact huv ((mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hr0) heq).symm)
theorem power_line_truncation_eq (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    (fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n)) =
      ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ), radialSegment u R := by
  have hn2 : 0 < 2 * n := by omega
  ext z
  constructor
  · rintro ⟨t, ht, hzt⟩
    change (t : ℂ) = z ^ n at hzt
    by_cases hz0 : z = 0
    · subst z
      refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · simp [mem_nthRootsFinset hn2]
      · exact ⟨0, ⟨le_rfl, hR⟩, by simp⟩
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      have him : (z ^ n).im = 0 := by rw [← hzt]; simp
      have hsq := (im_eq_zero_iff_sq_eq_norm_sq (z ^ n)).mp him
      have hu : (z / (‖z‖ : ℂ)) ^ (2 * n) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hnz))]
        simpa only [norm_pow, Complex.ofReal_pow, pow_mul, Nat.mul_comm] using hsq
      have hbound : ‖z‖ ≤ R := by
        apply le_of_pow_le_pow_left₀ hn.ne' hR
        have hnorm : ‖z‖ ^ n = |t| := by
          simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs] using congrArg norm hzt.symm
        rw [hnorm]
        exact abs_le.mpr ht
      refine Set.mem_iUnion.mpr ⟨z / (‖z‖ : ℂ),
        Set.mem_iUnion.mpr ⟨(mem_nthRootsFinset hn2 1).mpr hu,
          ‖z‖, ⟨norm_nonneg _, hbound⟩, ?_⟩⟩
      exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hnz)
  · intro hz
    obtain ⟨u, hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hz |>.imp fun u h => Set.mem_iUnion.mp h
    have hupow : u ^ (2 * n) = 1 := (mem_nthRootsFinset hn2 1).mp hu
    have hunorm : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hupow hn2.ne'
    have hreal : (u ^ n).im = 0 := by
      apply (im_eq_zero_iff_sq_eq_norm_sq _).mpr
      simpa [norm_pow, hunorm, ← pow_mul, Nat.mul_comm] using hupow
    have him : ((u * (r : ℂ)) ^ n).im = 0 := by
      simp [mul_pow, Complex.mul_im, ← Complex.ofReal_pow, hreal]
    refine ⟨((u * (r : ℂ)) ^ n).re, ?_, Complex.ext (by simp) (by simpa using him.symm)⟩
    apply abs_le.mp
    calc
      |((u * (r : ℂ)) ^ n).re| ≤ ‖(u * (r : ℂ)) ^ n‖ := Complex.abs_re_le_norm _
      _ = r ^ n := by simp [norm_pow, hunorm, abs_of_nonneg hr.1]
      _ ≤ R ^ n := pow_le_pow_left₀ hr.1 hr.2 n
theorem power_line_truncation_length (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
      (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n))) =
        ENNReal.ofReal ((2 : ℝ) * n * R) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hn2 : 0 < 2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn R hR]
  rw [measure_biUnion_finset₀]
  · calc
      ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), μH[1] (radialSegment u R)
          = ∑ _u ∈ nthRootsFinset (2 * n) (1 : ℂ), ENNReal.ofReal R := by
              apply Finset.sum_congr rfl
              intro u hu
              exact radialSegment_length u (hunit u hu) R
      _ = (2 * n) • ENNReal.ofReal R := by
        rw [Finset.sum_const, (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset]
      _ = ENNReal.ofReal ((2 : ℝ) * n * R) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
  · intro u hu v hv huv
    exact measure_mono_null (radialSegments_inter_subset_zero u v (hunit u hu) (hunit v hv) huv R)
      (measure_singleton 0)
  · intro u hu
    apply MeasurableSet.nullMeasurableSet
    exact (isCompact_Icc.image (continuous_const.mul Complex.continuous_ofReal)).measurableSet
end EHP
end
section
open Polynomial Filter Metric
open scoped Topology
namespace EHP
theorem exterior_inverse_fiber (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : R ≤ ‖w‖) :
    {z : ℂ | p.eval z = w ^ p.natDegree} =
      (fun u => f (u * w)) '' (nthRootsFinset p.natDegree (1 : ℂ) : Set ℂ) := by
  classical
  let U := nthRootsFinset p.natDegree (1 : ℂ)
  let S := U.image (fun u => f (u * w))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hR.trans_le hw)
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
  have hbound (u : ℂ) (hu : u ∈ U) : R ≤ ‖u * w‖ := by
    simpa [norm_mul, hunit u hu] using hw
  have hcard : S.card = p.natDegree := by
    rw [Finset.card_image_of_injOn]
    · exact (Complex.isPrimitiveRoot_exp p.natDegree hn.ne').card_nthRootsFinset
    · intro u hu v hv heq
      exact mul_right_cancel₀ hw0 (hinj (hbound u hu) (hbound v hv) heq)
  have hroots : (p - C (w ^ p.natDegree)).roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_sub, eval_C, hpower _ (hbound u hu), mul_pow,
        (mem_nthRootsFinset hn 1).mp hu, one_mul, sub_self]
    · rw [natDegree_sub_C, hcard]
    · exact fiber_polynomial_ne_zero p hn _
  ext z
  have hmem : (p.eval z = w ^ p.natDegree) ↔ z ∈ (p - C (w ^ p.natDegree)).roots := by
    rw [mem_roots (fiber_polynomial_ne_zero p hn _)]
    simp only [IsRoot, eval_sub, eval_C, sub_eq_zero]
  change (p.eval z = w ^ p.natDegree) ↔ _
  rw [hmem, hroots]
  simp [S, U]
theorem exterior_inverse_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} := by
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = ‖p.eval z‖ := by
      simpa only [norm_pow] using congrArg norm hw
    have hwr : R ≤ ‖w‖ := le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg _) (by rwa [hnorm])
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f R hR hinj hpower w hwr] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    refine ⟨u * w, ?_, hzu⟩
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    simpa [norm_mul, hunorm] using hwr
  · rintro ⟨w, hw, rfl⟩
    change R ^ p.natDegree ≤ ‖p.eval (f w)‖
    rw [hpower w hw, norm_pow]
    exact pow_le_pow_left₀ hR.le hw p.natDegree
theorem exists_centered_exterior_cover (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ (f : ℂ → ℂ) (R : ℝ), 0 < R ∧
      Set.InjOn f {w | R ≤ ‖w‖} ∧
      (∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree) ∧
      {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨f, ⟨R₀, hR₀, hinj⟩, hpower, hanalytic, hO, hO'⟩ :=
    exists_centered_exterior_inverse p hp hn hcenter
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hanalytic.and hpower)
  let R := max R₀ R₁
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hinjR : Set.InjOn f {w | R ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact (le_max_left R₀ R₁).trans hw
  have hall : ∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hR₁ ((le_max_right _ _).trans hw)
  exact ⟨f, R, hR, hinjR, hall,
    exterior_inverse_image p hn f R hR hinjR (fun w hw => (hall w hw).2), hO, hO'⟩
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
def inverseFromMultiplier (g : ℂ → ℂ) (w : ℂ) : ℂ := w * g w⁻¹
theorem inverseFromMultiplier_analyticAt (g : ℂ → ℂ) (w : ℂ) (hw : 1 < ‖w‖)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticAt ℂ (inverseFromMultiplier g) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw0
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  exact analyticAt_id.mul ((hg _ ht).comp hi)
theorem inverseFromMultiplier_power (p : ℂ[X]) (g : ℂ → ℂ)
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (w : ℂ) (hw : 1 < ‖w‖) : p.eval (inverseFromMultiplier g w) = w ^ p.natDegree := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have H := hg w⁻¹ ht
  rw [homogenizedPolynomial_eval_nonzero p w⁻¹ (g w⁻¹) (inv_ne_zero hw0)] at H
  simp only [div_inv_eq_mul, inv_pow] at H
  have H' := ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hw0)).mp H).symm
  simpa only [inverseFromMultiplier, mul_comm] using H'
theorem inverseFromMultiplier_injOn (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    InjOn (inverseFromMultiplier g) {w : ℂ | 1 < ‖w‖} := by
  intro w hw v hv heq
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
  have hpw := inverseFromMultiplier_power p g hg w hw
  have hpv := inverseFromMultiplier_power p g hg v hv
  have hpowers : v ^ p.natDegree = w ^ p.natDegree := by rw [← hpv, ← hpw, heq]
  have hω : (v / w) ^ p.natDegree = 1 := by
    rw [div_pow, hpowers, div_self (pow_ne_zero _ hw0)]
  have ht : ‖w⁻¹‖ < 1 := by
    rw [norm_inv]
    exact (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have he : g w⁻¹ = (v / w) * g (w⁻¹ / (v / w)) := by
    have hi : w⁻¹ / (v / w) = v⁻¹ := by field_simp
    rw [hi]
    apply mul_left_cancel₀ hw0
    calc
      w * g w⁻¹ = v * g v⁻¹ := heq
      _ = w * (v / w * g v⁻¹) := by field_simp
  have H := exterior_multiplier_rotated_branch_eq p hp hn hcv g hg0 hga hg
    (v / w) hω w⁻¹ ht he
  exact ((div_eq_one_iff_eq hw0).mp H).symm
end EHP
end
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology
namespace EHP
theorem exterior_inverse_level_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (hinj : InjOn f {w : ℂ | 1 < ‖w‖})
    (hpower : ∀ w, 1 < ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (r : ℝ) (hr : 1 < r) :
    {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} = f '' sphere (0 : ℂ) r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hi : InjOn f {w : ℂ | r ≤ ‖w‖} := hinj.mono (fun _ hw => hr.trans_le hw)
  have hpw : ∀ w, r ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hpower w (hr.trans_le hw)
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = r ^ p.natDegree := by
      rw [← norm_pow, hw]
      exact hz
    have hwr : ‖w‖ = r := le_antisymm
      (le_of_pow_le_pow_left₀ hn.ne' hr0.le hnorm.le)
      (le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg w) hnorm.ge)
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f r hr0 hi hpw w hwr.ge] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    refine ⟨u * w, ?_, hzu⟩
    simp only [mem_sphere, dist_zero_right, norm_mul, hunorm, one_mul, hwr]
  · rintro ⟨w, hw, rfl⟩
    have hwr : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    change ‖p.eval (f w)‖ = r ^ p.natDegree
    rw [hpower w (by simpa only [hwr] using hr), norm_pow, hwr]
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
theorem mobius_inverse {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    mobius (-β) (mobius β w) = w := by
  have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
    dsimp [mobius]
    field_simp
    ring
  rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]
theorem mobius_injOn (β : ℂ) :
    Set.InjOn (mobius β) {w | 1 - β * w ≠ 0} := by
  intro w hw v hv h
  have := congrArg (mobius (-β)) h
  simpa [mobius_inverse hw, mobius_inverse hv] using this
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
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E] [ProperSpace E]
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
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t
theorem exteriorJacobian_analytic (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (exteriorJacobian g) (ball (0 : ℂ) 1) := by
  intro t ht
  exact (hg t ht).sub (analyticAt_id.mul (hg t ht).deriv)
theorem inverseFromMultiplier_hasDerivAt (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ) (hw : 1 < ‖w‖) :
    HasDerivAt (inverseFromMultiplier g) (exteriorJacobian g w⁻¹) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have hd := (hasDerivAt_id w).mul ((hg _ ht).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hw0))
  convert! hd using 1
  simp only [exteriorJacobian, Function.comp_apply, one_mul, id_eq]
  field_simp
  ring
theorem exteriorJacobian_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : exteriorJacobian g t ≠ 0 := by
  by_cases ht0 : t = 0
  · simp [ht0, exteriorJacobian, hg0]
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have htn1 : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
  have hw : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ htn).mpr htn1
  have hcomp := (p.hasDerivAt (inverseFromMultiplier g t⁻¹)).comp t⁻¹
    (inverseFromMultiplier_hasDerivAt g hga t⁻¹ hw)
  have he : (fun w => p.eval (inverseFromMultiplier g w)) =ᶠ[𝓝 t⁻¹]
      (fun w : ℂ => w ^ p.natDegree) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with w hw
    exact inverseFromMultiplier_power p g hg w hw
  have hd := hcomp.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
  simp only [Function.comp_def, inv_inv, mul_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (pow_ne_zero (p.natDegree - 1) (inv_ne_zero ht0))) hd.symm
theorem exteriorJacobian_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) : HasDerivAt (exteriorJacobian g) 0 0 := by
  convert! hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
  simp
theorem exists_exterior_jacobian_square_root (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        H t ^ 2 = exteriorJacobian g t ∧ H t ≠ 0 ∧ ‖H t‖ ^ 2 = ‖exteriorJacobian g t‖ := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_normalized_analytic_square_root (exteriorJacobian g) 1
    zero_lt_one (exteriorJacobian_analytic g hga)
    (exteriorJacobian_ne_zero p hn g hg0 hga hg) (by simp [exteriorJacobian, hg0])
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he : (fun t => H t ^ 2) =ᶠ[𝓝 0] exteriorJacobian g := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact (hH t ht).1
  have hd := ((hHa 0 h0).differentiableAt.hasDerivAt.pow 2).unique
    ((exteriorJacobian_hasDerivAt_zero g (hga 0 h0)).congr_of_eventuallyEq he)
  have hH1 : deriv H 0 = 0 := by
    simp only [hH0, Nat.cast_ofNat, pow_one, mul_one] at hd
    linear_combination (1 / 2 : ℂ) * hd
  exact ⟨H, hH0, hH1, hHa, hH⟩
end EHP
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem map_imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S) (hfm : Measurable f) :
    Measure.map f (imageLengthMeasure f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
  ext A hA
  rw [Measure.map_apply hfm hA,
    imageLengthMeasure_apply f S hS hf hinj (f ⁻¹' A) (hfm hA),
    Measure.restrict_apply hA]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
    exact ⟨hxA, x, hxS, rfl⟩
  · rintro ⟨hyA, x, hxS, rfl⟩
    exact ⟨x, ⟨hyA, hxS⟩, rfl⟩
theorem weighted_hausdorff_image (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : Set.InjOn f S)
    (hfm : Measurable f) (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  rw [← map_imageLengthMeasure f S hS hf hinj hfm, lintegral_map hg hfm,
    imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hfm).aemeasurable)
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
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem map_ofReal_restrict (S : Set ℝ) :
    Measure.map Complex.ofReal (volume.restrict S) =
      (μH[1] : Measure ℂ).restrict (Complex.ofReal '' S) := by
  ext A hA
  rw [Measure.map_apply Complex.continuous_ofReal.measurable hA,
    Measure.restrict_apply (Complex.continuous_ofReal.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real]
  rw [← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
theorem lintegral_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b),
      g w ∂(μH[1] : Measure ℂ) =
        ∫⁻ t in Set.Icc a b, g (Complex.exp (t * Complex.I)) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S < ⊤ := by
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
  have hfm : Measurable f := by fun_prop
  have hdfc : ContinuousOn df S := by fun_prop
  have h := weighted_hausdorff_image f df S hS hfinite hinj hfm hdfc
    (fun z _ => hderiv z) (fun z _ => by simp [df]) g hg
  have hsimp : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun hS.measurableSet
    intro z hz
    simp [hnorm z hz]
  rw [hsimp, ← map_ofReal_restrict (Set.Icc a b)] at h
  have hmap : (∫⁻ z : ℂ, g (f z) ∂Measure.map Complex.ofReal
      (volume.restrict (Set.Icc a b))) =
      ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
    lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
      Complex.continuous_ofReal.measurable
  rw [hmap] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h
theorem semicircles_inter_subset :
    ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc (-Real.pi) 0) ∩
      ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc 0 Real.pi) ⊆
        ({1, -1} : Set ℂ) := by
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hdist : |s - t| < 2 * Real.pi
  · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) hdist
      (by simpa [circleMap] using heq.symm)
    have hs0 : s = 0 := by linarith [hs.2, ht.1]
    simp [hs0]
  · have hsπ : s = -Real.pi := by
      rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at hdist
      linarith [hs.1, ht.2]
    simp [hsπ, Complex.exp_neg, Complex.exp_pi_mul_I]
theorem lintegral_unitCircle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (Complex.exp (t * Complex.I)) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc : Continuous c := by fun_prop
  have hfull : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      simp [c]
    · rw [← Complex.image_exp_Ioc_eq_sphere]
      exact Set.image_mono Set.Ioc_subset_Icc_self
  have hsplit : c '' Set.Icc (-Real.pi) Real.pi =
      c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos])
      Real.pi_pos.le]
  have hdis : AEDisjoint (μH[1] : Measure ℂ)
      (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
    measure_mono_null semicircles_inter_subset (Set.toFinite ({1, -1} : Set ℂ) |>.measure_zero _)
  rw [← hfull, hsplit, Measure.restrict_union₀ hdis
    (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
  rw [lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg,
    lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg]
  have hdisR : AEDisjoint (volume : Measure ℝ)
      (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
    apply measure_mono_null (t := {0})
    · intro x hx
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
    · exact measure_singleton 0
  rw [← lintegral_add_measure, ← Measure.restrict_union₀ hdisR
    measurableSet_Icc.nullMeasurableSet,
    Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos]) Real.pi_pos.le]
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal
namespace EHP
theorem lintegral_unitCircle_norm_eq_average (f : ℂ → ℂ)
    (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    ∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖f w‖ ∂(μH[1] : Measure ℂ) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun w => ‖f w‖) 0 1) := by
  classical
  let F := (sphere (0 : ℂ) 1).piecewise f (fun _ => 0)
  have hFm : Measurable F := hf.measurable_piecewise continuous_const.continuousOn
    isClosed_sphere.measurableSet
  have hF (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : F w = f w := piecewise_eq_of_mem _ _ _ hw
  have hangle (θ : ℝ) : Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by simp
  have hc : Continuous (fun θ : ℝ => f (Complex.exp (θ * Complex.I))) :=
    hf.comp_continuous (by fun_prop) hangle
  have hchange := lintegral_unitCircle (fun w => ENNReal.ofReal ‖F w‖)
    hFm.norm.ennreal_ofReal
  have hleft : (∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖F w‖ ∂(μH[1] : Measure ℂ)) =
      ∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖f w‖ ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun isClosed_sphere.measurableSet
    intro w hw
    dsimp only
    rw [hF w hw]
  rw [hleft] at hchange
  have hright : (∫⁻ θ in Icc (-Real.pi) Real.pi, ENNReal.ofReal ‖F (Complex.exp (θ * Complex.I))‖) =
      ∫⁻ θ in Icc (-Real.pi) Real.pi, ENNReal.ofReal ‖f (Complex.exp (θ * Complex.I))‖ := by
    apply lintegral_congr
    intro θ
    rw [hF _ (hangle θ)]
  rw [hright] at hchange
  have havg : Real.circleAverage (fun w => ‖f w‖) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖f (Complex.exp (θ * Complex.I))‖ := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi)]
    rw [intervalIntegral.integral_comp_add_right (fun θ : ℝ => ‖f (circleMap 0 1 θ)‖)]
    simp only [zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring,
      smul_eq_mul, circleMap, Complex.ofReal_one, one_mul]
  rw [hchange, havg, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hc.norm.integrableOn_Icc) (Filter.Eventually.of_forall fun θ => norm_nonneg _)).symm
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
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real
namespace EHP
theorem mul_unitCircle_image (r : ℝ) (hr : 0 < r) :
    (fun z : ℂ => (r : ℂ) * z) '' sphere (0 : ℂ) 1 = sphere 0 r := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, hz1, mul_one]
  · intro hw
    have hw1 : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    refine ⟨w / (r : ℂ), ?_, ?_⟩
    · simp only [mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, hw1, div_self hr.ne']
    · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      field_simp
theorem exterior_level_length_eq_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (r : ℝ) (hr : 1 < r) :
    μH[1] {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} =
      ENNReal.ofReal (2 * Real.pi * r * Real.circleAverage (fun t => ‖exteriorJacobian g t‖) 0 r⁻¹) := by
  let f : ℂ → ℂ := fun z => inverseFromMultiplier g ((r : ℂ) * z)
  let df : ℂ → ℂ := fun z => exteriorJacobian g (((r : ℂ) * z)⁻¹) * (r : ℂ)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hnorm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖(r : ℂ) * z‖ = r := by
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz1, mul_one]
  have hinv (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ((r : ℂ) * z)⁻¹ ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_inv, hnorm z hz]
    exact (inv_lt_one₀ hr0).mpr hr
  have hder (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : HasStrictDerivAt f (df z) z := by
    have hd := (inverseFromMultiplier_hasDerivAt g hga ((r : ℂ) * z)
      (by rw [hnorm z hz]; exact hr)).comp z ((hasDerivAt_id z).const_mul (r : ℂ))
    have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) z := analyticAt_const.mul analyticAt_id
    have ha : AnalyticAt ℂ f z := (inverseFromMultiplier_analyticAt g ((r : ℂ) * z)
      (by rw [hnorm z hz]; exact hr) hga).comp (f := fun z : ℂ => (r : ℂ) * z) hm
    have hd' : HasDerivAt f (df z) z := by simpa only [f, df, mul_one] using! hd
    rw [← hd'.deriv]
    exact ha.hasStrictDerivAt
  have hdf (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : df z ≠ 0 :=
    mul_ne_zero (exteriorJacobian_ne_zero p hn g hg0 hga hg _ (hinv z hz)) hrc
  have hi := inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg
  have hinj : InjOn f (sphere (0 : ℂ) 1) := by
    intro z hz w hw he
    exact mul_left_cancel₀ hrc (hi (by change 1 < ‖(r : ℂ) * z‖; rw [hnorm z hz]; exact hr)
      (by change 1 < ‖(r : ℂ) * w‖; rw [hnorm w hw]; exact hr) he)
  have him : f '' sphere (0 : ℂ) 1 = {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
    rw [exterior_inverse_level_image p hn _ hi (inverseFromMultiplier_power p g hg) r hr]
    dsimp only [f]
    rw [← image_image, mul_unitCircle_image r hr0]
  have hmeasure := hausdorffMeasure_image_eq_lintegral_deriv f df (sphere (0 : ℂ) 1)
    (isCompact_sphere 0 1) (by rw [hausdorffMeasure_unitCircle]; exact ENNReal.ofReal_lt_top)
    hinj hder hdf
  rw [him] at hmeasure
  have hdfc : ContinuousOn df (sphere (0 : ℂ) 1) := by
    intro z hz
    have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) z := analyticAt_const.mul analyticAt_id
    have hm0 : (r : ℂ) * z ≠ 0 := norm_pos_iff.mp (by rw [hnorm z hz]; exact hr0)
    have hdi : AnalyticAt ℂ (fun z : ℂ => ((r : ℂ) * z)⁻¹) z := hm.inv hm0
    exact (((exteriorJacobian_analytic g hga _ (hinv z hz)).comp
      (f := fun z : ℂ => ((r : ℂ) * z)⁻¹) hdi).mul analyticAt_const).continuousAt.continuousWithinAt
  have hmean : Real.circleAverage (fun z => ‖df z‖) 0 1 =
      r * Real.circleAverage (fun t => ‖exteriorJacobian g t‖) 0 r⁻¹ := by
    calc
      _ = r * Real.circleAverage (fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z⁻¹)‖) 0 1 := by
        rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
        apply Real.circleAverage_congr_sphere
        intro z _
        simp only [df, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          mul_inv_rev, smul_eq_mul, mul_comm]
      _ = r * Real.circleAverage (fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z)‖) 0 1 := by
        rw [Real.circleAverage_zero_one_congr_inv
          (f := fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z)‖)]
      _ = _ := by
        conv_rhs => rw [Real.circleAverage_eq_circleAverage_zero_one]
        simp only [Complex.ofReal_inv, add_zero]
  rw [hmeasure]
  have hm : (∫⁻ z in sphere (0 : ℂ) 1, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖df z‖) 0 1) := by
    simpa only [← coe_nnnorm, ENNReal.ofReal_coe_nnreal] using
      lintegral_unitCircle_norm_eq_average df hdfc
  rw [hm, hmean]
  congr 1
  ring
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem map_real_isometry_restrict (e : ℝ → ℂ) (he : Isometry e) (S : Set ℝ) :
    Measure.map e (volume.restrict S) = (μH[1] : Measure ℂ).restrict (e '' S) := by
  ext A hA
  rw [Measure.map_apply he.continuous.measurable hA,
    Measure.restrict_apply (he.continuous.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real,
    ← he.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
theorem isometry_unit_ray (u : ℂ) (hu : ‖u‖ = 1) :
    Isometry (fun r : ℝ => u * (r : ℂ)) := by
  apply isometry_iff_dist_eq.mpr
  intro r s
  simp only [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, hu, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
theorem length_image_ray_segment (f : ℂ → ℂ) (u : ℂ) (hu : ‖u‖ = 1)
    (a b : ℝ)
    (hinj : Set.InjOn f ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b))
    (ha : ∀ z ∈ ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b), AnalyticAt ℂ f z)
    (hd : ∀ z ∈ ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b), deriv f z ≠ 0) :
    μH[1] ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) =
      ∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞) := by
  let e : ℝ → ℂ := fun r => u * (r : ℂ)
  have he : Isometry e := isometry_unit_ray u hu
  have hS : IsCompact (e '' Set.Icc a b) := isCompact_Icc.image he.continuous
  have hfinite : μH[1] (e '' Set.Icc a b) < ⊤ := by
    rw [he.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have h := hausdorffMeasure_image_eq_lintegral_deriv f (deriv f) _ hS hfinite hinj
    (fun z hz => (ha z hz).hasStrictDerivAt) hd
  have hmap : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
      ∂Measure.map e (volume.restrict (Set.Icc a b))) =
        ∫⁻ r in Set.Icc a b, (‖deriv f (e r)‖₊ : ℝ≥0∞) :=
    lintegral_map (measurable_deriv f).enorm he.continuous.measurable
  rw [← map_real_isometry_restrict e he, hmap, Set.image_image] at h
  exact h
end EHP
end
section
open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem tendsto_unit_ray_cobounded (u : ℂ) (hu : ‖u‖ = 1) :
    Tendsto (fun r : ℝ => u * (r : ℂ)) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa [norm_mul, hu, Real.norm_eq_abs] using
    (show Tendsto (fun r : ℝ => ‖r‖) atTop atTop from tendsto_norm_atTop_atTop)
theorem ray_speed_error_isBigO (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) =O[atTop]
      (fun r : ℝ => (r⁻¹)^2) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hO.comp_tendsto (tendsto_unit_ray_cobounded u hu))
  apply isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [hC] with r hr
  calc
    ‖‖deriv f (u * (r : ℂ))‖ - 1‖ ≤ ‖deriv f (u * (r : ℂ)) - 1‖ := by
      simpa only [Real.norm_eq_abs, norm_one] using abs_norm_sub_norm_le (deriv f (u * (r : ℂ))) 1
    _ ≤ C * ‖((u * (r : ℂ))⁻¹)^2‖ := hr
    _ = C * ‖(r⁻¹)^2‖ := by simp [norm_pow, norm_inv, hu]
theorem ray_speed_error_integrableAtFilter (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    IntegrableAtFilter (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) atTop := by
  have hmeas : Measurable (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) :=
    (((measurable_deriv f).comp
      (continuous_const.mul Complex.continuous_ofReal).measurable).norm).sub measurable_const
  have hcomparison : IntegrableAtFilter (fun r : ℝ => (r⁻¹)^2) atTop := by
    have h : IntegrableAtFilter (fun r : ℝ => r ^ (-2 : ℝ)) atTop :=
      integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)
    simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow] using h
  exact (ray_speed_error_isBigO f hO u hu).integrableAtFilter
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcomparison
theorem ray_speed_correction_limit (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, R ≤ a →
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) ∧
      Tendsto (fun b : ℝ => ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1))
        atTop (𝓝 (∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1))) := by
  obtain ⟨R, hR⟩ := integrableAtFilter_atTop_iff.mp (ray_speed_error_integrableAtFilter f hO u hu)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hint : IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) :=
    hR.mono_set (Set.Ici_subset_Ici.mpr ((le_max_left R 1).trans ha))
  exact ⟨hint, intervalIntegral_tendsto_integral_Ioi a
    (hint.mono_set Set.Ioi_subset_Ici_self) tendsto_id⟩
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem inverse_real_compact_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hreal : ∀ w ∈ K, w.im = 0) :
    μH[1] (p.eval ⁻¹' K) < ⊤ := by
  apply ((p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage hK).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  let S := (fun z : ℂ => z ^ m) ⁻¹' (Complex.ofReal '' Set.Icc (-1) 1)
  have hfinite : μH[1] S < ⊤ := by
    have h := power_line_truncation_length m hm 1 (by norm_num)
    simp only [one_pow] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨U, hU, hUfinite⟩ := finiteAtFilter_preimage_of_nonzero_derivative
    φ ζ b hφ hb S hfinite
  refine ⟨U, ?_, hUfinite⟩
  rw [mem_nhdsWithin_iff_eventually] at hU ⊢
  have hbound : ∀ᶠ z in 𝓝 ζ, ‖φ z‖ < 1 :=
    hφ.hasDerivAt.continuousAt.norm.eventually (gt_mem_nhds (by simp [hφ0]))
  filter_upwards [hU, hbound] with z hz hzbound
  intro hzK
  apply hz
  have him : (φ z ^ m).im = 0 := by
    have h := congrArg Complex.im (hnormal z)
    simp only [Complex.add_im, hreal _ hzK, hreal _ hζ] at h
    linarith
  refine ⟨(φ z ^ m).re, ?_, ?_⟩
  · apply abs_le.mp
    calc
      |(φ z ^ m).re| ≤ ‖φ z ^ m‖ := Complex.abs_re_le_norm _
      _ = ‖φ z‖ ^ m := norm_pow _ _
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) hzbound.le
  · exact Complex.ext (by simp) (by simpa using him.symm)
theorem inverse_line_segment_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) : μH[1] (p.eval ⁻¹' (Complex.ofReal '' Set.Icc a b)) < ⊤ := by
  apply inverse_real_compact_length_lt_top p hn _
    (isCompact_Icc.image Complex.continuous_ofReal)
  rintro w ⟨t, ht, rfl⟩
  simp
theorem inverse_line_segment_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) :
    μH[1] (p.eval ⁻¹' (Complex.ofReal '' Set.Icc a b)) =
      ∫⁻ t in Set.Icc a b, inverseSpeed p (t : ℂ) := by
  have hfinite : μH[1] (Complex.ofReal '' Set.Icc a b) < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  rw [inverse_length_compact p hn _ (isCompact_Icc.image Complex.continuous_ofReal) hfinite,
    ← map_ofReal_restrict]
  exact lintegral_map (inverseSpeed_measurable p hn) Complex.continuous_ofReal.measurable
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem mem_real_symmetric_segment (z : ℂ) (T : ℝ) :
    z ∈ Complex.ofReal '' Set.Icc (-T) T ↔ z.im = 0 ∧ ‖z‖ ≤ T := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by simp, by simpa using (abs_le.mpr hr)⟩
  · rintro ⟨him, hnorm⟩
    have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using him.symm)
    refine ⟨z.re, ?_, hz⟩
    apply abs_le.mp
    have hnormeq : |z.re| = ‖z‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using congrArg norm hz
    exact hnormeq.le.trans hnorm
theorem power_line_shell (n : ℕ) (hn : 0 < n) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ((fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Set.Icc (-(b ^ n)) (b ^ n))) ∩
      {w | a ≤ ‖w‖} =
        ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ),
          (fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b := by
  have hn2 : 0 < 2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn b (ha.trans hab)]
  ext z
  constructor
  · rintro ⟨hz, hza⟩
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hsegment⟩ := Set.mem_iUnion.mp hzu
    obtain ⟨r, hr, rfl⟩ := hsegment
    refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, ⟨?_, hr.2⟩, rfl⟩⟩
    simpa [norm_mul, hunit u hu, abs_of_nonneg hr.1] using hza
  · intro hz
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hsegment⟩ := Set.mem_iUnion.mp hzu
    obtain ⟨r, hr, rfl⟩ := hsegment
    refine ⟨Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, ⟨ha.trans hr.1, hr.2⟩, rfl⟩⟩, ?_⟩
    simpa [norm_mul, hunit u hu, abs_of_nonneg (ha.trans hr.1)] using hr.1
def inverseLineTruncation (p : ℂ[X]) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))
theorem mem_inverseLineTruncation (p : ℂ[X]) (R : ℝ) (z : ℂ) :
    z ∈ inverseLineTruncation p R ↔ (p.eval z).im = 0 ∧ ‖p.eval z‖ ≤ R ^ p.natDegree :=
  mem_real_symmetric_segment (p.eval z) _
theorem inverse_line_core_and_ends (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    inverseLineTruncation p b = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b := by
  have hshell := power_line_shell p.natDegree hn a b ha.le hab
  have himage : f '' (((fun z : ℂ => z ^ p.natDegree) ⁻¹'
      (Complex.ofReal '' Set.Icc (-(b ^ p.natDegree)) (b ^ p.natDegree))) ∩
      {w | a ≤ ‖w‖}) =
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b := by
    rw [hshell]
    simp only [Set.image_iUnion, Set.image_image]
  rw [← himage]
  ext z
  constructor
  · intro hz
    by_cases hza : z ∈ inverseLineTruncation p a
    · exact Or.inl hza
    · right
      have hzb := (mem_inverseLineTruncation p b z).mp hz
      have hlarge : a ^ p.natDegree ≤ ‖p.eval z‖ := by
        have : ¬ ‖p.eval z‖ ≤ a ^ p.natDegree := fun h =>
          hza ((mem_inverseLineTruncation p a z).mpr ⟨hzb.1, h⟩)
        exact (lt_of_not_ge this).le
      have hzimage : z ∈ f '' {w | a ≤ ‖w‖} := by
        rw [← exterior_inverse_image p hn f a ha hinj hpower]
        exact hlarge
      obtain ⟨w, hw, rfl⟩ := hzimage
      refine ⟨w, ⟨?_, hw⟩, rfl⟩
      change w ^ p.natDegree ∈ Complex.ofReal '' Set.Icc _ _
      rw [← hpower w hw]
      exact hz
  · rintro (hz | ⟨w, ⟨hwline, hwa⟩, rfl⟩)
    · rw [mem_inverseLineTruncation] at hz ⊢
      exact ⟨hz.1, hz.2.trans (pow_le_pow_left₀ ha.le hab p.natDegree)⟩
    · change p.eval (f w) ∈ Complex.ofReal '' Set.Icc _ _
      rw [hpower w hwa]
      exact hwline
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem image_ray_segments_disjoint (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖}) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Disjoint ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b)
      ((fun r : ℝ => f (v * (r : ℂ))) '' Set.Icc a b) := by
  rw [Set.disjoint_left]
  rintro z ⟨r, hr, hzr⟩ ⟨s, hs, hzs⟩
  have hrr : 0 < r := ha.trans_le hr.1
  have hss : 0 < s := ha.trans_le hs.1
  have heq : u * (r : ℂ) = v * (s : ℂ) := hinj
    (by simpa [norm_mul, hu, abs_of_pos hrr] using hr.1)
    (by simpa [norm_mul, hv, abs_of_pos hss] using hs.1) (hzr.trans hzs.symm)
  have hrs : r = s := by
    simpa [norm_mul, hu, hv, abs_of_pos hrr, abs_of_pos hss] using congrArg norm heq
  subst s
  exact huv (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hrr.ne') heq)
theorem core_inter_end_subset_endpoint (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) :
    inverseLineTruncation p a ∩ ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) ⊆
      {f (u * (a : ℂ))} := by
  rintro z ⟨hz, r, hr, rfl⟩
  have hrr : 0 < r := ha.trans_le hr.1
  have hbound : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hu, abs_of_pos hrr] using hr.1
  have hnorm := ((mem_inverseLineTruncation p a _).mp hz).2
  rw [hpower _ hbound] at hnorm
  have hpow : r ^ p.natDegree ≤ a ^ p.natDegree := by
    simpa [norm_pow, norm_mul, hu, abs_of_pos hrr] using hnorm
  have hra : r = a := le_antisymm (le_of_pow_le_pow_left₀ hn.ne' ha.le hpow) hr.1
  simp [hra]
theorem inverse_line_length_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    μH[1] (inverseLineTruncation p b) = μH[1] (inverseLineTruncation p a) +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hbound (u : ℂ) (hu : u ∈ U) (r : ℝ) (hr : r ∈ Set.Icc a b) : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hunit u hu, abs_of_pos (ha.trans_le hr.1)] using hr.1
  have hcompact (u : ℂ) (hu : u ∈ U) : IsCompact (E u) := by
    apply isCompact_Icc.image_of_continuousOn
    intro r hr
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hcf : ContinuousAt (fun t : ℝ => f (u * (t : ℂ))) r :=
      (hanalytic _ (hbound u hu r hr)).continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact hcf.continuousWithinAt
  have hmeas : MeasurableSet (⋃ u ∈ U, E u) :=
    MeasurableSet.biUnion U.countable_toSet (fun u hu => (hcompact u hu).measurableSet)
  have hdis : AEDisjoint (μH[1] : Measure ℂ) (inverseLineTruncation p a) (⋃ u ∈ U, E u) := by
    apply measure_mono_null (t := (fun u => f (u * (a : ℂ))) '' (U : Set ℂ))
    · rintro z ⟨hz, hze⟩
      obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hze
      obtain ⟨hu, hzeu⟩ := Set.mem_iUnion.mp hzu
      have he := core_inter_end_subset_endpoint p hn f a b ha hpower u (hunit u hu) ⟨hz, hzeu⟩
      exact ⟨u, hu, (Set.mem_singleton_iff.mp he).symm⟩
    · exact (U.finite_toSet.image _).measure_zero _
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_ray_segments_disjoint f a b ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [inverse_line_core_and_ends p hn f a b ha hab hinj hpower,
    measure_union₀ hmeas.nullMeasurableSet hdis,
    measure_biUnion_finset hpair (fun u hu => (hcompact u hu).measurableSet)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  apply length_image_ray_segment f u (hunit u hu) a b
  · apply hinj.mono
    rintro z ⟨r, hr, rfl⟩
    exact hbound u hu r hr
  · rintro z ⟨r, hr, rfl⟩
    exact hanalytic _ (hbound u hu r hr)
  · rintro z ⟨r, hr, rfl⟩
    exact hderiv _ (hbound u hu r hr)
theorem inverse_line_real_length_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    (μH[1] (inverseLineTruncation p b)).toReal = (μH[1] (inverseLineTruncation p a)).toReal +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in a..b, ‖deriv f (u * (r : ℂ))‖ := by
  have heq := inverse_line_length_decomposition p hn f a b ha hab hinj hanalytic hderiv hpower
  have hfinite := inverse_line_segment_length_lt_top p hn (-(b ^ p.natDegree)) (b ^ p.natDegree)
  change μH[1] (inverseLineTruncation p b) < ⊤ at hfinite
  rw [heq] at hfinite
  obtain ⟨hcore, hsum⟩ := ENNReal.add_lt_top.mp hfinite
  rw [heq, ENNReal.toReal_add hcore.ne hsum.ne,
    ENNReal.toReal_sum (fun u hu => (ENNReal.sum_lt_top.mp hsum u hu).ne)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hmeas : AEStronglyMeasurable (fun r : ℝ => deriv f (u * (r : ℂ)))
      (volume.restrict (Set.Icc a b)) :=
    ((measurable_deriv f).comp (continuous_const.mul Complex.continuous_ofReal).measurable).aestronglyMeasurable
  have hi := integral_norm_eq_lintegral_enorm hmeas
  have hi' : (∫ r in Set.Icc a b, ‖deriv f (u * (r : ℂ))‖) =
      (∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞)).toReal := by
    simpa only [enorm_eq_nnnorm] using hi
  rw [← hi', integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem inverse_line_renormalized_identity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    2 * p.natDegree * b - (μH[1] (inverseLineTruncation p b)).toReal =
      2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
        ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
          ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1) := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hcard : U.card = 2 * p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  have hint (u : ℂ) (hu : u ∈ U) :
      IntervalIntegrable (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hunorm : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    have hbound : a ≤ ‖u * (r : ℂ)‖ := by
      simpa [norm_mul, hunorm, abs_of_pos (ha.trans_le hr.1)] using hr.1
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => deriv f (u * (t : ℂ))) r :=
      (hanalytic _ hbound).deriv.continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact hd.norm.continuousWithinAt
  have heach (u : ℂ) (hu : u ∈ U) :
      (∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) =
        (∫ r in a..b, ‖deriv f (u * (r : ℂ))‖) - (b - a) := by
    rw [intervalIntegral.integral_sub (hint u hu) intervalIntegrable_const]
    simp
  have hsum : (∑ u ∈ U, ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) =
      (∑ u ∈ U, ∫ r in a..b, ‖deriv f (u * (r : ℂ))‖) -
        (2 * p.natDegree : ℝ) * (b - a) := by
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib]
    simp [hcard, nsmul_eq_mul]
    ring
  rw [inverse_line_real_length_decomposition p hn f a b ha hab hinj hanalytic hderiv hpower]
  change _ = _ - ∑ u ∈ U, _
  rw [hsum]
  ring
theorem exists_centered_line_deficit_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 D) := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hd0 : Tendsto (fun w : ℂ => deriv f w - 1) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO'.trans_tendsto (by simpa using hi.pow 2)
  have hd1 : Tendsto (deriv f) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using hd0.add (tendsto_const_nhds (x := (1 : ℂ)))
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hd1.eventually_ne one_ne_zero)
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) ∧
      Tendsto (fun b : ℝ => ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1))
        atTop (𝓝 (∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1))) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlimit⟩ := ray_speed_correction_limit f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hlimit a ha
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop (max R₀ R₁))).exists
  have hRa : R₀ ≤ a := (le_max_left _ _).trans ha.2
  have hR'a : R₁ ≤ a := (le_max_right _ _).trans ha.2
  have hap : 0 < a := hR₀.trans_le hRa
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact hRa.trans hw
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (hRa.trans hw)).1
  have hdera : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0 := fun w hw => hR₁ (hR'a.trans hw)
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (hRa.trans hw)).2
  let D : ℝ := 2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
    ∑ u ∈ U, ∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1)
  have hlimit : Tendsto (fun b : ℝ =>
      2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
        ∑ u ∈ U, ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) atTop (𝓝 D) :=
    tendsto_const_nhds.sub (tendsto_finsetSum U (fun u hu => (ha.1 u hu).2))
  refine ⟨D, hlimit.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  exact (inverse_line_renormalized_identity p hn f a b hap hab hinja hana hdera hpowa).symm
theorem inverse_line_length_comp_translate (p : ℂ[X]) (c : ℂ) (R : ℝ) :
    μH[1] (inverseLineTruncation (p.comp (X + C c)) R) =
      μH[1] (inverseLineTruncation p R) := by
  have heq : inverseLineTruncation (p.comp (X + C c)) R =
      (fun z : ℂ => z + c) ⁻¹' inverseLineTruncation p R := by
    ext z
    simp [inverseLineTruncation, natDegree_comp_translate, eval_comp]
  have hi : Isometry (fun z : ℂ => z + c) := isometry_add_right c
  have hs : Function.Surjective (fun z : ℂ => z + c) := add_right_surjective c
  rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem exists_line_deficit_limit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 D) := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  obtain ⟨D, hD⟩ := exists_centered_line_deficit_limit (centeredPolynomial p) hm
    (by simpa [hdeg] using hn) hc
  refine ⟨D, ?_⟩
  simpa only [centeredPolynomial, natDegree_comp_translate, inverse_line_length_comp_translate] using hD
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Pointwise
namespace EHP
theorem scaleRoots_lemniscate_level (p : ℂ[X]) (r : ℝ) (hr : 0 < r) :
    lemniscate (p.scaleRoots ((r : ℂ)⁻¹)) =
      (fun z : ℂ => (r : ℂ)⁻¹ * z) '' {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have heval (w : ℂ) :
      ‖(p.scaleRoots ((r : ℂ)⁻¹)).eval ((r : ℂ)⁻¹ * w)‖ =
        (r ^ p.natDegree)⁻¹ * ‖p.eval w‖ := by
    rw [scaleRoots_eval_mul, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_pow]
  ext z
  constructor
  · intro hz
    refine ⟨(r : ℂ) * z, ?_, ?_⟩
    · have H := heval ((r : ℂ) * z)
      rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul, hz] at H
      exact ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hr.ne')).mp H.symm).symm
    · simp only [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
  · rintro ⟨w, hw, rfl⟩
    change ‖(p.scaleRoots ((r : ℂ)⁻¹)).eval ((r : ℂ)⁻¹ * w)‖ = 1
    rw [heval, hw, inv_mul_cancel₀ (pow_ne_zero p.natDegree hr.ne')]
theorem length_scaleRoots_level (p : ℂ[X]) (r : ℝ) (hr : 0 < r) :
    length (p.scaleRoots ((r : ℂ)⁻¹)) =
      ENNReal.ofReal r⁻¹ * μH[1] {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
  rw [length, scaleRoots_lemniscate_level p r hr]
  change μH[1] ((r : ℂ)⁻¹ • {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree}) = _
  rw [Measure.hausdorffMeasure_smul₀ zero_le_one
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))]
  simp only [NNReal.rpow_one, NNReal.smul_def, smul_eq_mul]
  congr 1
  apply NNReal.eq
  simp only [coe_nnnorm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)]
class CLSH : Prop where
  out : ∀ p : ℂ[X], p.Monic → 0 < p.natDegree → Continuous (fun t : ℂ => length (p.scaleRoots t))
theorem continuous_length_scaleRoots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) [h : CLSH] :
    Continuous (fun t : ℂ => length (p.scaleRoots t)) := h.out p hp hn
end EHP
end
section
open Filter Set
open scoped Topology BigOperators ENNReal
namespace EHP
theorem ennreal_nonnegative_series_boundary (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (L : ℝ → ℝ≥0∞) (b : ℝ≥0∞) (hlim : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 b))
    (heq : ∀ t : ℝ, 0 < t → t < 1 →
      L t = ∑' k : ℕ, ENNReal.ofReal (a k * t ^ (2 * k))) :
    b = ∑' k : ℕ, ENNReal.ofReal (a k) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  apply le_antisymm
  · apply le_of_tendsto hlim
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    rw [heq t ht ht1]
    apply ENNReal.tsum_le_tsum
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right (ha k) (pow_le_one₀ ht.le (show t ≤ 1 from ht1.le))
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    have hs : Tendsto (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k)))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ S, ENNReal.ofReal (a k))) := by
      have hc : Continuous (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k))) :=
        continuous_finset_sum S (fun k _ =>
          ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow (2 * k))))
      simpa only [one_pow, mul_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto hs hlim
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    rw [heq t ht ht1]
    exact ENNReal.sum_le_tsum S
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real BigOperators
namespace EHP
theorem length_scaleRoots_eq_exterior_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    length (p.scaleRoots (t : ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖exteriorJacobian g z‖) 0 t) := by
  have hscale := length_scaleRoots_level p t⁻¹ (inv_pos.mpr ht)
  simp only [Complex.ofReal_inv, inv_inv] at hscale
  rw [hscale, exterior_level_length_eq_mean p hp hn hcv g hg0 hga hg t⁻¹
    ((one_lt_inv₀ ht).mpr ht1), inv_inv, ← ENNReal.ofReal_mul ht.le]
  congr 1
  field_simp
theorem length_scaleRoots_eq_exterior_series (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    length (p.scaleRoots (t : ℂ)) = ∑' k : ℕ, ENNReal.ofReal
      ((2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2) * t ^ (2 * k)) := by
  rw [length_scaleRoots_eq_exterior_mean p hp hn hcv g hg0 hga hg t ht ht1]
  have hs := (square_root_circle_parseval (exteriorJacobian g) H 1 t ht ht1 hHa hH).mul_left
    (2 * Real.pi)
  have he : (∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * (‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * t ^ (2 * k)))) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖exteriorJacobian g z‖) 0 t) := by
    rw [← hs.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable).symm
  simpa only [mul_assoc] using he.symm
theorem exterior_length_parseval (p : ℂ[X]) [CLSH] (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    length p = ∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2) := by
  apply ennreal_nonnegative_series_boundary
    (fun k => 2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2)
    (fun k => by positivity) (fun t : ℝ => length (p.scaleRoots (t : ℂ))) (length p)
  · have hc := (continuous_length_scaleRoots p hp hn).comp Complex.continuous_ofReal
    simpa only [Function.comp_def, Complex.ofReal_one, scaleRoots_one] using
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · exact length_scaleRoots_eq_exterior_series p hp hn hcv g hg0 hga hg H hHa hH
end EHP
end
section
open Finset Complex AddChar
open scoped BigOperators ComplexConjugate
namespace EHP
variable (m : ℕ) [NeZero m]
theorem sum_stdAddChar_mul (r : ZMod m) :
    (∑ ν : ZMod m, ZMod.stdAddChar (r * ν)) = if r = 0 then (m : ℂ) else 0 := by
  split_ifs with hr
  · simp only [hr, zero_mul, map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hr)
theorem sum_stdAddChar_mul_conj (r s : ZMod m) :
    (∑ ν : ZMod m, ZMod.stdAddChar (r * ν) * conj (ZMod.stdAddChar (s * ν))) =
      if r = s then (m : ℂ) else 0 := by
  simp_rw [← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv, ← AddChar.map_sub_eq_div,
    ← sub_mul, sum_stdAddChar_mul, sub_eq_zero]
theorem finite_root_parseval (a : ZMod m → ℂ) :
    (∑ ν : ZMod m, ‖∑ r : ZMod m, a r * ZMod.stdAddChar (r * ν)‖ ^ 2) =
      (m : ℝ) * ∑ r : ZMod m, ‖a r‖ ^ 2 := by
  have hcomplex :
      (∑ ν : ZMod m, (∑ r : ZMod m, a r * ZMod.stdAddChar (r * ν)) *
        conj (∑ s : ZMod m, a s * ZMod.stdAddChar (s * ν))) =
          (m : ℂ) * ∑ r : ZMod m, a r * conj (a r) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ ν : ZMod m, ∑ r : ZMod m, ∑ s : ZMod m,
          a r * ZMod.stdAddChar (r * ν) * (conj (a s) * conj (ZMod.stdAddChar (s * ν)))) =
        ∑ r : ZMod m, ∑ s : ZMod m, a r * conj (a s) *
          (∑ ν : ZMod m, ZMod.stdAddChar (r * ν) * conj (ZMod.stdAddChar (s * ν))) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro s hs
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ν hν
            ring
      _ = _ := by
        simp_rw [sum_stdAddChar_mul_conj]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]
        apply Finset.sum_congr rfl
        intro r hr
        ring
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow] at hcomplex
  have H := congrArg Complex.re hcomplex
  simpa only [map_sum, Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] using H
end EHP
end
section
open Polynomial Complex Set Metric Filter
open scoped Topology BigOperators ENNReal NNReal
namespace EHP
theorem exterior_root_fiber_bijective (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (f : ℂ → ℂ) (hinj : InjOn f {w : ℂ | 1 < ‖w‖})
    (hpower : ∀ w, 1 < ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : 1 < ‖w‖) :
    ∃ e : ZMod p.natDegree ≃ (p.eval ⁻¹' {w ^ p.natDegree}),
      ∀ ν, (e ν).1 = f (w * ZMod.stdAddChar ν) := by
  classical
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hnorm (ν : ZMod p.natDegree) : ‖w * ZMod.stdAddChar ν‖ = ‖w‖ := by
    rw [norm_mul, AddChar.norm_apply, mul_one]
  have hpow (ν : ZMod p.natDegree) :
      (ZMod.stdAddChar ν : ℂ) ^ p.natDegree = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  let b : ZMod p.natDegree → (p.eval ⁻¹' {w ^ p.natDegree}) := fun ν =>
    ⟨f (w * ZMod.stdAddChar ν), by
      change p.eval (f (w * ZMod.stdAddChar ν)) = w ^ p.natDegree
      rw [hpower _ (by rwa [hnorm]), mul_pow, hpow, mul_one]⟩
  have hb : Function.Injective b := by
    intro ν μ he
    have hv := congrArg Subtype.val he
    change f (w * ZMod.stdAddChar ν) = f (w * ZMod.stdAddChar μ) at hv
    exact ZMod.injective_stdAddChar (mul_left_cancel₀ hw0
      (hinj (by change 1 < ‖w * ZMod.stdAddChar ν‖; rwa [hnorm])
        (by change 1 < ‖w * ZMod.stdAddChar μ‖; rwa [hnorm]) hv))
  have hreg : w ^ p.natDegree ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    change p.eval ζ = w ^ p.natDegree at he
    have H := hcv ζ hζ
    rw [he, norm_pow] at H
    exact (one_lt_pow₀ hw hn.ne').not_ge H
  let : Fintype (p.eval ⁻¹' {w ^ p.natDegree}) := (fiber_finite p hn _).fintype
  have hcard : Fintype.card (ZMod p.natDegree) =
      Fintype.card (p.eval ⁻¹' {w ^ p.natDegree}) := by
    rw [ZMod.card, Set.fintypeCard_eq_ncard]
    exact (regular_fiber_ncard p hn _ hreg).symm
  let e := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨hb, hcard⟩)
  exact ⟨e, fun _ => rfl⟩
theorem exterior_inverse_speed_root_sum (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (hp : p.Monic) (w : ℂ) (hw : 1 < ‖w‖) :
    inverseSpeed p (w ^ p.natDegree) = ENNReal.ofReal
      ((∑ ν : ZMod p.natDegree, ‖H ((w * ZMod.stdAddChar ν)⁻¹)‖ ^ 2) /
        ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1))) := by
  classical
  let f := inverseFromMultiplier g
  have hpower := inverseFromMultiplier_power p g hg
  obtain ⟨e, he⟩ := exterior_root_fiber_bijective p hn hcv f
    (inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg) hpower w hw
  have hd (s : ℂ) (hs : 1 < ‖s‖) :
      p.derivative.eval (f s) * exteriorJacobian g s⁻¹ =
        (p.natDegree : ℂ) * s ^ (p.natDegree - 1) := by
    have hc := (p.hasDerivAt (f s)).comp s (inverseFromMultiplier_hasDerivAt g hga s hs)
    have hpw : (fun u => p.eval (f u)) =ᶠ[𝓝 s] (fun u : ℂ => u ^ p.natDegree) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hs] with u hu
      exact hpower u hu
    simpa only [Function.comp_def, mul_one, id_eq] using
      hc.unique (((hasDerivAt_id s).pow p.natDegree).congr_of_eventuallyEq hpw)
  have hterm (ν : ZMod p.natDegree) :
      (‖p.derivative.eval (f (w * ZMod.stdAddChar ν))‖₊ : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (‖H ((w * ZMod.stdAddChar ν)⁻¹)‖ ^ 2 /
          ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1))) := by
    let s : ℂ := w * ZMod.stdAddChar ν
    have hsn : ‖s‖ = ‖w‖ := by simp only [s, norm_mul, AddChar.norm_apply, mul_one]
    have hs : 1 < ‖s‖ := by rwa [hsn]
    have ht : s⁻¹ ∈ ball (0 : ℂ) 1 := by
      simp only [mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_one₀ (zero_lt_one.trans hs)).mpr hs
    have heq := congrArg norm (hd s hs)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, ← hH _ ht, norm_pow, hsn] at heq
    have hden : 0 < (p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1) := by positivity
    have hdz : 0 < ‖p.derivative.eval (f s)‖ := by
      have Hpos : 0 < ‖p.derivative.eval (f s)‖ * ‖H s⁻¹‖ ^ 2 := by rwa [heq]
      exact (mul_pos_iff.mp Hpos).resolve_right (by
        intro hh
        exact (norm_nonneg _).not_gt hh.1) |>.1
    have hv : ‖p.derivative.eval (f s)‖⁻¹ =
        ‖H s⁻¹‖ ^ 2 / ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1)) := by
      apply (eq_div_iff hden.ne').mpr
      rw [← heq]
      field_simp
    rw [← ENNReal.ofReal_coe_nnreal]
    change (ENNReal.ofReal ‖p.derivative.eval (f s)‖)⁻¹ =
      ENNReal.ofReal (‖H s⁻¹‖ ^ 2 /
        ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1)))
    rw [← ENNReal.ofReal_inv_of_pos hdz, hv]
  rw [inverseSpeed, ← e.tsum_eq]
  simp only [he, hterm, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_div]
end EHP
end
section
open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators
namespace EHP
theorem inverseSpeed_eq_indicator_sum (p : ℂ[X]) (w : ℂ) :
    inverseSpeed p w = ∑' z : ℂ,
      if p.eval z = w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold inverseSpeed
  simpa only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff] using
    (tsum_subtype (p.eval ⁻¹' {w}) (fun z : ℂ => (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹))
theorem inverseSpeed_square (p : ℂ[X]) (w : ℂ) (hw : w ≠ 0) :
    inverseSpeed (p^2) (w^2) =
      (ENNReal.ofReal (2*‖w‖))⁻¹ * (inverseSpeed p w + inverseSpeed p (-w)) := by
  classical
  have hneq : w ≠ -w := by
    intro h
    have hz : (2 : ℂ)*w = 0 := by linear_combination h
    exact hw ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hterm (z : ℂ) :
      (if (p^2).eval z = w^2 then (‖(p^2).derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0) =
        (ENNReal.ofReal (2*‖w‖))⁻¹ *
          ((if p.eval z = w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0) +
           (if p.eval z = -w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0)) := by
    have hder : (‖(p^2).derivative.eval z‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (2*‖p.eval z‖) * (‖p.derivative.eval z‖₊ : ℝ≥0∞) := by
      simp only [derivative_sq, eval_mul, eval_C, nnnorm_mul, ENNReal.coe_mul]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
      simp only [coe_nnnorm, norm_ofNat]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    by_cases hpos : p.eval z = w
    · have hneg : p.eval z ≠ -w := fun h => hneq (hpos.symm.trans h)
      simp only [eval_pow, hpos, ite_true, hneq, ite_false, add_zero]
      rw [hder, hpos, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
        (Or.inl ENNReal.ofReal_ne_top)]
    · by_cases hneg : p.eval z = -w
      · have hpow : (p^2).eval z = w^2 := by simp [hneg]
        simp only [hpow, ite_true, hneg, hneq.symm, ite_false, zero_add]
        rw [hder, hneg, norm_neg, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
          (Or.inl ENNReal.ofReal_ne_top)]
      · have hpow : (p^2).eval z ≠ w^2 := by
          intro he
          have he' : (p.eval z)^2 = w^2 := by simpa only [eval_pow] using he
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with hh | hh
          · exact hpos hh
          · exact hneg hh
        simp only [hpow, hpos, hneg, ite_false, zero_add, mul_zero]
  simp only [inverseSpeed_eq_indicator_sum, hterm, ENNReal.tsum_mul_left, ENNReal.tsum_add]
theorem square_critical_values_bound (p : ℂ[X])
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∀ ζ, IsCriticalPoint (p^2) ζ → ‖(p^2).eval ζ‖ ≤ 1 := by
  intro ζ hζ
  change (p^2).derivative.eval ζ = 0 at hζ
  simp only [derivative_sq, eval_mul, eval_C, mul_eq_zero] at hζ
  rcases hζ with (h | h) | h
  · norm_num at h
  · simp [h]
  · rw [eval_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hcv ζ h)
theorem homogenized_square_eq (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial (p^2)) t y =
      (bivariateEval (homogenizedPolynomial p) t y)^2 := by
  rw [homogenizedPolynomial_eval, homogenizedPolynomial_eval, pow_scaleRoots_of_isReduced, eval_pow]
end EHP
end
section
open Filter
open scoped Topology BigOperators
namespace EHP
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem norm_sum_smul_sq_le (u : ℕ → V) (a : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ k ∈ s, a k • u k‖ ^ 2 ≤
      (∑ k ∈ s, ‖u k‖ ^ 2) * ∑ k ∈ s, ‖a k‖ ^ 2 := by
  have ht : ‖∑ k ∈ s, a k • u k‖ ≤ ∑ k ∈ s, ‖u k‖ * ‖a k‖ := by
    simpa only [norm_smul, mul_comm] using norm_sum_le s (fun k => a k • u k)
  have hp : (0 : ℝ) ≤ ∑ k ∈ s, ‖u k‖ * ‖a k‖ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hp |>.mpr ht).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun k => ‖u k‖) (fun k => ‖a k‖))
theorem norm_hasSum_smul_sq_le (u : ℕ → V) (a : ℕ → ℂ) (v : V)
    (hu : Summable (fun k => ‖u k‖ ^ 2))
    (ha : Summable (fun k => ‖a k‖ ^ 2))
    (hv : HasSum (fun k => a k • u k) v) :
    ‖v‖ ^ 2 ≤ (∑' k, ‖u k‖ ^ 2) * ∑' k, ‖a k‖ ^ 2 := by
  apply le_of_tendsto (hv.tendsto_sum_nat.norm.pow 2)
  apply Filter.Eventually.of_forall
  intro N
  refine (norm_sum_smul_sq_le u a (Finset.range N)).trans ?_
  exact mul_le_mul
    (hu.sum_le_tsum _ (fun k _ => sq_nonneg _))
    (ha.sum_le_tsum _ (fun k _ => sq_nonneg _))
    (Finset.sum_nonneg fun k _ => sq_nonneg _)
    (tsum_nonneg fun k => sq_nonneg _)
theorem norm_sq_change_le_of_energy (u v : V) (M e : ℝ)
    (he : 0 ≤ e) (hm : ‖u‖ ^ 2 ≤ M)
    (hchange : ‖v - u‖ ≤ e * Real.sqrt (M - ‖u‖ ^ 2)) :
    ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ M * (e + e ^ 2) := by
  have hM : 0 ≤ M := (sq_nonneg _).trans hm
  have hs := Real.sq_sqrt (sub_nonneg.mpr hm)
  have hs0 := Real.sqrt_nonneg (M - ‖u‖ ^ 2)
  have htri : ‖v‖ ≤ ‖u‖ + e * Real.sqrt (M - ‖u‖ ^ 2) := by
    calc
      ‖v‖ = ‖u + (v - u)‖ := by congr 1; abel
      _ ≤ ‖u‖ + ‖v - u‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (le_refl _) hchange
  have htri2 : ‖v‖ ^ 2 ≤ (‖u‖ + e * Real.sqrt (M - ‖u‖ ^ 2)) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  have hamgm : 2 * ‖u‖ * Real.sqrt (M - ‖u‖ ^ 2) ≤ M := by
    nlinarith [sq_nonneg (‖u‖ - Real.sqrt (M - ‖u‖ ^ 2))]
  have hcross := mul_le_mul_of_nonneg_left hamgm he
  have htail := mul_nonneg (sq_nonneg e) (sq_nonneg ‖u‖)
  nlinarith [sq_nonneg (e * Real.sqrt (M - ‖u‖ ^ 2))]
theorem norm_power_series_sub_constant_le (u : ℕ → V) (z : ℂ) (v : V) (M : ℝ)
    (hz : ‖z‖ < 1) (hu : Summable (fun k => ‖u k‖ ^ 2))
    (hM : (∑' k, ‖u k‖ ^ 2) ≤ M)
    (hv : HasSum (fun k => z ^ k • u k) v) :
    ‖v - u 0‖ ≤ ‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2) * Real.sqrt (M - ‖u 0‖ ^ 2) := by
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hd : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr hz2
  have hsplit := hu.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hsplit
  have htail : (∑' k : ℕ, ‖u (k + 1)‖ ^ 2) ≤ M - ‖u 0‖ ^ 2 := by linarith
  have htail0 : 0 ≤ ∑' k : ℕ, ‖u (k + 1)‖ ^ 2 := tsum_nonneg fun k => sq_nonneg _
  have hm : 0 ≤ M - ‖u 0‖ ^ 2 := htail0.trans htail
  have hv' : HasSum (fun k : ℕ => z ^ (k + 1) • u (k + 1)) (v - u 0) := by
    simpa only [Finset.sum_range_one, pow_zero, one_smul] using
      (hasSum_nat_add_iff' 1).mpr hv
  have he (k : ℕ) : ‖z ^ (k + 1)‖ ^ 2 = ‖z‖ ^ 2 * (‖z‖ ^ 2) ^ k := by
    rw [norm_pow, pow_right_comm, pow_succ, mul_comm]
  have ha : HasSum (fun k : ℕ => ‖z ^ (k + 1)‖ ^ 2)
      (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2)⁻¹) := by
    simpa only [he] using
      (hasSum_geometric_of_lt_one (sq_nonneg ‖z‖) hz2).mul_left (‖z‖ ^ 2)
  have hsq := norm_hasSum_smul_sq_le (fun k => u (k + 1))
    (fun k => z ^ (k + 1)) (v - u 0) ((summable_nat_add_iff 1).mpr hu) ha.summable hv'
  rw [ha.tsum_eq] at hsq
  have hsq' : ‖v - u 0‖ ^ 2 ≤
      (M - ‖u 0‖ ^ 2) * (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2)⁻¹) :=
    hsq.trans (mul_le_mul_of_nonneg_right htail (by positivity))
  have hrhs : (‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2) * Real.sqrt (M - ‖u 0‖ ^ 2)) ^ 2 =
      (M - ‖u 0‖ ^ 2) * (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2)⁻¹) := by
    rw [mul_pow, div_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hm]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rwa [hrhs]
theorem norm_sq_change_of_power_series (u : ℕ → V) (z : ℂ) (v : V) (M : ℝ)
    (hz : ‖z‖ < 1) (hu : Summable (fun k => ‖u k‖ ^ 2))
    (hM : (∑' k, ‖u k‖ ^ 2) ≤ M)
    (hv : HasSum (fun k => z ^ k • u k) v) :
    ‖v‖ ^ 2 - ‖u 0‖ ^ 2 ≤ M *
      (‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2) + (‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2) := by
  apply norm_sq_change_le_of_energy (u 0) v M _ (by positivity)
  · exact (hu.le_tsum 0 (fun k _ => sq_nonneg _)).trans hM
  · exact norm_power_series_sub_constant_le u z v M hz hu hM hv
end EHP
end
section
open Complex Filter Set
open scoped Topology BigOperators
namespace EHP
def linearTailWeight (q x : ℝ) (k : ℕ) : ℝ := q ^ (k+1) / (2 * (k+1 : ℕ) - x)
theorem linearTailWeight_nonneg (q x : ℝ) (hq : 0 ≤ q) (hx : x < 2) (k : ℕ) :
    0 ≤ linearTailWeight q x k := by
  have hk : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  exact div_nonneg (pow_nonneg hq _) (by linarith)
theorem linearTailWeight_le (q x : ℝ) (hq : 0 ≤ q) (hx : x < 2) (k : ℕ) :
    linearTailWeight q x k ≤ (q / (2-x)) * q ^ k := by
  have hk : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hden : 0 < 2-x := by linarith
  calc
    linearTailWeight q x k ≤ q ^ (k+1) / (2-x) :=
      div_le_div_of_nonneg_left (pow_nonneg hq _) hden (by linarith)
    _ = _ := by rw [pow_succ]; ring
theorem linear_tail_series_bound (u : ℕ → ℂ) (q x E : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hx : x < 2)
    (hu : Summable (fun k => ‖u k‖ ^ 2)) (hE : (∑' k, ‖u k‖ ^ 2) ≤ E) :
    Summable (fun k => (linearTailWeight q x k : ℂ) * u k) ∧
      ‖∑' k, (linearTailWeight q x k : ℂ) * u k‖ ≤
        Real.sqrt E * q / ((2-x) * Real.sqrt (1-q^2)) := by
  have hE0 : 0 ≤ E := (tsum_nonneg fun k => sq_nonneg ‖u k‖).trans hE
  have huBound (k : ℕ) : ‖u k‖ ≤ Real.sqrt E :=
    (Real.le_sqrt (norm_nonneg _) hE0).mpr
      ((hu.le_tsum k (fun j _ => sq_nonneg ‖u j‖)).trans hE)
  have hx0 : 0 < 2-x := by linarith
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hden : 0 < 1-q^2 := by linarith
  let a : ℕ → ℂ := fun k => (linearTailWeight q x k : ℂ)
  have haNorm (k : ℕ) : ‖a k‖ = linearTailWeight q x k := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (linearTailWeight_nonneg q x hq0 hx k)]
  have hterms : Summable (fun k => a k * u k) := by
    apply ((summable_geometric_of_lt_one hq0 hq1).mul_left
      ((q / (2-x)) * Real.sqrt E)).of_norm_bounded
    intro k
    rw [norm_mul, haNorm]
    calc
      linearTailWeight q x k * ‖u k‖ ≤ (q / (2-x) * q^k) * Real.sqrt E :=
        mul_le_mul (linearTailWeight_le q x hq0 hx k) (huBound k)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have haMajor := (hasSum_geometric_of_lt_one (sq_nonneg q) hq2).mul_left
    ((q / (2-x)) ^ 2)
  have haLe (k : ℕ) : ‖a k‖ ^ 2 ≤ (q / (2-x)) ^ 2 * (q^2)^k := by
    rw [haNorm]
    calc
      linearTailWeight q x k ^ 2 ≤ (q / (2-x) * q^k)^2 :=
        (sq_le_sq₀ (linearTailWeight_nonneg q x hq0 hx k) (by positivity)).mpr
          (linearTailWeight_le q x hq0 hx k)
      _ = _ := by rw [mul_pow, pow_right_comm]
  have ha : Summable (fun k => ‖a k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) haLe haMajor.summable
  have haSum : (∑' k, ‖a k‖ ^ 2) ≤ (q / (2-x))^2 / (1-q^2) := by
    calc
      _ ≤ ∑' k : ℕ, (q / (2-x)) ^ 2 * (q^2)^k :=
        ha.tsum_le_tsum haLe haMajor.summable
      _ = _ := by rw [haMajor.tsum_eq]; simp only [div_eq_mul_inv]
  have hnorm := norm_hasSum_smul_sq_le u a (∑' k, a k * u k) hu ha
    (by simpa only [smul_eq_mul] using hterms.hasSum)
  have hbound : ‖∑' k, a k * u k‖ ^ 2 ≤ E * ((q / (2-x))^2 / (1-q^2)) :=
    hnorm.trans (mul_le_mul hE haSum (tsum_nonneg fun k => sq_nonneg _) hE0)
  have hsquare : (Real.sqrt E * q / ((2-x) * Real.sqrt (1-q^2))) ^ 2 =
      E * ((q / (2-x))^2 / (1-q^2)) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hE0, Real.sq_sqrt hden.le, div_pow]
    field_simp
  refine ⟨hterms, ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rwa [hsquare]
theorem linear_tail_series_analytic (u : ℕ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (q x B : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hx : x < 2)
    (ha : ∀ k, AnalyticOnNhd ℂ (u k) U)
    (hb : ∀ k β, β ∈ U → ‖u k β‖ ≤ B) :
    AnalyticOnNhd ℂ (fun β => ∑' k, (linearTailWeight q x k : ℂ) * u k β) U := by
  have hs := (summable_geometric_of_lt_one hq0 hq1).mul_left ((q / (2-x)) * B)
  have hd : ∀ k, DifferentiableOn ℂ (fun β => (linearTailWeight q x k : ℂ) * u k β) U :=
    fun k => (analyticOnNhd_const.mul (ha k)).differentiableOn
  apply (differentiableOn_tsum_of_summable_norm hs hd hU _).analyticOnNhd hU
  intro k β hβ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (linearTailWeight_nonneg q x hq0 hx k)]
  calc
    linearTailWeight q x k * ‖u k β‖ ≤ (q / (2-x) * q^k) * B :=
      mul_le_mul (linearTailWeight_le q x hq0 hx k) (hb k β hβ)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring
end EHP
end
section
open Finset Complex
open scoped BigOperators
namespace EHP
variable (m : ℕ) [NeZero m]
theorem finite_root_weighted_energy (s : Finset ℕ) (u a : ℕ → ℂ) (B : ℝ)
    (hclass : ∀ r : ZMod m, (∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖a j‖ ^ 2) ≤ B) :
    (∑ ν : ZMod m, ‖∑ j ∈ s, u j * a j * ZMod.stdAddChar ((j : ZMod m) * ν)‖ ^ 2) ≤
      (m : ℝ) * B * ∑ j ∈ s, ‖u j‖ ^ 2 := by
  classical
  let b : ZMod m → ℂ := fun r => ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), u j * a j
  have hgroup (ν : ZMod m) : (∑ r : ZMod m, b r * ZMod.stdAddChar (r * ν)) =
      ∑ j ∈ s, u j * a j * ZMod.stdAddChar ((j : ZMod m) * ν) := by
    simp only [b, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp
  have hp := finite_root_parseval m b
  simp_rw [hgroup] at hp
  have hbound (r : ZMod m) : ‖b r‖ ^ 2 ≤
      B * ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2 := by
    have H := norm_sum_smul_sq_le u a (s.filter (fun j : ℕ => (j : ZMod m) = r))
    have H' : ‖b r‖ ^ 2 ≤
        (∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2) *
          ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖a j‖ ^ 2 := by
      simpa only [b, smul_eq_mul, mul_comm] using H
    exact H'.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hclass r)
        (Finset.sum_nonneg (fun j hj => sq_nonneg ‖u j‖)))
  have hsum : (∑ r : ZMod m, ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2) =
      ∑ j ∈ s, ‖u j‖ ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  rw [hp]
  calc
    (m : ℝ) * ∑ r : ZMod m, ‖b r‖ ^ 2 ≤
        (m : ℝ) * ∑ r : ZMod m, B * ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => hbound r)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, hsum]; ring
theorem geometric_residue_weight_bound (s : Finset ℕ) (r : ZMod m)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ k ∈ s.filter (fun k : ℕ => (k : ZMod m) = r), q ^ (2 * (k + 2))) ≤
      q ^ 4 / (1 - q ^ (2 * m)) := by
  classical
  let S := s.filter (fun k : ℕ => (k : ZMod m) = r)
  have hinj : Set.InjOn (fun k => k / m) S := by
    intro j hj k hk he
    change j / m = k / m at he
    have hcast : (j : ZMod m) = k := (Finset.mem_filter.mp hj).2.trans
      (Finset.mem_filter.mp hk).2.symm
    have hmod : j % m = k % m := (ZMod.natCast_eq_natCast_iff' j k m).mp hcast
    calc
      j = j % m + m * (j / m) := (Nat.mod_add_div j m).symm
      _ = k % m + m * (k / m) := by rw [hmod, he]
      _ = k := Nat.mod_add_div k m
  have hpoint (k : ℕ) : q ^ (2 * (k + 2)) ≤ q ^ 4 * (q ^ (2 * m)) ^ (k / m) := by
    have hexp : 4 + 2 * m * (k / m) ≤ 2 * (k + 2) := by
      have H := Nat.mul_div_le k m
      rw [Nat.mul_assoc]
      omega
    calc
      q ^ (2 * (k + 2)) ≤ q ^ (4 + 2 * m * (k / m)) :=
        pow_le_pow_of_le_one hq0 hq1.le hexp
      _ = _ := by rw [pow_add, pow_mul]
  have hqm : q ^ (2 * m) < 1 := pow_lt_one₀ hq0 hq1 (by have := NeZero.pos m; omega)
  have hg := hasSum_geometric_of_lt_one (pow_nonneg hq0 (2 * m)) hqm
  calc
    (∑ k ∈ S, q ^ (2 * (k + 2))) ≤ ∑ k ∈ S, q ^ 4 * (q ^ (2 * m)) ^ (k / m) :=
      Finset.sum_le_sum (fun k hk => hpoint k)
    _ = q ^ 4 * ∑ k ∈ S.image (fun k => k / m), (q ^ (2 * m)) ^ k := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ q ^ 4 * (1 - q ^ (2 * m))⁻¹ :=
      mul_le_mul_of_nonneg_left (by
        rw [← hg.tsum_eq]
        exact hg.summable.sum_le_tsum _ (fun k _ => pow_nonneg (pow_nonneg hq0 _) _))
        (pow_nonneg hq0 4)
    _ = _ := by rw [div_eq_mul_inv]
end EHP
end
section
open Finset Complex Filter
open scoped BigOperators Topology
namespace EHP
theorem root_series_energy_bound (m : ℕ) [NeZero m] (u : ℕ → ℂ)
    (v : ZMod m → ℂ) (q E : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu : Summable (fun k => ‖u k‖ ^ 2)) (hE : (∑' k, ‖u k‖ ^ 2) ≤ E)
    (hv : ∀ ν : ZMod m, HasSum
      (fun k => u k * ((q ^ (k + 2) : ℝ) : ℂ) * ZMod.stdAddChar ((k : ZMod m) * ν)) (v ν)) :
    (∑ ν : ZMod m, ‖v ν‖ ^ 2) ≤ (m : ℝ) * E * q ^ 4 / (1 - q ^ (2 * m)) := by
  classical
  have hqm : q ^ (2 * m) < 1 := pow_lt_one₀ hq0 hq1 (by have := NeZero.pos m; omega)
  have hd : 0 < 1 - q ^ (2 * m) := sub_pos.mpr hqm
  have hlim : Tendsto (fun N => ∑ ν : ZMod m,
      ‖∑ k ∈ Finset.range N, u k * ((q ^ (k + 2) : ℝ) : ℂ) *
        ZMod.stdAddChar ((k : ZMod m) * ν)‖ ^ 2) atTop
      (𝓝 (∑ ν : ZMod m, ‖v ν‖ ^ 2)) :=
    tendsto_finsetSum _ (fun ν _ => (hv ν).tendsto_sum_nat.norm.pow 2)
  apply le_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro N
  have hweight (r : ZMod m) :
      (∑ k ∈ (Finset.range N).filter (fun k : ℕ => (k : ZMod m) = r),
        ‖((q ^ (k + 2) : ℝ) : ℂ)‖ ^ 2) ≤ q ^ 4 / (1 - q ^ (2 * m)) := by
    have H := geometric_residue_weight_bound m (Finset.range N) r q hq0 hq1
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 _),
      ← pow_mul, Nat.mul_comm] using H
  have H := finite_root_weighted_energy m (Finset.range N) u
    (fun k => ((q ^ (k + 2) : ℝ) : ℂ)) _ hweight
  refine H.trans ?_
  calc
    (m : ℝ) * (q ^ 4 / (1 - q ^ (2 * m))) * ∑ k ∈ Finset.range N, ‖u k‖ ^ 2 ≤
        (m : ℝ) * (q ^ 4 / (1 - q ^ (2 * m))) * E :=
      mul_le_mul_of_nonneg_left ((hu.sum_le_tsum _ (fun k _ => sq_nonneg _)).trans hE)
        (by positivity)
    _ = _ := by ring
end EHP
end
section
open Polynomial Complex Metric Filter Set
open scoped Topology BigOperators NNReal ENNReal
namespace EHP
theorem analytic_taylor_hasSum_on_disk (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (z : ℂ) (hz : ‖z‖ < r) :
    HasSum (fun k : ℕ => z ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ))) (f z) := by
  have hrad : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.le
  have hs := (show DifferentiableOn ℂ f (closedBall (0 : ℂ) (r.toNNReal : ℝ)) by
    simpa only [hrad] using hf.differentiableOn).hasFPowerSeriesOnBall
      (by exact_mod_cast (show (0 : ℝ) < (r.toNNReal : ℝ) by rwa [hrad]))
  have h0 := (hf 0 (mem_closedBall_self hr.le)).hasFPowerSeriesAt
  have he := hs.hasFPowerSeriesAt.eq_formalMultilinearSeries h0
  rw [he] at hs
  have H := hs.hasSum_sub (y := z) (by
    rw [Metric.eball_coe]
    simpa only [mem_ball, dist_zero_right, hrad] using hz)
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using H
def seriesPerturbationFactor (q : ℝ) : ℝ :=
  q / Real.sqrt (1 - q ^ 2) + (q / Real.sqrt (1 - q ^ 2)) ^ 2
theorem seriesPerturbationFactor_nonneg (q : ℝ) (hq : 0 ≤ q) :
    0 ≤ seriesPerturbationFactor q := by unfold seriesPerturbationFactor; positivity
theorem analytic_square_norm_change_le_mean (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (z : ℂ) (hz : ‖z‖ < r) :
    ‖f z‖ ^ 2 - ‖f 0‖ ^ 2 ≤
      Real.circleAverage (fun w => ‖f w‖ ^ 2) 0 r * seriesPerturbationFactor (‖z‖ / r) := by
  let u : ℕ → ℂ := fun k => (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ))
  have hu (k : ℕ) : ‖u k‖ ^ 2 =
      ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k) := by
    dsimp only [u]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    rw [← pow_mul]
    ring
  have hp := analytic_circle_parseval f r hr hf
  have hp' : HasSum (fun k : ℕ => ‖u k‖ ^ 2)
      (Real.circleAverage (fun w => ‖f w‖ ^ 2) 0 r) := by simpa only [hu] using hp
  have hnr : ‖z / (r : ℂ)‖ = ‖z‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hz' : ‖z / (r : ℂ)‖ < 1 := by rw [hnr, div_lt_one hr]; exact hz
  have hsum : HasSum (fun k => (z / (r : ℂ)) ^ k • u k) (f z) := by
    convert! analytic_taylor_hasSum_on_disk f r hr hf z hz using 1
    ext k
    dsimp only [u]
    simp only [smul_eq_mul, div_pow]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have H := norm_sq_change_of_power_series u (z / (r : ℂ)) (f z)
    (Real.circleAverage (fun w => ‖f w‖ ^ 2) 0 r) hz' hp'.summable hp'.tsum_eq.le hsum
  have hu0 : u 0 = f 0 := by simp [u]
  simpa only [hu0, hnr, seriesPerturbationFactor] using H
end EHP
end
section
open Complex Metric Set Filter
open scoped Topology BigOperators
namespace EHP
theorem analytic_root_energy_bound (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0) (q E : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k + 2) H 0 / ((k + 2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k + 2) H 0 /
      ((k + 2).factorial : ℂ)‖ ^ 2) ≤ E) :
    (∑ ν : ZMod m, ‖H ((q : ℂ) * ZMod.stdAddChar ν) - 1‖ ^ 2) ≤
      (m : ℝ) * E * q ^ 4 / (1 - q ^ (2 * m)) := by
  let a : ℕ → ℂ := fun k => iteratedDeriv k H 0 / (k.factorial : ℂ)
  have ha0 : a 0 = 1 := by simp [a, hH0]
  have ha1 : a 1 = 0 := by simp [a, iteratedDeriv_one, hH1]
  let v : ZMod m → ℂ := fun ν =>
    (H ((q : ℂ) * ZMod.stdAddChar ν) - 1) / ZMod.stdAddChar ν ^ 2
  have hv (ν : ZMod m) : HasSum
      (fun k => a (k + 2) * ((q ^ (k + 2) : ℝ) : ℂ) *
        ZMod.stdAddChar ((k : ZMod m) * ν)) (v ν) := by
    have hc : ‖(ZMod.stdAddChar ν : ℂ)‖ = 1 := AddChar.norm_apply _ _
    have hc0 : (ZMod.stdAddChar ν : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hc
      norm_num at hc
    obtain ⟨r, hqr, hr1⟩ := exists_between hq1
    have hr : 0 < r := lt_of_le_of_lt hq0 hqr
    have hnorm : ‖(q : ℂ) * ZMod.stdAddChar ν‖ = q := by
      rw [norm_mul, hc, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    have hs := analytic_taylor_hasSum_on_disk H r hr
      (hHa.mono (closedBall_subset_ball hr1)) ((q : ℂ) * ZMod.stdAddChar ν)
      (by rwa [hnorm])
    change HasSum (fun k => ((q : ℂ) * ZMod.stdAddChar ν) ^ k * a k)
      (H ((q : ℂ) * ZMod.stdAddChar ν)) at hs
    have ht := (hasSum_nat_add_iff' 2).mpr hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha0, ha1,
      pow_zero, mul_one, mul_zero, zero_add, add_zero] at ht
    have hd := ht.div_const (ZMod.stdAddChar ν ^ 2)
    convert! hd using 1
    ext k
    have hchar : ZMod.stdAddChar ((k : ZMod m) * ν) =
        (ZMod.stdAddChar ν : ℂ) ^ k := by
      simpa only [nsmul_eq_mul] using AddChar.map_nsmul_eq_pow ZMod.stdAddChar k ν
    simp only [hchar, Complex.ofReal_pow, Complex.ofReal_mul, mul_pow, pow_add]
    field_simp
  have hb := root_series_energy_bound m (fun k => a (k + 2)) v q E
    hq0 hq1 hu hE hv
  have hn (ν : ZMod m) : ‖v ν‖ = ‖H ((q : ℂ) * ZMod.stdAddChar ν) - 1‖ := by
    simp only [v, norm_div, norm_pow, AddChar.norm_apply, one_pow, div_one]
  simpa only [hn] using hb
end EHP
end
section
open Complex Metric Set Filter
open scoped Topology BigOperators
namespace EHP
theorem analytic_root_average_hasSum (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => q ^ (m*k) *
      (iteratedDeriv (m*k) H 0 / ((m*k).factorial : ℂ)))
      ((∑ ν : ZMod m, H (q * ZMod.stdAddChar ν)) / (m : ℂ)) := by
  classical
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)
  obtain ⟨r, hqr, hr1⟩ := exists_between hq
  have hr : 0 < r := (norm_nonneg q).trans_lt hqr
  have hs (ν : ZMod m) : HasSum (fun j => (q * ZMod.stdAddChar ν)^j * a j)
      (H (q * ZMod.stdAddChar ν)) := by
    apply analytic_taylor_hasSum_on_disk H r hr
      (hHa.mono (closedBall_subset_ball hr1))
    simpa only [norm_mul, AddChar.norm_apply, mul_one] using hqr
  have hsum := (hasSum_sum (s := Finset.univ) (fun ν _ => hs ν)).div_const (m : ℂ)
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hc (j : ℕ) (ν : ZMod m) : ZMod.stdAddChar ν ^ j =
      ZMod.stdAddChar ((j : ZMod m) * ν) := by
    simpa only [nsmul_eq_mul] using (AddChar.map_nsmul_eq_pow ZMod.stdAddChar j ν).symm
  have he (j : ℕ) :
      (∑ ν : ZMod m, (q * ZMod.stdAddChar ν)^j * a j) / (m : ℂ) =
        if m ∣ j then q^j * a j else 0 := by
    have hsum' : (∑ ν : ZMod m, (q * ZMod.stdAddChar ν)^j * a j) =
        (q^j * a j) * ∑ ν : ZMod m, ZMod.stdAddChar ((j : ZMod m) * ν) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν hν
      rw [mul_pow, hc]
      ring
    rw [hsum', sum_stdAddChar_mul]
    simp only [ZMod.natCast_eq_zero_iff]
    split_ifs <;> simp [hm]
  have hf : HasSum (fun j : ℕ => if m ∣ j then q^j * a j else 0)
      ((∑ ν : ZMod m, H (q * ZMod.stdAddChar ν)) / (m : ℂ)) := by
    simpa only [he] using hsum
  have hinj : Function.Injective (fun k : ℕ => m*k) := fun i j hij =>
    mul_left_cancel₀ (NeZero.ne m) hij
  have hzero (j : ℕ) (hj : j ∉ range (fun k : ℕ => m*k)) :
      (if m ∣ j then q^j * a j else 0) = 0 := by
    have hd : ¬ m ∣ j := by
      rintro ⟨k, hk⟩
      exact hj ⟨k, hk.symm⟩
    simp only [if_neg hd]
  have Hsum := (hinj.hasSum_iff hzero).mpr hf
  simpa only [Function.comp_def, dvd_mul_right, ite_true, a] using Hsum
theorem analytic_root_average_sub_one_hasSum (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => q ^ (m*(k+1)) *
      (iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ)))
      ((∑ ν : ZMod m, H (q * ZMod.stdAddChar ν)) / (m : ℂ) - 1) := by
  simpa only [Finset.sum_range_one, mul_zero, pow_zero, iteratedDeriv_zero,
    hH0, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using
    (hasSum_nat_add_iff' 1).mpr (analytic_root_average_hasSum m H hHa q hq)
theorem positive_multiple_coefficient_energy (m : ℕ) (hm : 2 ≤ m) (a : ℕ → ℂ)
    (hs : Summable (fun k => ‖a (k+2)‖ ^ 2)) :
    Summable (fun k => ‖a (m*(k+1))‖ ^ 2) ∧
      (∑' k, ‖a (m*(k+1))‖ ^ 2) ≤ ∑' k, ‖a (k+2)‖ ^ 2 := by
  let f : ℕ → ℕ := fun k => m*(k+1)-2
  have hk (k : ℕ) : 2 ≤ m*(k+1) := by
    exact hm.trans (by simpa using Nat.mul_le_mul_left m (Nat.succ_le_succ (Nat.zero_le k)))
  have he (k : ℕ) : f k + 2 = m*(k+1) := Nat.sub_add_cancel (hk k)
  have hi : Function.Injective f := by
    intro i j hij
    have h := congrArg (fun k : ℕ => k+2) hij
    rw [he, he] at h
    exact Nat.add_right_cancel (mul_left_cancel₀ (by omega : m ≠ 0) h)
  have hsub : Summable (fun k => ‖a (m*(k+1))‖ ^ 2) := by
    simpa only [Function.comp_def, he] using hs.comp_injective hi
  refine ⟨hsub, ?_⟩
  exact Summable.tsum_le_tsum_of_inj f hi (fun k _ => sq_nonneg _)
    (fun k => by rw [he]) hsub hs
end EHP
end
section
open Complex Metric Filter Set
open scoped Topology BigOperators
namespace EHP
theorem analytic_norm_sub_bound_closed_disk (f : ℂ → ℂ) (r A : ℝ)
    (hr : 0 < r) (hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r))
    (hb : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ A) (z : ℂ) (hz : ‖z‖ < r) :
    ‖f z - f 0‖ ≤ A * ‖z‖ / (r-‖z‖) := by
  let a : ℕ → ℂ := fun j => iteratedDeriv j f 0 / (j.factorial : ℂ)
  have hd : DiffContOnCl ℂ f (ball (0 : ℂ) r) := by
    apply DifferentiableOn.diffContOnCl
    simpa only [closure_ball (0 : ℂ) hr.ne'] using hf.differentiableOn
  have hc (j : ℕ) : ‖a j‖ ≤ A / r^j := by
    have hj := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hd hb
    have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    dsimp only [a]
    rw [norm_div, Complex.norm_natCast]
    calc
      _ ≤ ((j.factorial : ℝ) * A / r^j) / (j.factorial : ℝ) :=
        div_le_div_of_nonneg_right hj hfac.le
      _ = _ := by field_simp
  let q : ℝ := ‖z‖ / r
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) hr.le
  have hq1 : q < 1 := (div_lt_one hr).mpr hz
  have hs := analytic_taylor_hasSum_on_disk f r hr hf z hz
  have ht : HasSum (fun k => z^(k+1) * a (k+1)) (f z - f 0) := by
    simpa only [Finset.sum_range_one, pow_zero, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul] using (hasSum_nat_add_iff' 1).mpr hs
  have hmajor : HasSum (fun k : ℕ => A * q^(k+1)) (A*q*(1-q)⁻¹) := by
    simpa only [pow_succ', mul_assoc] using
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left (A*q)
  have hterm (k : ℕ) : ‖z^(k+1) * a (k+1)‖ ≤ A*q^(k+1) := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖z‖^(k+1) * (A/r^(k+1)) :=
        mul_le_mul_of_nonneg_left (hc (k+1)) (by positivity)
      _ = _ := by dsimp only [q]; rw [div_pow]; ring
  have hnorm : Summable (fun k => ‖z^(k+1) * a (k+1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmajor.summable
  calc
    ‖f z-f 0‖ = ‖∑' k, z^(k+1) * a (k+1)‖ := congrArg norm ht.tsum_eq.symm
    _ ≤ ∑' k, ‖z^(k+1) * a (k+1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, A*q^(k+1) := hnorm.tsum_le_tsum hterm hmajor.summable
    _ = A*q*(1-q)⁻¹ := hmajor.tsum_eq
    _ = _ := by dsimp only [q]; field_simp
theorem analytic_norm_sub_bound_open_disk (f : ℂ → ℂ) (R A : ℝ)
    (hR : 0 < R) (hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (hb : ∀ w ∈ ball (0 : ℂ) R, ‖f w‖ ≤ A) (z : ℂ) (hz : ‖z‖ < R) :
    ‖f z-f 0‖ ≤ A*‖z‖/(R-‖z‖) := by
  have hc : ContinuousAt (fun r : ℝ => A*‖z‖/(r-‖z‖)) R :=
    continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_pos.mpr hz).ne'
  apply ge_of_tendsto (hc.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] R ≤ 𝓝 R))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hR).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hz).filter_mono nhdsWithin_le_nhds] with r hr hr0 hzr
  exact analytic_norm_sub_bound_closed_disk f r A hr0 hA
    (hf.mono (closedBall_subset_ball hr))
    (fun w hw => hb w (closedBall_subset_ball hr (sphere_subset_closedBall hw))) z hzr
end EHP
end
section
open Complex Metric Set Filter
open scoped Topology BigOperators
namespace EHP
def exteriorLinearTail (m : ℕ) (H : ℂ → ℂ) (c x R : ℝ) : ℂ :=
  (R ^ x : ℝ) * ∑' k : ℕ,
    (linearTailWeight ((c / R)^2) x k : ℂ) *
      (iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ))
theorem exteriorLinearTail_bound (m : ℕ) (hm : 2 ≤ m) (H : ℂ → ℂ)
    (c x R E : ℝ) (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (hs : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k+2) H 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    ‖exteriorLinearTail m H c x R‖ ≤
      Real.sqrt E * R^x * (c/R)^2 / ((2-x)*Real.sqrt (1-(c/R)^4)) := by
  have hR : 0 < R := hc.trans hRc
  have hq0 : 0 ≤ c/R := (div_pos hc hR).le
  have hq1 : c/R < 1 := (div_lt_one hR).mpr hRc
  have hq2 : (c/R)^2 < 1 := pow_lt_one₀ hq0 hq1 (by norm_num)
  obtain ⟨hu, hsub⟩ := positive_multiple_coefficient_energy m hm
    (fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)) hs
  have hb := (linear_tail_series_bound
    (fun k => iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ))
    ((c/R)^2) x E (sq_nonneg _) hq2 hx hu (hsub.trans hE)).2
  unfold exteriorLinearTail
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hR x)]
  calc
    _ ≤ R^x * (Real.sqrt E * (c/R)^2 / ((2-x)*Real.sqrt (1-((c/R)^2)^2))) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hR.le x)
    _ = _ := by rw [← pow_mul]; norm_num only [Nat.reduceMul]; ring
theorem exteriorLinearTail_analytic (m : ℕ) (hm : 2 ≤ m)
    (H : ℂ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (c x R E : ℝ) (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (ha : ∀ j, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U)
    (hs : ∀ β ∈ U, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : ∀ β ∈ U, (∑' k : ℕ, ‖iteratedDeriv (k+2) (H β) 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    AnalyticOnNhd ℂ (fun β => exteriorLinearTail m (H β) c x R) U := by
  have hR : 0 < R := hc.trans hRc
  have hq0 : 0 ≤ c/R := (div_pos hc hR).le
  have hq1 : c/R < 1 := (div_lt_one hR).mpr hRc
  have hq2 : (c/R)^2 < 1 := pow_lt_one₀ hq0 hq1 (by norm_num)
  apply analyticOnNhd_const.mul
  apply linear_tail_series_analytic _ U hU ((c/R)^2) x (Real.sqrt E)
    (sq_nonneg _) hq2 hx (fun k => ha (m*(k+1)))
  intro k β hβ
  obtain ⟨hu, hsub⟩ := positive_multiple_coefficient_energy m hm
    (fun j => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) (hs β hβ)
  have hE0 : 0 ≤ E := (tsum_nonneg (fun k => sq_nonneg _)).trans (hE β hβ)
  exact (Real.le_sqrt (norm_nonneg _) hE0).mpr
    (((hu.le_tsum k (fun j _ => sq_nonneg _)).trans hsub).trans (hE β hβ))
theorem exteriorLinearTail_variation (m : ℕ) (hm : 2 ≤ m)
    (H : ℂ → ℂ → ℂ) (b c x R E : ℝ) (hb : 0 < b)
    (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (ha : ∀ j, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) (ball (0 : ℂ) b))
    (hs : ∀ β ∈ ball (0 : ℂ) b, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : ∀ β ∈ ball (0 : ℂ) b, (∑' k : ℕ, ‖iteratedDeriv (k+2) (H β) 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) (β : ℂ) (hβ : ‖β‖ < b) :
    ‖exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R‖ ≤
      (Real.sqrt E * R^x * (c/R)^2 / ((2-x)*Real.sqrt (1-(c/R)^4))) *
        ‖β‖ / (b-‖β‖) := by
  refine analytic_norm_sub_bound_open_disk
    (fun w => exteriorLinearTail m (H w) c x R) b _ hb ?_ ?_ ?_ β hβ
  · have hR : 0 < R := hc.trans hRc
    have hx0 : 0 < 2-x := by linarith
    positivity
  · exact exteriorLinearTail_analytic m hm H _ isOpen_ball c x R E hc hRc hx ha hs hE
  · intro w hw
    exact exteriorLinearTail_bound m hm (H w) c x R E hc hRc hx (hs w hw) (hE w hw)
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialLinearKernel (c x : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  r^(x-1) * (c/r)^(2*(k+1))
theorem radialLinearKernel_nonneg (c x : ℝ) (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ radialLinearKernel c x k r := by
  unfold radialLinearKernel
  exact mul_nonneg (Real.rpow_nonneg hr _) (even_two.mul_right (k+1) |>.pow_nonneg _)
theorem radialLinearKernel_eq (c x : ℝ) (k : ℕ) (r : ℝ) (hr : 0 < r) :
    radialLinearKernel c x k r = c^(2*(k+1)) * r^(x-1-(2*(k+1) : ℕ)) := by
  unfold radialLinearKernel
  rw [div_pow, ← Real.rpow_natCast r, div_eq_mul_inv, ← Real.rpow_neg hr.le]
  calc
    _ = c^(2*(k+1)) * (r^(x-1) * r^(-((2*(k+1) : ℕ) : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hr]; congr 2
theorem radialLinearKernel_integral (c x R : ℝ) (k : ℕ) (hR : 0 < R) (hx : x < 2) :
    IntegrableOn (radialLinearKernel c x k) (Ioi R) ∧
      (∫ r in Ioi R, radialLinearKernel c x k r) =
        R^x * linearTailWeight ((c/R)^2) x k := by
  have hk : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hp : x-1-((2*(k+1) : ℕ) : ℝ) < -1 := by push_cast; linarith
  have he : radialLinearKernel c x k =ᵐ[volume.restrict (Ioi R)]
      (fun r => c^(2*(k+1)) * r^(x-1-((2*(k+1) : ℕ) : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialLinearKernel_eq c x k r (hR.trans hr)
  have hi := (integrableOn_Ioi_rpow_of_lt hp hR).const_mul (c^(2*(k+1)))
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, integral_Ioi_rpow_of_lt hp hR]
  rw [show x-1-((2*(k+1) : ℕ) : ℝ)+1 = x-((2*(k+1) : ℕ) : ℝ) by ring]
  rw [Real.rpow_sub hR, Real.rpow_natCast]
  unfold linearTailWeight
  rw [← pow_mul, div_pow]
  have hd : (x - ((2*(k+1) : ℕ) : ℝ)) = -(2*(k+1 : ℕ)-x) := by push_cast; ring
  rw [hd, div_neg, neg_div, neg_neg]
  ring
theorem radialLinearKernel_le (c x R r : ℝ) (k : ℕ)
    (hc : 0 ≤ c) (hR : 0 < R) (hr : R ≤ r) :
    radialLinearKernel c x k r ≤ c^2 * ((c/R)^2)^k * r^(x-3) := by
  have hr0 : 0 < r := hR.trans_le hr
  have hcr : 0 ≤ c/r := div_nonneg hc hr0.le
  have hratio : c/r ≤ c/R := div_le_div_of_nonneg_left hc hR hr
  have hp : (c/r)^(2*(k+1)) = (c/r)^2 * ((c/r)^2)^k := by
    rw [Nat.mul_add, pow_add, Nat.mul_one, pow_mul]
    ring
  have hprod : r^(x-1) * (c/r)^2 = c^2 * r^(x-3) := by
    rw [div_pow, ← Real.rpow_natCast r 2, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
    calc
      _ = c^2 * (r^(x-1) * r^(-(2 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hr0]; congr 2; ring
  unfold radialLinearKernel
  rw [hp, ← mul_assoc, hprod]
  calc
    _ ≤ (c^2 * r^(x-3)) * ((c/R)^2)^k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hcr hratio 2) k) (by positivity)
    _ = _ := by ring
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
theorem radialLinearSeries_integral (u : ℕ → ℂ) (f : ℝ → ℂ)
    (c x R B : ℝ) (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (hu : ∀ k, ‖u k‖ ≤ B)
    (hf : ContinuousOn f (Ioi R))
    (hseries : ∀ r ∈ Ioi R,
      HasSum (fun k => (radialLinearKernel c x k r : ℂ) * u k) (f r)) :
    IntegrableOn f (Ioi R) ∧
      (∫ r in Ioi R, f r) = (R^x : ℝ) *
        ∑' k : ℕ, (linearTailWeight ((c/R)^2) x k : ℂ) * u k := by
  have hR : 0 < R := hc.trans hRc
  have hB : 0 ≤ B := (norm_nonneg (u 0)).trans (hu 0)
  let q : ℝ := (c/R)^2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q < 1 := pow_lt_one₀ (div_pos hc hR).le ((div_lt_one hR).mpr hRc) (by norm_num)
  let a : ℕ → ℝ → ℝ := fun k r => B*c^2*q^k*r^(x-3)
  let major : ℝ → ℝ := fun r => (B*c^2/(1-q))*r^(x-3)
  have hmajor : IntegrableOn major (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : x-3 < -1) hR).const_mul _
  have hsum (r : ℝ) : HasSum (fun k => a k r) (major r) := by
    convert! (hasSum_geometric_of_lt_one hq0 hq1).mul_left (B*c^2*r^(x-3)) using 1
    · ext k; dsimp only [a]; ring
    · dsimp only [major]; ring
  have hbound (k : ℕ) (r : ℝ) (hr : r ∈ Ioi R) :
      ‖(radialLinearKernel c x k r : ℂ)*u k‖ ≤ a k r := by
    have hr0 : 0 < r := hR.trans hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (radialLinearKernel_nonneg c x k r (hR.trans hr).le)]
    calc
      _ ≤ (c^2*((c/R)^2)^k*r^(x-3))*B :=
        mul_le_mul (radialLinearKernel_le c x R r k hc.le hR hr.le) (hu k)
          (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [a, q]; ring
  have hi : IntegrableOn f (Ioi R) := by
    apply hmajor.mono' (hf.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hseries r hr).norm_le_of_bounded (hsum r) (fun k => hbound k r hr)
  have hterms (k : ℕ) : IntegrableOn
      (fun r => (radialLinearKernel c x k r : ℂ)*u k) (Ioi R) :=
    ((radialLinearKernel_integral c x R k hR hx).1.ofReal).mul_const (u k)
  have hs := hasSum_integral_of_dominated_convergence a
    (fun k => (hterms k).aestronglyMeasurable)
    (fun k => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hbound k r hr)
    (Eventually.of_forall (fun r => (hsum r).summable))
    (by
      have he : (fun r => ∑' k, a k r) = major := funext (fun r => (hsum r).tsum_eq)
      rw [he]
      exact hmajor)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hseries r hr)
  have he (k : ℕ) : (∫ r in Ioi R, (radialLinearKernel c x k r : ℂ)*u k) =
      (R^x : ℝ) * ((linearTailWeight ((c/R)^2) x k : ℂ)*u k) := by
    rw [integral_mul_const, integral_complex_ofReal,
      (radialLinearKernel_integral c x R k hR hx).2, Complex.ofReal_mul]
    ring
  refine ⟨hi, ?_⟩
  rw [← hs.tsum_eq]
  simp only [he, tsum_mul_left]
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialRootLinear (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) : ℂ :=
  (r^(x-1) : ℝ) *
    ((∑ ν : ZMod m, H (((c/r)^x : ℝ) * ZMod.stdAddChar ν))/(m : ℂ)-1)
theorem radialRootLinear_hasSum (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (c x r : ℝ) (hc : 0 < c) (hx : 0 < x) (hmx : (m : ℝ)*x = 2) (hrc : c < r) :
    HasSum (fun k : ℕ => (radialLinearKernel c x k r : ℂ) *
      (iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ)))
      (radialRootLinear m H c x r) := by
  have hr : 0 < r := hc.trans hrc
  have hcr : 0 < c/r := div_pos hc hr
  have hq : 0 < (c/r)^x := Real.rpow_pos_of_pos hcr _
  have hq1 : (c/r)^x < 1 := Real.rpow_lt_one hcr.le ((div_lt_one hr).mpr hrc) hx
  have hqc : ‖((c/r)^x : ℝ)‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hs := (analytic_root_average_sub_one_hasSum m H hHa hH0 (((c/r)^x : ℝ) : ℂ)
    (by simpa only [Complex.norm_real] using hqc)).mul_left ((r^(x-1) : ℝ) : ℂ)
  have he (k : ℕ) : ((c/r)^x : ℝ)^(m*(k+1)) = (c/r)^(2*(k+1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcr.le, ← Real.rpow_natCast (c/r)]
    congr 1
    push_cast
    nlinarith [hmx]
  convert! hs using 1
  ext k
  simp only [radialLinearKernel, Complex.ofReal_mul, Complex.ofReal_pow, ← mul_assoc]
  simp only [← Complex.ofReal_pow, he]
theorem radialRootLinear_continuousOn (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) :
    ContinuousOn (radialRootLinear m H c x) (Ioi R) := by
  intro r hr
  have hr0 : 0 < r := hc.trans (hRc.trans hr)
  have hcr : 0 < c/r := div_pos hc hr0
  have hq : 0 < (c/r)^x := Real.rpow_pos_of_pos hcr _
  have hq1 : (c/r)^x < 1 :=
    Real.rpow_lt_one hcr.le ((div_lt_one hr0).mpr (hRc.trans hr)) hx
  have hqc : ContinuousAt (fun t : ℝ => (c/t)^x) r :=
    (continuousAt_const.div continuousAt_id hr0.ne').rpow_const (Or.inl hcr.ne')
  have hs (ν : ZMod m) : ContinuousAt
      (fun t : ℝ => H (((c/t)^x : ℝ) * ZMod.stdAddChar ν)) r := by
    have hz : (((c/r)^x : ℝ) : ℂ) * ZMod.stdAddChar ν ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hq, AddChar.norm_apply, mul_one] using hq1
    exact (hHa _ hz).continuousAt.comp
      (f := fun t : ℝ => (((c/t)^x : ℝ) : ℂ) * ZMod.stdAddChar ν)
      ((Complex.continuous_ofReal.continuousAt.comp hqc).mul continuousAt_const)
  exact ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_id.rpow_const (Or.inl hr0.ne'))).mul
    (((tendsto_finsetSum _ (fun ν _ => hs ν)).div_const (m : ℂ)).sub
      continuousAt_const)).continuousWithinAt
theorem radialRootLinear_integral (m : ℕ) (hm : 2 ≤ m) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (c x R E : ℝ) (hc : 0 < c) (hx : 0 < x) (hx2 : x < 2)
    (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k+2) H 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    IntegrableOn (radialRootLinear m H c x) (Ioi R) ∧
      (∫ r in Ioi R, radialRootLinear m H c x r) = exteriorLinearTail m H c x R := by
  obtain ⟨hs, hsub⟩ := positive_multiple_coefficient_energy m hm
    (fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)) hu
  have hE0 : 0 ≤ E := (tsum_nonneg (fun k => sq_nonneg _)).trans hE
  apply radialLinearSeries_integral _ _ c x R (Real.sqrt E) hc hRc hx2
  · intro k
    exact (Real.le_sqrt (norm_nonneg _) hE0).mpr
      (((hs.le_tsum k (fun j _ => sq_nonneg _)).trans hsub).trans hE)
  · exact radialRootLinear_continuousOn m H hHa c x R hc hx hRc
  · intro r hr
    exact radialRootLinear_hasSum m H hHa hH0 c x r hc hx hmx (hRc.trans hr)
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialRootEnergy (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) : ℝ :=
  2 * r ^ (x - 1) *
    ((∑ ν : ZMod m, ‖H (((c / r) ^ x : ℝ) * ZMod.stdAddChar ν) - 1‖ ^ 2) / (m : ℝ))
theorem radialRootEnergy_nonneg (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ)
    (hr : 0 ≤ r) : 0 ≤ radialRootEnergy m H c x r := by
  unfold radialRootEnergy
  positivity
theorem radialRootEnergy_bound (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (c x R r E : ℝ) (hc : 0 < c) (hx : 0 < x)
    (hmx : (m : ℝ) * x = 2) (hRc : c < R) (hrR : R ≤ r)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k + 2) H 0 / ((k + 2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k + 2) H 0 /
      ((k + 2).factorial : ℂ)‖ ^ 2) ≤ E) :
    radialRootEnergy m H c x r ≤
      (2 * E * c ^ (4 * x) / (1 - (c / R) ^ 4)) * r ^ (-3 * x - 1) := by
  have hR : 0 < R := hc.trans hRc
  have hr : 0 < r := hR.trans_le hrR
  have hcr : 0 < c / r := div_pos hc hr
  have hcr1 : c / r < 1 := (div_lt_one hr).mpr (hRc.trans_le hrR)
  have hcR : 0 < c / R := div_pos hc hR
  have hcR1 : c / R < 1 := (div_lt_one hR).mpr hRc
  let q : ℝ := (c / r) ^ x
  have hq : 0 < q := Real.rpow_pos_of_pos hcr _
  have hq1 : q < 1 := Real.rpow_lt_one hcr.le hcr1 hx
  have hden : 0 < 1 - (c / R) ^ 4 := by
    exact sub_pos.mpr (pow_lt_one₀ hcR.le hcR1 (by norm_num))
  have he0 : 0 ≤ E := (tsum_nonneg (fun _ => sq_nonneg _)).trans hE
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hqpow : q ^ (2 * m) = (c / r) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
    dsimp only [q]
    rw [← Real.rpow_mul hcr.le]
    congr 1
    push_cast
    nlinarith [hmx]
  have hdenle : 1 - (c / R) ^ 4 ≤ 1 - q ^ (2 * m) := by
    rw [hqpow]
    have hdiv : c / r ≤ c / R := div_le_div_of_nonneg_left hc.le hR hrR
    exact sub_le_sub_left (pow_le_pow_left₀ hcr.le hdiv 4) 1
  have hs := analytic_root_energy_bound m H hHa hH0 hH1 q E hq.le hq1 hu hE
  have havg : (∑ ν : ZMod m, ‖H ((q : ℂ) * ZMod.stdAddChar ν) - 1‖ ^ 2) / (m : ℝ) ≤
      E * q ^ 4 / (1 - (c / R) ^ 4) := by
    apply (div_le_iff₀ hm).mpr
    calc
      _ ≤ (m : ℝ) * E * q ^ 4 / (1 - q ^ (2 * m)) := hs
      _ ≤ (m : ℝ) * E * q ^ 4 / (1 - (c / R) ^ 4) :=
        div_le_div_of_nonneg_left (by positivity) hden hdenle
      _ = _ := by ring
  have hprod : r ^ (x - 1) * q ^ 4 = c ^ (4 * x) * r ^ (-3 * x - 1) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcr.le]
    norm_num only [Nat.cast_ofNat]
    rw [show x * 4 = 4 * x by ring, Real.div_rpow hc.le hr.le,
      div_eq_mul_inv, ← Real.rpow_neg hr.le]
    calc
      _ = c ^ (4 * x) * (r ^ (x - 1) * r ^ (-(4 * x))) := by ring
      _ = _ := by rw [← Real.rpow_add hr]; congr 2; ring
  unfold radialRootEnergy
  calc
    _ ≤ 2 * r ^ (x - 1) * (E * q ^ 4 / (1 - (c / R) ^ 4)) :=
      mul_le_mul_of_nonneg_left havg (by positivity)
    _ = 2 * E / (1 - (c / R) ^ 4) * (r ^ (x - 1) * q ^ 4) := by ring
    _ = _ := by rw [hprod]; ring
theorem radialRootEnergy_continuousOn (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) :
    ContinuousOn (radialRootEnergy m H c x) (Ioi R) := by
  intro r hr
  have hr0 : 0 < r := hc.trans (hRc.trans hr)
  have hcr : 0 < c / r := div_pos hc hr0
  have hcr1 : c / r < 1 := (div_lt_one hr0).mpr (hRc.trans hr)
  have hq : 0 ≤ (c / r) ^ x := Real.rpow_nonneg hcr.le _
  have hq1 : (c / r) ^ x < 1 := Real.rpow_lt_one hcr.le hcr1 hx
  have hqc : ContinuousAt (fun t : ℝ => (c / t) ^ x) r :=
    (continuousAt_const.div continuousAt_id hr0.ne').rpow_const (Or.inl hcr.ne')
  have hs (ν : ZMod m) : ContinuousAt
      (fun t : ℝ => ‖H (((c / t) ^ x : ℝ) * ZMod.stdAddChar ν) - 1‖ ^ 2) r := by
    have hz : (((c / r) ^ x : ℝ) : ℂ) * ZMod.stdAddChar ν ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hq, AddChar.norm_apply, mul_one] using hq1
    have hzc : ContinuousAt (fun t : ℝ =>
        (((c / t) ^ x : ℝ) : ℂ) * ZMod.stdAddChar ν) r :=
      (Complex.continuous_ofReal.continuousAt.comp hqc).mul continuousAt_const
    exact (((hHa _ hz).continuousAt.comp (f := fun t : ℝ =>
      (((c / t) ^ x : ℝ) : ℂ) * ZMod.stdAddChar ν) hzc).sub
      continuousAt_const).norm.pow 2
  exact (((continuousAt_const.mul
    (continuousAt_id.rpow_const (Or.inl hr0.ne'))).mul
      ((tendsto_finsetSum _ (fun ν _ => hs ν)).div_const (m : ℝ)))).continuousWithinAt
theorem radialRootEnergy_integral_bound (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (c x R E : ℝ) (hc : 0 < c) (hx : 0 < x)
    (hmx : (m : ℝ) * x = 2) (hRc : c < R)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k + 2) H 0 / ((k + 2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k + 2) H 0 /
      ((k + 2).factorial : ℂ)‖ ^ 2) ≤ E) :
    IntegrableOn (radialRootEnergy m H c x) (Ioi R) ∧
      (∫ r in Ioi R, radialRootEnergy m H c x r) ≤
        2 * E * c ^ (4 * x) * R ^ (-3 * x) / (3 * x * (1 - (c / R) ^ 4)) := by
  let B : ℝ := 2 * E * c ^ (4 * x) / (1 - (c / R) ^ 4)
  have hR : 0 < R := hc.trans hRc
  have hpow : -3 * x - 1 < -1 := by linarith
  have hmajor : IntegrableOn (fun r : ℝ => B * r ^ (-3 * x - 1)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt hpow hR).const_mul B
  have hbound (r : ℝ) (hr : r ∈ Ioi R) :
      radialRootEnergy m H c x r ≤ B * r ^ (-3 * x - 1) :=
    radialRootEnergy_bound m H hHa hH0 hH1 c x R r E hc hx hmx hRc hr.le hu hE
  have hi : IntegrableOn (radialRootEnergy m H c x) (Ioi R) := by
    apply hmajor.mono'
      ((radialRootEnergy_continuousOn m H hHa c x R hc hx hRc).aestronglyMeasurable
        measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (radialRootEnergy_nonneg m H c x r (hR.trans hr).le)] using hbound r hr
  refine ⟨hi, ?_⟩
  calc
    (∫ r in Ioi R, radialRootEnergy m H c x r) ≤
        ∫ r in Ioi R, B * r ^ (-3 * x - 1) := by
      apply integral_mono_ae hi hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hbound r hr
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hpow hR]
      rw [show -3 * x - 1 + 1 = -3 * x by ring]
      dsimp only [B]
      field_simp
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialRootExcess (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) : ℝ :=
  2*r^(x-1) *
    ((∑ ν : ZMod m, ‖H (((c/r)^x : ℝ) * ZMod.stdAddChar ν)‖^2)/(m : ℝ)-1)
theorem radialRootExcess_eq (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) :
    radialRootExcess m H c x r =
      4*(radialRootLinear m H c x r).re + radialRootEnergy m H c x r := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he (z : ℂ) : ‖z‖^2 = 2*z.re-1+‖z-1‖^2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
    ring
  have hs (z : ZMod m → ℂ) :
      (∑ ν, ‖z ν‖^2) = 2*(∑ ν, z ν).re-(m : ℝ)+∑ ν, ‖z ν-1‖^2 := by
    calc
      _ = ∑ ν, (2*(z ν).re-1+‖z ν-1‖^2) := Finset.sum_congr rfl (fun ν _ => he (z ν))
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      map_sum, Finset.mul_sum, Complex.re_sum]
  unfold radialRootExcess radialRootLinear radialRootEnergy
  rw [hs]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re,
    one_re, ← Complex.ofReal_natCast, div_ofReal_re]
  field_simp
  ring
theorem radialRootExcess_integral (m : ℕ) (hm : 2 ≤ m) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (c x R E : ℝ) (hc : 0 < c) (hx : 0 < x) (hx2 : x < 2)
    (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k+2) H 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    IntegrableOn (radialRootExcess m H c x) (Ioi R) ∧
      (∫ r in Ioi R, radialRootExcess m H c x r) =
        4*(exteriorLinearTail m H c x R).re +
          ∫ r in Ioi R, radialRootEnergy m H c x r := by
  obtain ⟨hi, he⟩ := radialRootLinear_integral m hm H hHa hH0 c x R E hc hx hx2 hmx hRc hu hE
  obtain ⟨hj, _⟩ := radialRootEnergy_integral_bound m H hHa hH0 hH1 c x R E hc hx hmx hRc hu hE
  have hf : radialRootExcess m H c x =
      (fun r => 4*(radialRootLinear m H c x r).re + radialRootEnergy m H c x r) :=
    funext (radialRootExcess_eq m H c x)
  have hir : IntegrableOn (fun r => (radialRootLinear m H c x r).re) (Ioi R) := by
    have h := hi.re
    simp only [RCLike.re_eq_complex_re] at h
    exact h
  have hire : (∫ r in Ioi R, (radialRootLinear m H c x r).re) =
      (∫ r in Ioi R, radialRootLinear m H c x r).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hi
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact (hir.const_mul 4).add hj
  · rw [hf, integral_add (hir.const_mul 4) hj, integral_const_mul, hire, he]
end EHP
end
section
open Polynomial Complex Set Metric Filter
open scoped Topology BigOperators ENNReal NNReal
namespace EHP
theorem root_direction_sum_congr (m k : ℕ) [NeZero m] [NeZero k]
    (hmk : m = k) (H : ℂ → ℂ) (w : ℂ) :
    (∑ ν : ZMod m, ‖H (w*ZMod.stdAddChar ν)‖^2) =
      ∑ ν : ZMod k, ‖H (w*ZMod.stdAddChar ν)‖^2 := by
  subst k
  rfl
theorem inverse_root_direction_sum (m : ℕ) [NeZero m] (H : ℂ → ℂ) (w : ℂ) :
    (∑ ν : ZMod m, ‖H ((w*ZMod.stdAddChar ν)⁻¹)‖^2) =
      ∑ ν : ZMod m, ‖H (w⁻¹*ZMod.stdAddChar ν)‖^2 := by
  classical
  apply Finset.sum_equiv (Equiv.neg (ZMod m)) (by simp)
  intro ν hν
  simp only [Equiv.neg_apply, AddChar.map_neg_eq_inv, mul_inv_rev, mul_comm]
theorem exterior_two_ray_speed (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero (2*p.natDegree)]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (hp : p.Monic) (s : ℝ) (hs : 1 < s) :
    inverseSpeed p ((s : ℂ)^p.natDegree) + inverseSpeed p (-((s : ℂ)^p.natDegree)) =
      ENNReal.ofReal ((∑ ν : ZMod (2*p.natDegree),
        ‖H ((s : ℂ)⁻¹*ZMod.stdAddChar ν)‖^2) /
          ((p.natDegree : ℝ)*s^(p.natDegree-1))) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hdeg : (p^2).natDegree = 2*p.natDegree := by rw [natDegree_pow]
  have hdeg0 : 0 < (p^2).natDegree := by rw [hdeg]; omega
  letI : NeZero (p^2).natDegree := ⟨hdeg0.ne'⟩
  have hgs : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial (p^2)) t (g t) = 1 := by
    intro t ht
    rw [homogenized_square_eq, hg t ht, one_pow]
  have Hspeed := exterior_inverse_speed_root_sum (p^2) hdeg0
    (square_critical_values_bound p hcv) g H hg0 hga hgs hH (hp.pow 2) (s : ℂ)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] using hs)
  rw [inverse_root_direction_sum,
    root_direction_sum_congr (p^2).natDegree (2*p.natDegree) hdeg H (s : ℂ)⁻¹] at Hspeed
  simp only [hdeg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs0, Nat.cast_mul, Nat.cast_ofNat] at Hspeed
  have hpow : (s : ℂ)^(2*p.natDegree) = ((s : ℂ)^p.natDegree)^2 := by
    rw [← pow_mul]; congr 1; omega
  have hw0 : (s : ℂ)^p.natDegree ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs0.ne')
  rw [hpow, inverseSpeed_square p _ hw0, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs0] at Hspeed
  have hfac0 : ENNReal.ofReal (2*s^p.natDegree) ≠ 0 := by positivity
  have hm := congrArg (fun v : ℝ≥0∞ => ENNReal.ofReal (2*s^p.natDegree)*v) Hspeed
  rw [← mul_assoc, ENNReal.mul_inv_cancel hfac0 ENNReal.ofReal_ne_top, one_mul,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*s^p.natDegree)] at hm
  rw [hm]
  congr 1
  have hnR : (p.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hspow : s^(2*p.natDegree-1) = s^p.natDegree*s^(p.natDegree-1) := by
    rw [← pow_add]; congr 1; omega
  rw [hspow]
  field_simp
end EHP
end
section
open Complex
namespace EHP
theorem norm_imaginary_mobius_denominator_sq (τ r : ℝ) :
    ‖1 - (τ : ℂ) * I * (r : ℂ)‖ ^ 2 = 1 + τ ^ 2 * r ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im,
    mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring
theorem mobius_real_im_eq (β : ℂ) (r : ℝ) :
    (mobius β (r : ℂ)).im = β.im * ‖mobius β (r : ℂ)‖ ^ 2 := by
  simp only [mobius, Complex.sq_norm, normSq_div, normSq_ofReal, div_im,
    ofReal_re, ofReal_im, sub_im, one_im, mul_im]
  ring
theorem mobius_real_mem_circle (β : ℂ) (hβ : β.im ≠ 0) (r : ℝ) :
    mobius β (r : ℂ) ∈ Metric.sphere ((1 / (2 * β.im) : ℝ) * I)
      (1 / (2 * |β.im|)) := by
  let u := mobius β (r : ℂ)
  have hi : u.im = β.im * (u.re ^ 2 + u.im ^ 2) := by
    have H := mobius_real_im_eq β r
    rw [Complex.sq_norm] at H
    simpa only [Complex.normSq_apply, pow_two] using H
  rw [Metric.mem_sphere, dist_eq_norm]
  change ‖u - ((1 / (2 * β.im) : ℝ) : ℂ) * I‖ = 1 / (2 * |β.im|)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, zero_add, add_zero]
  rw [div_pow, mul_pow, sq_abs]
  field_simp [hβ]
  linear_combination -4 * β.im * hi
end EHP
end
section
open Polynomial Complex MeasureTheory Metric Set
open scoped ENNReal NNReal Topology
namespace EHP
theorem imaginary_mobius_real_no_pole (τ t : ℝ) :
    1 - (τ : ℂ) * I * (t : ℂ) ≠ 0 := by
  intro h
  have H := norm_imaginary_mobius_denominator_sq τ t
  rw [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at H
  nlinarith [mul_nonneg (sq_nonneg τ) (sq_nonneg t)]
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
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def lineDeficit (p : ℂ[X]) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (inverseLineTruncation p R)).toReal)
theorem tendsto_lineDeficit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    Tendsto (fun R : ℝ => 2 * p.natDegree * R -
      (μH[1] (inverseLineTruncation p R)).toReal) atTop (𝓝 (lineDeficit p)) :=
  tendsto_nhds_limUnder (exists_line_deficit_limit p hp hn)
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end EHP
end
section
open Metric Set Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end EHP
end
section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem gamma_negative_inverse_degree (n : ℕ) (hn : 2 ≤ n) :
    Real.Gamma (-(n : ℝ)⁻¹) < 0 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  have hx1 : (n : ℝ)⁻¹ < 1 := (inv_lt_one₀ hn0).mpr (by linarith)
  have hpos := Real.Gamma_pos_of_pos (show 0 < 1 - (n : ℝ)⁻¹ by linarith)
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  rw [show -(n : ℝ)⁻¹ + 1 = 1 - (n : ℝ)⁻¹ by ring] at hrec
  rw [hrec] at hpos
  nlinarith
def mobiusUniversalBound (n : ℕ) : ℝ :=
  2 * Real.pi - 2 * Real.pi *
    (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2)
class UBound (n : ℕ) : Prop where
  out : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ ENNReal.ofReal (mobiusUniversalBound n)
theorem length_le_mobiusUniversalBound (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) [h : UBound n] :
    length p ≤ ENNReal.ofReal (mobiusUniversalBound n) := h.out p hp hd
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace EHP
theorem mobiusUniversalBound_nonneg (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ mobiusUniversalBound n := by
  unfold mobiusUniversalBound
  have hg := gamma_negative_inverse_degree n hn
  have hq : Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hg.le (sq_nonneg _)
  nlinarith [Real.pi_pos, mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hq]
theorem square_coefficients_summable_of_parseval (u : ℕ → ℂ) (L : ℝ≥0∞)
    (hL : L ≠ ⊤)
    (he : L = ∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)) :
    Summable (fun k => ‖u k‖ ^ 2) ∧
      2 * Real.pi * (∑' k : ℕ, ‖u k‖ ^ 2) = L.toReal := by
  have hsum : (∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)) ≠ ⊤ := by
    rw [← he]
    exact hL
  have hreal (k : ℕ) : (ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)).toReal =
      2 * Real.pi * ‖u k‖ ^ 2 := ENNReal.toReal_ofReal (by positivity)
  have hs : Summable (fun k : ℕ => 2 * Real.pi * ‖u k‖ ^ 2) := by
    have H := ENNReal.summable_toReal hsum
    simpa only [hreal] using H
  have hs' : Summable (fun k : ℕ => ‖u k‖ ^ 2) := by
    have H := hs.div_const (2 * Real.pi)
    convert! H using 1
    ext k
    field_simp
  have hr := ENNReal.tsum_toReal_eq (f := fun k : ℕ => ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2))
    (fun _ => ENNReal.ofReal_ne_top)
  rw [← he] at hr
  simp only [hreal] at hr
  rw [tsum_mul_left] at hr
  exact ⟨hs', hr.symm⟩
theorem exterior_coefficient_square_sum_bound (p : ℂ[X]) [UBound p.natDegree] [CLSH] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    Summable (fun j : ℕ => ‖iteratedDeriv j H 0 / (j.factorial : ℂ)‖ ^ 2) ∧
      (∑' j : ℕ, ‖iteratedDeriv (j + 2) H 0 / ((j + 2).factorial : ℂ)‖ ^ 2) ≤
        mobiusUniversalBound p.natDegree / (2 * Real.pi) - 1 := by
  let u : ℕ → ℂ := fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)
  have hparseval := exterior_length_parseval p hp (by omega) hcv g hg0 hga hg H hHa hH
  obtain ⟨hs, he⟩ := square_coefficients_summable_of_parseval u (length p)
    (length_lt_top p (by omega)).ne hparseval
  have hu0 : u 0 = 1 := by simp [u, hH0]
  have hu1 : u 1 = 0 := by simp [u, iteratedDeriv_one, hH1]
  have hsplit := hs.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hu0, hu1, norm_one, norm_zero,
    one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, add_zero] at hsplit
  have Hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (length_le_mobiusUniversalBound p.natDegree hn p hp rfl)
  rw [ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg p.natDegree hn)] at Hbound
  refine ⟨hs, ?_⟩
  change (∑' j : ℕ, ‖u (j + 2)‖ ^ 2) ≤ _
  have htotal : (∑' j : ℕ, ‖u j‖ ^ 2) ≤ mobiusUniversalBound p.natDegree / (2 * Real.pi) := by
    rw [le_div_iff₀ Real.two_pi_pos]
    nlinarith [he]
  linarith
end EHP
end
section
open Polynomial Complex Set Metric MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal
namespace EHP
def twoRayRelativeDensity (p : ℂ[X]) (r : ℝ) : ℝ :=
  (inverseSpeed p (r : ℂ) + inverseSpeed p (-(r : ℂ))).toReal -
    2*r^((p.natDegree : ℝ)⁻¹-1)
theorem twoRayRelativeDensity_eq (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero (2*p.natDegree)]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (hp : p.Monic) (r : ℝ) (hr : 1 < r) :
    twoRayRelativeDensity p r =
      radialRootExcess (2*p.natDegree) H 1 (p.natDegree : ℝ)⁻¹ r := by
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  have hnR : 0 < (p.natDegree : ℝ) := by exact_mod_cast hn
  have hx : 0 < x := inv_pos.mpr hnR
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs : 1 < r^x := Real.one_lt_rpow hr hx
  have hxn : x*(p.natDegree : ℝ) = 1 := inv_mul_cancel₀ hnR.ne'
  have hsn : (r^x)^p.natDegree = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, hxn, Real.rpow_one]
  have hsm : (r^x)^(p.natDegree-1) = r^(1-x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
      Nat.cast_sub (by omega : 1 ≤ p.natDegree), Nat.cast_one]
    congr 1
    nlinarith [hxn]
  have hsi : (((r^x : ℝ) : ℂ))⁻¹ = (((1/r)^x : ℝ) : ℂ) := by
    rw [Real.div_rpow zero_le_one hr0.le, Real.one_rpow]
    simp only [one_div, Complex.ofReal_inv]
  have Hspeed := exterior_two_ray_speed p hn hcv g H hg0 hga hg hH hp (r^x) hs
  rw [← Complex.ofReal_pow, hsn, hsi, hsm] at Hspeed
  let S : ℝ := ∑ ν : ZMod (2*p.natDegree),
    ‖H ((((1/r)^x : ℝ) : ℂ)*ZMod.stdAddChar ν)‖^2
  have hSn : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hfrac : S/((p.natDegree : ℝ)*r^(1-x)) =
      2*r^(x-1)*(S/(2*(p.natDegree : ℝ))) := by
    rw [div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg hr0.le, neg_sub]
    field_simp
  change inverseSpeed p (r : ℂ) + inverseSpeed p (-(r : ℂ)) =
    ENNReal.ofReal (S/((p.natDegree : ℝ)*r^(1-x))) at Hspeed
  unfold twoRayRelativeDensity
  rw [Hspeed, ENNReal.toReal_ofReal (div_nonneg hSn (by positivity)), hfrac]
  unfold radialRootExcess
  change 2*r^(x-1)*(S/(2*(p.natDegree : ℝ)))-2*r^(x-1) = _
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  change _ = 2*r^(x-1)*(S/(2*(p.natDegree : ℝ))-1)
  ring
theorem exterior_straight_tail_integral (p : ℂ[X]) [UBound p.natDegree] [CLSH] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) [NeZero (2*p.natDegree)]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (R : ℝ) (hR : 1 < R) :
    IntegrableOn (twoRayRelativeDensity p) (Ioi R) ∧
      (∫ r in Ioi R, twoRayRelativeDensity p r) =
        4*(exteriorLinearTail (2*p.natDegree) H 1 (p.natDegree : ℝ)⁻¹ R).re +
          ∫ r in Ioi R, radialRootEnergy (2*p.natDegree) H 1 (p.natDegree : ℝ)⁻¹ r := by
  obtain ⟨hs, henergy⟩ := exterior_coefficient_square_sum_bound p hp hn hcv g H
    hg0 hga hg hH0 hH1 hHa hH
  have ht : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖^2) :=
    (summable_nat_add_iff 2).mpr hs
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  have hn0 : 0 < (p.natDegree : ℝ) := by linarith
  have hx2 : (p.natDegree : ℝ)⁻¹ < 2 := by
    have hh : (p.natDegree : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hn0).mpr (by linarith)
    linarith
  have hmx : (2*p.natDegree : ℕ)*(p.natDegree : ℝ)⁻¹ = 2 := by push_cast; field_simp
  obtain ⟨hi, he⟩ := radialRootExcess_integral (2*p.natDegree) (by omega) H hHa hH0 hH1
    1 (p.natDegree : ℝ)⁻¹ R (mobiusUniversalBound p.natDegree/(2*Real.pi)-1)
    zero_lt_one (inv_pos.mpr hn0) hx2 hmx hR ht henergy
  have heq : twoRayRelativeDensity p =ᵐ[volume.restrict (Ioi R)]
      radialRootExcess (2*p.natDegree) H 1 (p.natDegree : ℝ)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact twoRayRelativeDensity_eq p (by omega) hcv g H hg0 hga hg hH hp r (hR.trans hr)
  exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans he⟩
end EHP
end
section
open Polynomial Complex Set
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_X_pow (n : ℕ) (hn : 2 ≤ n) (w : ℂ) (hw : w ≠ 0) :
    inverseSpeed (X ^ n : ℂ[X]) w = ENNReal.ofReal (‖w‖ ^ ((n : ℝ)⁻¹ - 1)) := by
  classical
  let p : ℂ[X] := X ^ n
  have hn0 : 0 < n := by omega
  have hnp : 0 < p.natDegree := by simpa [p] using hn0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hreg : w ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    have hz : (n : ℂ) * ζ ^ (n - 1) = 0 := by
      simpa [p, IsCriticalPoint, derivative_X_pow] using hζ
    have hz0 : ζ = 0 := (pow_eq_zero_iff (by omega : n - 1 ≠ 0)).mp
      ((mul_eq_zero.mp hz).resolve_left hnC)
    have he0 : w = 0 := by simpa [p, hz0, hn0.ne'] using he.symm
    exact hw he0
  let r : ℝ := ‖w‖ ^ (n : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _
  have hrpow : r ^ n = ‖w‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hn0.ne'
  have hroot (z : ℂ) (hz : p.eval z = w) : ‖z‖ = r := by
    have H : ‖z‖ ^ n = r ^ n := by
      rw [hrpow, ← norm_pow]
      congr 1
      simpa [p] using hz
    exact le_antisymm (le_of_pow_le_pow_left₀ hn0.ne' hr.le H.le)
      (le_of_pow_le_pow_left₀ hn0.ne' (norm_nonneg _) H.ge)
  have hdnorm (z : ℂ) (hz : p.eval z = w) :
      ‖p.derivative.eval z‖ = (n : ℝ) * r ^ (n - 1) := by
    simp [p, derivative_X_pow, norm_mul, norm_pow, hroot z hz]
  have hI : (p.eval ⁻¹' {w}).Finite := fiber_finite p hnp w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  have hcard : Fintype.card (p.eval ⁻¹' {w}) = n := by
    rw [Set.fintypeCard_eq_ncard]
    change {z : ℂ | p.eval z = w}.ncard = n
    simpa only [p, natDegree_X_pow] using regular_fiber_ncard p hnp w hreg
  have hterm (z : p.eval ⁻¹' {w}) :
      ((‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    have hd : ‖p.derivative.eval z.1‖ ≠ 0 := by rw [hdnorm z.1 z.2]; positivity
    simpa using (norm_ne_zero_iff.mp hd)
  have hfinite : inverseSpeed p w < ⊤ := by
    rw [inverseSpeed, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun z _ => (hterm z).lt_top)
  have hs : (inverseSpeed p w).toReal = 1 / r ^ (n - 1) := by
    rw [inverseSpeed, tsum_fintype, ENNReal.toReal_sum (fun z _ => hterm z)]
    simp only [ENNReal.toReal_inv, ENNReal.coe_toReal, coe_nnnorm]
    have hzval (z : p.eval ⁻¹' {w}) : ‖p.derivative.eval z.1‖ =
        (n : ℝ) * r ^ (n - 1) := hdnorm z.1 z.2
    simp_rw [hzval]
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    field_simp
  have he : 1 / r ^ (n - 1) = ‖w‖ ^ ((n : ℝ)⁻¹ - 1) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
    dsimp only [r]
    rw [← Real.rpow_mul (norm_nonneg w)]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    ring
  rw [← ENNReal.ofReal_toReal hfinite.ne, hs, he]
end EHP
end
section
open Polynomial Complex MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem inverseSpeed_finite_of_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (w : ℂ) (hw : w ∉ criticalValues p) : inverseSpeed p w ≠ ⊤ := by
  classical
  letI : Fintype (p.eval ⁻¹' {w}) := (fiber_finite p hn w).fintype
  unfold inverseSpeed
  rw [tsum_fintype]
  apply ENNReal.sum_ne_top.mpr
  intro z hz
  apply ENNReal.inv_ne_top.mpr
  have hd : p.derivative.eval z.1 ≠ 0 := by
    intro he
    exact hw ⟨z.1, he, z.2⟩
  simpa only [ne_eq, ENNReal.coe_eq_zero, nnnorm_eq_zero] using hd
theorem inverse_real_speed_interval_integrable (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => (inverseSpeed p (r:ℂ)).toReal) volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  have hm : AEMeasurable (fun r : ℝ => inverseSpeed p (r:ℂ)) (volume.restrict (Icc a b)) :=
    ((inverseSpeed_measurable p hn).comp Complex.continuous_ofReal.measurable).aemeasurable
  have hf : (∫⁻ r in Icc a b, inverseSpeed p (r:ℂ)) ≠ ⊤ := by
    rw [← inverse_line_segment_length p hn a b]
    exact (inverse_line_segment_length_lt_top p hn a b).ne
  have hi : IntegrableOn (fun r : ℝ => (inverseSpeed p (r:ℂ)).toReal) (Icc a b) :=
    integrable_toReal_of_lintegral_ne_top hm hf
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  exact hi.mono_set Ioc_subset_Icc_self
theorem inverse_line_segment_real_integral (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) (hab : a ≤ b) :
    (μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc a b))).toReal =
      ∫ r in a..b, (inverseSpeed p (r:ℂ)).toReal := by
  have hm : AEMeasurable (fun r : ℝ => inverseSpeed p (r:ℂ)) (volume.restrict (Icc a b)) :=
    ((inverseSpeed_measurable p hn).comp Complex.continuous_ofReal.measurable).aemeasurable
  have hf : (∫⁻ r in Icc a b, inverseSpeed p (r:ℂ)) ≠ ⊤ := by
    rw [← inverse_line_segment_length p hn a b]
    exact (inverse_line_segment_length_lt_top p hn a b).ne
  rw [inverse_line_segment_length p hn a b, ← integral_toReal hm (ae_lt_top' hm hf),
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
theorem symmetric_interval_outer_integral (f : ℝ → ℝ)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (R T : ℝ) :
    (∫ r in (-T)..T, f r) - (∫ r in (-R)..R, f r) =
      ∫ r in R..T, f r+f (-r) := by
  have hin : IntervalIntegrable (fun r => f (-r)) volume R T := by
    simpa only [neg_neg] using
      ((IntervalIntegrable.iff_comp_neg (f := f) (a := -R) (b := -T)).mp (hi (-R) (-T)))
  rw [intervalIntegral.integral_add (hi R T) hin, intervalIntegral.integral_comp_neg]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (-T) (-R)) (hi (-R) T)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (-R) R) (hi R T)
  linarith
theorem twoRayRelativeDensity_eq_sum (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (r : ℝ) (hr : 1 < r) :
    twoRayRelativeDensity p r = (inverseSpeed p (r:ℂ)).toReal+
      (inverseSpeed p (-r:ℂ)).toReal-2*r^((p.natDegree:ℝ)⁻¹-1) := by
  have hp : (r:ℂ) ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    dsimp only at he
    have hh := hcv ζ hζ
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] at hh
    linarith
  have hm : (-r:ℂ) ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    dsimp only at he
    have hh := hcv ζ hζ
    rw [he, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] at hh
    linarith
  unfold twoRayRelativeDensity
  rw [ENNReal.toReal_add (inverseSpeed_finite_of_regular p hn _ hp)
    (inverseSpeed_finite_of_regular p hn _ hm)]
end EHP
end
section
open Polynomial Complex Set Metric
open scoped Topology
namespace EHP
theorem criticalPoint_scaleRoots_iff (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    IsCriticalPoint (p.scaleRoots t) y ↔ IsCriticalPoint p (y/t) := by
  have he : t*(y/t) = y := by field_simp
  have H := scaleRoots_derivative_eval_mul p t (y/t)
  rw [he] at H
  constructor
  · intro h
    change (p.scaleRoots t).derivative.eval y = 0 at h
    rw [h, zero_mul] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht)
  · intro h
    change p.derivative.eval (y/t) = 0 at h
    rw [h, mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_right ht
theorem criticalValues_scaleRoots_bound (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) (M : ℝ)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ M) :
    ∀ ζ, IsCriticalPoint (p.scaleRoots t) ζ →
      ‖(p.scaleRoots t).eval ζ‖ ≤ ‖t‖^p.natDegree*M := by
  intro ζ hζ
  have hc := hcv (ζ/t) ((criticalPoint_scaleRoots_iff p t ζ ht).mp hζ)
  have he : t*(ζ/t) = ζ := by field_simp
  have hv := scaleRoots_eval_mul p (ζ/t) t
  rw [he] at hv
  rw [hv, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left hc (by positivity)
end EHP
end
section
open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators
namespace EHP
theorem inverseSpeed_scaleRoots (p : ℂ[X]) (s w : ℂ) (hs : s ≠ 0) :
    inverseSpeed (p.scaleRoots s) (s^p.natDegree*w) =
      ENNReal.ofReal (‖s‖/‖s‖^p.natDegree) * inverseSpeed p w := by
  classical
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hsp : 0 < ‖s‖^p.natDegree := pow_pos hsn _
  have hder (z : ℂ) : (p.scaleRoots s).derivative.eval (s*z) =
      (s^p.natDegree/s)*p.derivative.eval z := by
    have h := scaleRoots_derivative_eval_mul p s z
    apply (mul_right_cancel₀ hs)
    rw [h]
    field_simp
  have hnorm (z : ℂ) :
      (‖(p.scaleRoots s).derivative.eval (s*z)‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (‖s‖^p.natDegree/‖s‖) *
          (‖p.derivative.eval z‖₊ : ℝ≥0∞) := by
    rw [hder, nnnorm_mul, ENNReal.coe_mul]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    simp only [coe_nnnorm, norm_div, norm_pow]
  simp only [inverseSpeed_eq_indicator_sum]
  rw [← (Equiv.mulLeft₀ s hs).tsum_eq]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  simp only [Equiv.mulLeft₀_apply, scaleRoots_eval_mul,
    mul_right_inj' (pow_ne_zero _ hs)]
  by_cases hz : p.eval z = w
  · simp only [hz, ite_true]
    rw [hnorm, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
      (Or.inl ENNReal.ofReal_ne_top)]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (div_pos hsp hsn), inv_div]
  · simp only [hz, ite_false, mul_zero]
end EHP
end
section
open Complex Filter Metric Set
open scoped Topology ContDiff
namespace EHP
theorem analytic_scalar_implicit_function
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : E × ℂ → ℂ) (u : E × ℂ) (d : ℂ)
    (hf : AnalyticAt ℂ f u)
    (hd : HasDerivAt (fun y => f (u.1, y)) d u.2) (hd0 : d ≠ 0) :
    ∃ ψ : E → ℂ, AnalyticAt ℂ ψ u.1 ∧ ψ u.1 = u.2 ∧
      (∀ᶠ x in 𝓝 u.1, f (x, ψ x) = f u) ∧
      (∀ᶠ v in 𝓝 u, f v = f u ↔ ψ v.1 = v.2) := by
  have hpair : HasFDerivAt (fun y : ℂ => (u.1, y))
      (ContinuousLinearMap.inr ℂ E ℂ) u.2 := by
    convert! (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2) using 1
  have he : fderiv ℂ f u ∘L ContinuousLinearMap.inr ℂ E ℂ =
      d • (ContinuousLinearMap.id ℂ ℂ) := by
    have hc := hf.differentiableAt.hasFDerivAt.comp u.2 hpair
    convert! hc.unique hd.hasFDerivAt using 1
    ext z
    simp [mul_comm]
  have hi : (fderiv ℂ f u ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [he]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • (ContinuousLinearMap.id ℂ ℂ)) <;>
      ext <;> simp [smul_smul, hd0]
  have hc : ContDiffAt ℂ ω f u := hf.contDiffAt
  let ψ := hc.implicitFunction (by simp) hi
  exact ⟨ψ, (hc.contDiffAt_implicitFunction (by simp) hi).analyticAt,
    hc.implicitFunction_apply_self (by simp) hi,
    hc.eventually_apply_implicitFunction (by simp) hi,
    hc.eventually_apply_eq_iff_implicitFunction (by simp) hi⟩
theorem normalized_implicit_family_germ
    (f : (ℂ × ℂ) × ℂ → ℂ) (b c v d : ℂ) (g : ℂ → ℂ → ℂ)
    (hf : AnalyticAt ℂ f ((b, 0), c))
    (hf0 : f ((b, 0), c) = v)
    (hd : HasDerivAt (fun y => f ((b, 0), y)) d c) (hd0 : d ≠ 0)
    (hg : ∀ᶠ β in 𝓝 b, ContinuousAt (g β) 0 ∧ g β 0 = c ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), f ((β, t), g β t) = v) :
    ∃ ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ ψ (b, 0) ∧
      ∀ᶠ β in 𝓝 b, (fun t => ψ (β, t)) =ᶠ[𝓝 (0 : ℂ)] g β := by
  obtain ⟨ψ, hψ, hψ0, _, huniq⟩ :=
    analytic_scalar_implicit_function f ((b, 0), c) d hf hd hd0
  obtain ⟨V, hVU, hVo, huV⟩ := _root_.mem_nhds_iff.mp huniq
  have hbV : ∀ᶠ β in 𝓝 b, ((β, (0 : ℂ)), c) ∈ V :=
    (show ContinuousAt (fun β : ℂ => ((β, (0 : ℂ)), c)) b by fun_prop)
      (hVo.mem_nhds huV)
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hg, hbV] with β hβ hβV
  have htV : ∀ᶠ t in 𝓝 (0 : ℂ), ((β, t), g β t) ∈ V := by
    have hc : ContinuousAt (fun t : ℂ => ((β, t), g β t)) 0 :=
      (continuousAt_const.prodMk continuousAt_id).prodMk hβ.1
    apply hc
    simpa only [hβ.2.1] using hVo.mem_nhds hβV
  filter_upwards [htV, hβ.2.2] with t ht he
  exact (hVU ht).mp (he.trans hf0.symm)
end EHP
end
section
open Complex Filter Metric Set
open scoped Topology ContDiff
namespace EHP
def fiberDerivative (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  fderiv ℂ f z (0, 1)
def fiberIteratedDerivative (j : ℕ) (f : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  fiberDerivative^[j] f
theorem fiberDerivative_analyticAt (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ)
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fiberDerivative f) z := by
  exact ((hf.fderiv.contDiffAt : ContDiffAt ℂ ω (fderiv ℂ f) z).clm_apply
    contDiffAt_const).analyticAt
theorem fiberIteratedDerivative_analyticAt (j : ℕ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ)
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fiberIteratedDerivative j f) z := by
  induction j with
  | zero => exact hf
  | succ j ih =>
      simpa only [fiberIteratedDerivative, Function.iterate_succ_apply'] using
        fiberDerivative_analyticAt _ z ih
theorem fiberDerivative_eq_deriv (f : ℂ × ℂ → ℂ) (b t : ℂ)
    (hf : AnalyticAt ℂ f (b, t)) :
    fiberDerivative f (b, t) = deriv (fun s => f (b, s)) t := by
  have hpair : HasFDerivAt (fun s : ℂ => (b, s))
      (ContinuousLinearMap.inr ℂ ℂ ℂ) t := by
    convert! (hasFDerivAt_const b t).prodMk (hasFDerivAt_id t) using 1
  have hd := hf.differentiableAt.hasFDerivAt.comp t hpair
  simpa only [fiberDerivative, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using hd.hasDerivAt.deriv.symm
theorem fiberIteratedDerivative_eq_iteratedDeriv
    (j : ℕ) (f : ℂ × ℂ → ℂ) (b t : ℂ) (hf : AnalyticAt ℂ f (b, t)) :
    fiberIteratedDerivative j f (b, t) = iteratedDeriv j (fun s => f (b, s)) t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
      simp only [fiberIteratedDerivative, Function.iterate_succ_apply']
      change fiberDerivative (fiberIteratedDerivative j f) (b, t) = _
      rw [fiberDerivative_eq_deriv _ b t (fiberIteratedDerivative_analyticAt j f _ hf),
        iteratedDeriv_succ]
      apply Filter.EventuallyEq.deriv_eq
      have ha : ∀ᶠ s in 𝓝 t, AnalyticAt ℂ f (b, s) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto hf.eventually_analyticAt
      filter_upwards [ha] with s hs
      exact ih s hs
theorem analyticAt_fiber_iteratedDeriv (f : ℂ × ℂ → ℂ) (b t : ℂ)
    (hf : AnalyticAt ℂ f (b, t)) (j : ℕ) :
    AnalyticAt ℂ (fun β => iteratedDeriv j (fun s => f (β, s)) t) b := by
  have ha : AnalyticAt ℂ (fun β => fiberIteratedDerivative j f (β, t)) b :=
    (fiberIteratedDerivative_analyticAt j f (b, t) hf).comp
      (f := fun β : ℂ => (β, t)) (x := b)
      (by exact (contDiffAt_id.prodMk contDiffAt_const :
        ContDiffAt ℂ ω (fun β : ℂ => (β, t)) b).analyticAt)
  apply ha.congr
  have he : ∀ᶠ β in 𝓝 b, AnalyticAt ℂ f (β, t) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto hf.eventually_analyticAt
  filter_upwards [he] with β hβ
  exact fiberIteratedDerivative_eq_iteratedDeriv j f β t hβ
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators ContDiff
namespace EHP
def homogenizedFamily (n : ℕ) (F : ℂ → ℂ[X]) (u : (ℂ × ℂ) × ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (F u.1.1).coeff j * u.1.2 ^ (n - j) * u.2 ^ j
theorem homogenizedFamily_eq (n : ℕ) (F : ℂ → ℂ[X]) (β t y : ℂ)
    (hn : (F β).natDegree = n) :
    homogenizedFamily n F ((β, t), y) =
      bivariateEval (homogenizedPolynomial (F β)) t y := by
  rw [homogenizedPolynomial_eval, eval_eq_sum_range]
  simp only [natDegree_scaleRoots, coeff_scaleRoots, hn, homogenizedFamily]
theorem homogenizedFamily_analyticAt (n : ℕ) (F : ℂ → ℂ[X]) (β t y : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun b => (F b).coeff j) β) :
    AnalyticAt ℂ (homogenizedFamily n F) ((β, t), y) := by
  unfold homogenizedFamily
  apply Finset.analyticAt_fun_sum
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hβ : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.1.1) ((β, t), y) := by
    exact (show ContDiffAt ℂ ω (fun u : (ℂ × ℂ) × ℂ => u.1.1) ((β,t),y)
      from contDiffAt_fst.fst).analyticAt
  have ht : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.1.2) ((β, t), y) := by
    exact (show ContDiffAt ℂ ω (fun u : (ℂ × ℂ) × ℂ => u.1.2) ((β,t),y)
      from contDiffAt_fst.snd).analyticAt
  have hy : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.2) ((β, t), y) := by
    exact (contDiffAt_snd : ContDiffAt ℂ ω Prod.snd ((β,t),y)).analyticAt
  exact ((hF j hjn).comp (f := fun u : (ℂ × ℂ) × ℂ => u.1.1) hβ).mul
    (ht.pow (n-j)) |>.mul (hy.pow j)
theorem exterior_multiplier_parameter_germ
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hdata : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1) :
    ∃ ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ ψ (b, 0) ∧
      ∀ᶠ β in 𝓝 b, (fun t => ψ (β, t)) =ᶠ[𝓝 (0 : ℂ)] g β := by
  have hb := hdata.self_of_nhds
  have he (y : ℂ) : homogenizedFamily n F ((b, 0), y) = y ^ n := by
    rw [homogenizedFamily_eq n F b 0 y hb.2.1,
      homogenizedPolynomial_eval_zero _ hb.1, hb.2.1]
  apply normalized_implicit_family_germ (homogenizedFamily n F) b 1 1 (n : ℂ) g
  · exact homogenizedFamily_analyticAt n F b 0 1 hF
  · rw [he, one_pow]
  · convert! (hasDerivAt_id (1 : ℂ)).pow n using 1 <;>
      simp only [he, id_eq, mul_one, one_pow] <;> rfl
  · exact Nat.cast_ne_zero.mpr hn.ne'
  · filter_upwards [hdata] with β hβ
    refine ⟨hβ.2.2.2.1.continuousAt, hβ.2.2.1, ?_⟩
    filter_upwards [hβ.2.2.2.2] with t ht
    rwa [homogenizedFamily_eq n F β t (g β t) hβ.2.1]
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators ContDiff
namespace EHP
def jointExteriorJacobian (ψ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ψ z - z.2 * fiberDerivative ψ z
theorem jointExteriorJacobian_analyticAt (ψ : ℂ × ℂ → ℂ) (z : ℂ × ℂ)
    (hψ : AnalyticAt ℂ ψ z) : AnalyticAt ℂ (jointExteriorJacobian ψ) z := by
  exact hψ.sub (((contDiffAt_snd : ContDiffAt ℂ ω Prod.snd z).analyticAt).mul
    (fiberDerivative_analyticAt ψ z hψ))
theorem jointExteriorJacobian_germ
    (ψ : ℂ × ℂ → ℂ) (g : ℂ → ℂ) (b : ℂ)
    (hψ : AnalyticAt ℂ ψ (b, 0))
    (he : (fun t => ψ (b, t)) =ᶠ[𝓝 (0 : ℂ)] g) :
    (fun t => jointExteriorJacobian ψ (b, t)) =ᶠ[𝓝 (0 : ℂ)] exteriorJacobian g := by
  have ha : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ ψ (b, t) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto hψ.eventually_analyticAt
  filter_upwards [he, he.deriv, ha] with t ht hd hta
  simp only [jointExteriorJacobian, exteriorJacobian, ht,
    fiberDerivative_eq_deriv ψ b t hta, hd]
theorem exterior_jacobian_square_root_parameter_germ
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hg : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ᶠ β in 𝓝 b, H β 0 = 1 ∧ ContinuousAt (H β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), H β t ^ 2 = exteriorJacobian (g β) t) :
    ∃ Ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ Ψ (b, 0) ∧
      ∀ᶠ β in 𝓝 b, (fun t => Ψ (β, t)) =ᶠ[𝓝 (0 : ℂ)] H β := by
  obtain ⟨ψ, hψ, he⟩ := exterior_multiplier_parameter_germ n hn F g b hF hg
  let f : (ℂ × ℂ) × ℂ → ℂ := fun u => u.2 ^ 2 - jointExteriorJacobian ψ u.1
  have hψ0 : ψ (b, 0) = 1 :=
    (he.self_of_nhds.self_of_nhds).trans hg.self_of_nhds.2.2.1
  have hJ0 : jointExteriorJacobian ψ (b, 0) = 1 := by
    simp only [jointExteriorJacobian, zero_mul, sub_zero, hψ0]
  have hf : AnalyticAt ℂ f ((b, 0), 1) := by
    have hs := (contDiffAt_snd : ContDiffAt ℂ ω Prod.snd (((b,0),1) : (ℂ × ℂ) × ℂ)).analyticAt
    have ht := (contDiffAt_fst : ContDiffAt ℂ ω Prod.fst (((b,0),1) : (ℂ × ℂ) × ℂ)).analyticAt
    exact (hs.pow 2).sub ((jointExteriorJacobian_analyticAt ψ _ hψ).comp
      (f := fun u : (ℂ × ℂ) × ℂ => u.1) (x := ((b,0),1)) ht)
  have hd : HasDerivAt (fun y => f ((b,0),y)) 2 1 := by
    convert! ((hasDerivAt_id (1 : ℂ)).pow 2).sub_const
      (jointExteriorJacobian ψ (b,0)) using 1 <;> norm_num
  apply normalized_implicit_family_germ f b 1 0 2 H hf
    (by simp only [f, hJ0, one_pow, sub_self]) hd (by norm_num)
  have ha : ∀ᶠ β in 𝓝 b, AnalyticAt ℂ ψ (β,0) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto hψ.eventually_analyticAt
  filter_upwards [he, ha, hH] with β hβ hβa hβH
  refine ⟨hβH.2.1, hβH.1, ?_⟩
  filter_upwards [hβH.2.2, jointExteriorJacobian_germ ψ (g β) β hβa hβ] with t ht hJ
  change H β t ^ 2 - jointExteriorJacobian ψ (β,t) = 0
  rw [ht, hJ, sub_self]
theorem exterior_jacobian_coefficient_analyticAt
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hg : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ᶠ β in 𝓝 b, H β 0 = 1 ∧ ContinuousAt (H β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), H β t ^ 2 = exteriorJacobian (g β) t) (j : ℕ) :
    AnalyticAt ℂ (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) b := by
  obtain ⟨Ψ, hΨ, he⟩ := exterior_jacobian_square_root_parameter_germ n hn F g H b hF hg hH
  have hcoef : AnalyticAt ℂ (fun β =>
      iteratedDeriv j (fun t => Ψ (β,t)) 0 / (j.factorial : ℂ)) b :=
    (analyticAt_fiber_iteratedDeriv Ψ b 0 hΨ j).div_const
  apply hcoef.congr
  filter_upwards [he] with β hβ
  rw [hβ.iteratedDeriv_eq j]
end EHP
end
section
open Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
theorem analytic_family_value_of_coefficient_bound
    (H : ℂ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (B : ℝ)
    (hHa : ∀ β ∈ U, AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1))
    (hcoef : ∀ j : ℕ, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U)
    (hbound : ∀ β ∈ U, ∀ j : ℕ, ‖iteratedDeriv j (H β) 0 / (j.factorial : ℂ)‖ ≤ B)
    (t : ℂ) (ht : ‖t‖ < 1) : AnalyticOnNhd ℂ (fun β => H β t) U := by
  let a : ℕ → ℂ → ℂ := fun j β => t ^ j * (iteratedDeriv j (H β) 0 / (j.factorial : ℂ))
  have hs : Summable (fun j : ℕ => ‖t‖ ^ j * B) :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_right B
  have hd : ∀ j, DifferentiableOn ℂ (a j) U := by
    intro j
    exact (analyticOnNhd_const.mul (hcoef j)).differentiableOn
  have hb : ∀ j β, β ∈ U → ‖a j β‖ ≤ ‖t‖ ^ j * B := by
    intro j β hβ
    dsimp only [a]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hbound β hβ j) (pow_nonneg (norm_nonneg t) j)
  have hsum := differentiableOn_tsum_of_summable_norm hs hd hU hb
  have he : EqOn (fun β => ∑' j, a j β) (fun β => H β t) U := by
    intro β hβ
    obtain ⟨r, htr, hr1⟩ := exists_between ht
    have hr : 0 < r := (norm_nonneg t).trans_lt htr
    have ha : AnalyticOnNhd ℂ (H β) (closedBall (0 : ℂ) r) :=
      (hHa β hβ).mono (closedBall_subset_ball hr1)
    exact (analytic_taylor_hasSum_on_disk (H β) r hr ha t htr).tsum_eq
  exact (hsum.congr he.symm).analyticOnNhd hU
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology BigOperators ENNReal
namespace EHP
theorem exterior_coefficient_uniform_bound (p : ℂ[X]) [UBound p.natDegree] [CLSH] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) (j : ℕ) :
    ‖iteratedDeriv j H 0 / (j.factorial : ℂ)‖ ≤
      mobiusUniversalBound p.natDegree / (2 * Real.pi) + 1 := by
  let u : ℕ → ℂ := fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)
  have he := exterior_length_parseval p hp (by omega) hcv g hg0 hga hg H hHa hH
  obtain ⟨hs, hsum⟩ := square_coefficients_summable_of_parseval u (length p)
    (length_lt_top p (by omega)).ne he
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (length_le_mobiusUniversalBound p.natDegree hn p hp rfl)
  rw [ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg p.natDegree hn)] at hle
  have htotal : (∑' k : ℕ, ‖u k‖ ^ 2) ≤ mobiusUniversalBound p.natDegree / (2 * Real.pi) := by
    rw [le_div_iff₀ Real.two_pi_pos]
    nlinarith [hsum]
  have hsingle : ‖u j‖ ^ 2 ≤ ∑' k : ℕ, ‖u k‖ ^ 2 :=
    hs.le_tsum j (fun k _ => sq_nonneg ‖u k‖)
  change ‖u j‖ ≤ _
  nlinarith [sq_nonneg (‖u j‖ - 1/2)]
theorem exterior_square_root_analytic_in_parameter
    (n : ℕ) [UBound n] [CLSH] (hn : 2 ≤ n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1)
    (hg : ∀ β ∈ U, g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ β ∈ U, H β 0 = 1 ∧ AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H β t ^ 2 = exteriorJacobian (g β) t)
    (t : ℂ) (ht : ‖t‖ < 1) : AnalyticOnNhd ℂ (fun β => H β t) U := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hcoef (j : ℕ) : AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U := by
    intro b hb
    apply exterior_jacobian_coefficient_analyticAt n (by omega) F g H b
      (fun j hj => hFa j hj b hb) _ _ j
    · filter_upwards [hU.mem_nhds hb] with β hβ
      refine ⟨(hF β hβ).1, (hF β hβ).2.1, (hg β hβ).1, (hg β hβ).2.1 0 h0, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds h0] with s hs
      exact (hg β hβ).2.2 s hs
    · filter_upwards [hU.mem_nhds hb] with β hβ
      refine ⟨(hH β hβ).1, ((hH β hβ).2.1 0 h0).continuousAt, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds h0] with s hs
      exact (hH β hβ).2.2 s hs
  apply analytic_family_value_of_coefficient_bound H U hU
    (mobiusUniversalBound n / (2 * Real.pi) + 1)
    (fun β hβ => (hH β hβ).2.1) hcoef _ t ht
  intro β hβ j
  haveI : UBound (F β).natDegree := by rw [(hF β hβ).2.1]; infer_instance
  have hb := exterior_coefficient_uniform_bound (F β) (hF β hβ).1
    (by simpa only [(hF β hβ).2.1] using hn) (hF β hβ).2.2
    (g β) (H β) (hg β hβ).1 (hg β hβ).2.1 (hg β hβ).2.2
    (hH β hβ).2.1 (hH β hβ).2.2 j
  simpa only [(hF β hβ).2.1] using hb
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal
namespace EHP
def radialRootVector (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x R : ℝ)
    (z : ℝ × ZMod m) : ℂ :=
  (Real.sqrt (2*(max z.1 R)^(x-1)/(m : ℝ)) : ℝ) *
    (H ((((c/max z.1 R)^x : ℝ) : ℂ)*ZMod.stdAddChar z.2)-1)
theorem radialRootVector_continuous (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) (ν : ZMod m) :
    Continuous (fun r : ℝ => radialRootVector m H c x R (r,ν)) := by
  have hR : 0 < R := hc.trans hRc
  have hmax (r : ℝ) : 0 < max r R := hR.trans_le (le_max_right r R)
  have hcm : Continuous (fun r : ℝ => max r R) := continuous_id.max continuous_const
  have hdiv : Continuous (fun r : ℝ => c/max r R) :=
    continuous_const.div hcm (fun r => (hmax r).ne')
  have hq : Continuous (fun r : ℝ => (c/max r R)^x) :=
    hdiv.rpow_const (fun r => Or.inl (div_pos hc (hmax r)).ne')
  have hpoint : ∀ r : ℝ, ((((c/max r R)^x : ℝ) : ℂ)*ZMod.stdAddChar ν) ∈ ball (0 : ℂ) 1 := by
    intro r
    have hpos : 0 < c/max r R := div_pos hc (hmax r)
    have hlt : c/max r R < 1 := (div_lt_one (hmax r)).mpr (hRc.trans_le (le_max_right r R))
    simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos x), AddChar.norm_apply, mul_one]
      using Real.rpow_lt_one hpos.le hlt hx
  have hval : Continuous (fun r : ℝ => H ((((c/max r R)^x : ℝ) : ℂ)*ZMod.stdAddChar ν)) :=
    hHa.continuousOn.comp_continuous ((Complex.continuous_ofReal.comp hq).mul continuous_const) hpoint
  have hweight : Continuous (fun r : ℝ => Real.sqrt (2*(max r R)^(x-1)/(m : ℝ))) :=
    ((continuous_const.mul (hcm.rpow_const (fun r => Or.inl (hmax r).ne'))).div_const _).sqrt
  exact (Complex.continuous_ofReal.comp hweight).mul (hval.sub continuous_const)
theorem measurable_finite_second_variable {X ι Y : Type*}
    [MeasurableSpace X] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [AddCommMonoid Y] [MeasurableSpace Y] [MeasurableAdd₂ Y]
    (f : X × ι → Y) (hf : ∀ i, Measurable (fun x => f (x,i))) : Measurable f := by
  classical
  have he : f = fun z => ∑ i : ι, if z.2 = i then f (z.1,i) else 0 := by
    funext z
    simp
  rw [he]
  exact Finset.measurable_sum _ (fun i _ =>
    ((hf i).comp measurable_fst).piecewise
      (measurable_snd (measurableSet_singleton i)) measurable_const)
theorem radialRootVector_measurable (m : ℕ) [NeZero m]
    [MeasurableSpace (ZMod m)] [MeasurableSingletonClass (ZMod m)]
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) :
    Measurable (radialRootVector m H c x R) := by
  apply measurable_finite_second_variable
  intro ν
  exact (radialRootVector_continuous m H hHa c x R hc hx hRc ν).measurable
theorem radialRootVector_norm_sq (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (c x R r : ℝ) (hR : 0 < R) (hr : R ≤ r) (ν : ZMod m) :
    ‖radialRootVector m H c x R (r,ν)‖^2 =
      (2*r^(x-1)/(m : ℝ)) * ‖H ((((c/r)^x : ℝ) : ℂ)*ZMod.stdAddChar ν)-1‖^2 := by
  have hr0 : 0 < r := hR.trans_le hr
  unfold radialRootVector
  rw [max_eq_left hr, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
theorem radialRootVector_integral (m : ℕ) [NeZero m]
    [MeasurableSpace (ZMod m)] [MeasurableSingletonClass (ZMod m)]
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R)
    (hi : IntegrableOn (radialRootEnergy m H c x) (Ioi R)) :
    (∫⁻ z, ENNReal.ofReal (‖radialRootVector m H c x R z‖^2)
      ∂((volume.restrict (Ioi R)).prod Measure.count)) =
        ENNReal.ofReal (∫ r in Ioi R, radialRootEnergy m H c x r) := by
  have hm := radialRootVector_measurable m H hHa c x R hc hx hRc
  have hR : 0 < R := hc.trans hRc
  rw [lintegral_prod _ ((hm.norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  simp only [lintegral_count, tsum_fintype]
  rw [ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialRootEnergy_nonneg m H c x r (hR.trans hr).le)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  congr 1
  simp only [radialRootVector_norm_sq m H c x R r hR hr.le]
  unfold radialRootEnergy
  rw [← Finset.mul_sum]
  ring
end EHP
end
section
open Complex Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace EHP
theorem integrated_analytic_energy_growth {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (H : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => H x β))
    (β : ℂ) (hβ : ‖β‖ < r) :
    (∫⁻ x, ENNReal.ofReal (‖H x β‖ ^ 2) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (‖H x 0‖ ^ 2) ∂μ) +
      ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r)) *
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x,
            ENNReal.ofReal (‖H x (circleMap 0 r θ)‖ ^ 2) ∂μ) := by
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply closedBall_subset_ball hrR
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hcont (x : X) : Continuous (fun θ => H x (circleMap 0 r θ)) :=
    (ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle
  have hjoint : Measurable (Function.uncurry (fun θ x => H x (circleMap 0 r θ))) :=
    measurable_uncurry_of_continuous_of_measurable hcont (fun θ => hm _ (hcircle θ))
  let e := seriesPerturbationFactor (‖β‖ / r)
  have he : 0 ≤ e := seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hr.le)
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self (hr.trans hrR)
  have hpoint (x : X) : ENNReal.ofReal (‖H x β‖ ^ 2) ≤
      ENNReal.ofReal (‖H x 0‖ ^ 2) + ENNReal.ofReal e *
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖H x (circleMap 0 r θ)‖ ^ 2)) := by
    have hb := analytic_square_norm_change_le_mean (H x) r hr
      ((ha x).mono (closedBall_subset_ball hrR)) β hβ
    have hmean := ofReal_circleAverage_norm (fun w => H x w ^ 2) r ((hcont x).pow 2)
    simp only [norm_pow] at hmean
    have hnon : 0 ≤ Real.circleAverage (fun w => ‖H x w‖ ^ 2) 0 r :=
      Real.circleAverage_nonneg_of_nonneg fun w _ => sq_nonneg _
    rw [← hmean, ← ENNReal.ofReal_mul he,
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg he hnon)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [e]
    linarith
  calc
    (∫⁻ x, ENNReal.ofReal (‖H x β‖ ^ 2) ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal (‖H x 0‖ ^ 2) + ENNReal.ofReal e *
          ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖H x (circleMap 0 r θ)‖ ^ 2)) ∂μ :=
      lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_add_left (((hm 0 h0).norm.pow_const 2).ennreal_ofReal),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ (by
          exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos))),
        lintegral_lintegral_swap
          ((hjoint.comp measurable_swap).norm.pow_const 2).ennreal_ofReal.aemeasurable]
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
section Flow
variable (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
end Flow
end EHP
end
section
open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem inverse_circle_length_le_universal (p : ℂ[X]) [UBound p.natDegree] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (w : ℂ) (T : ℝ) (hT : 0 < T) :
    μH[1] (p.eval ⁻¹' sphere w T) ≤
      ENNReal.ofReal (mobiusUniversalBound p.natDegree * T ^ ((p.natDegree : ℝ)⁻¹)) := by
  let q := p - C w
  let r := T ^ ((p.natDegree : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hT _
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp (by omega) w
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hpow : r ^ q.natDegree = T := by
    rw [hd]
    exact Real.rpow_inv_natCast_pow hT.le (by omega)
  have hset : {z : ℂ | ‖q.eval z‖ = r ^ q.natDegree} = p.eval ⁻¹' sphere w T := by
    ext z
    simp only [hpow, q, eval_sub, eval_C, mem_ofPred_eq, mem_preimage, mem_sphere,
      dist_eq_norm]
  have hs := length_scaleRoots_level q r hr
  rw [hset] at hs
  have hc : ENNReal.ofReal r * ENNReal.ofReal r⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  have hl : μH[1] (p.eval ⁻¹' sphere w T) =
      ENNReal.ofReal r * length (q.scaleRoots (r : ℂ)⁻¹) := by
    rw [hs, ← mul_assoc, hc, one_mul]
  rw [hl]
  have hb := length_le_mobiusUniversalBound p.natDegree hn (q.scaleRoots (r : ℂ)⁻¹)
    ((monic_scaleRoots_iff _).mpr hq) (by simpa only [natDegree_scaleRoots] using hd)
  calc
    _ ≤ ENNReal.ofReal r * ENNReal.ofReal (mobiusUniversalBound p.natDegree) := by
      gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hr.le]; congr 1; ring
end EHP
end
section
open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal
namespace EHP
theorem inverse_moved_real_target_length_le (p : ℂ[X]) [UBound p.natDegree] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (β : ℂ) (hβ : β.im ≠ 0)
    (K : Set ℂ) (hK : ∀ w ∈ K, w.im = 0) :
    μH[1] (p.eval ⁻¹' (mobius β '' K)) ≤
      ENNReal.ofReal (mobiusUniversalBound p.natDegree *
        (1 / (2 * |β.im|)) ^ ((p.natDegree : ℝ)⁻¹)) := by
  have hsub : mobius β '' K ⊆
      sphere ((1 / (2 * β.im) : ℝ) * I) (1 / (2 * |β.im|)) := by
    rintro u ⟨w, hw, rfl⟩
    have he : (w.re : ℂ) = w := by
      apply Complex.ext <;> simp [hK w hw]
    rw [← he]
    exact mobius_real_mem_circle β hβ w.re
  exact (measure_mono (preimage_mono hsub)).trans
    (inverse_circle_length_le_universal p hp hn _ _ (by positivity))
end EHP
end
section
open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology ENNReal
namespace EHP
theorem continuousAt_seriesPerturbationFactor (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) :
    ContinuousAt seriesPerturbationFactor q := by
  have hs : Real.sqrt (1 - q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hd : ContinuousAt (fun t : ℝ => t / Real.sqrt (1 - t ^ 2)) q :=
    continuousAt_id.div ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt) hs
  exact hd.add (hd.pow 2)
end EHP
end
section
open Complex Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace EHP
theorem integrated_energy_growth_of_uniform_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (H : X → ℂ → ℂ) (R r B : ℝ)
    (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B)
    (ha : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => H x β))
    (hbound : ∀ β ∈ ball (0 : ℂ) R,
      (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤ ENNReal.ofReal B)
    (β : ℂ) (hβ : ‖β‖ < r) :
    (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (‖H x 0‖^2) ∂μ) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖/r)*B) := by
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply closedBall_subset_ball hrR
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hmean : (ENNReal.ofReal (2*Real.pi))⁻¹ *
      (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ x, ENNReal.ofReal (‖H x (circleMap 0 r θ)‖^2) ∂μ) ≤
        ENNReal.ofReal B := by
    calc
      _ ≤ (ENNReal.ofReal (2*Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2*Real.pi), ENNReal.ofReal B := by
        gcongr
        exact hbound _ (hcircle _)
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
        rw [mul_left_comm, ENNReal.inv_mul_cancel
          (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ENNReal.ofReal_ne_top, mul_one]
  have hg := integrated_analytic_energy_growth μ H R r hr hrR ha hm β hβ
  have he : 0 ≤ seriesPerturbationFactor (‖β‖/r) :=
    seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hr.le)
  exact hg.trans (by
    rw [ENNReal.ofReal_mul he]
    gcongr)
theorem integrated_energy_growth_open_disk {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (H : X → ℂ → ℂ) (R B : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B)
    (ha : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => H x β))
    (hbound : ∀ β ∈ ball (0 : ℂ) R,
      (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤ ENNReal.ofReal B)
    (β : ℂ) (hβ : ‖β‖ < R) :
    (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (‖H x 0‖^2) ∂μ) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖/R)*B) := by
  have hq0 : 0 ≤ ‖β‖/R := div_nonneg (norm_nonneg _) hR.le
  have hq1 : ‖β‖/R < 1 := (div_lt_one hR).mpr hβ
  have hc : ContinuousAt (fun r : ℝ => seriesPerturbationFactor (‖β‖/r)*B) R :=
    ((continuousAt_seriesPerturbationFactor _ hq0 hq1).comp
      (continuousAt_const.div continuousAt_id hR.ne')).mul continuousAt_const
  apply ge_of_tendsto ((tendsto_const_nhds.add (ENNReal.tendsto_ofReal hc.tendsto)).mono_left
    (nhdsWithin_le_nhds : 𝓝[<] R ≤ 𝓝 R))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hR).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hβ).filter_mono nhdsWithin_le_nhds] with r hr hr0 hβr
  exact integrated_energy_growth_of_uniform_bound μ H R r B hr0 hr hB ha hm hbound β hβr
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal
namespace EHP
theorem seriesPerturbationFactor_le_two_div (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    seriesPerturbationFactor q ≤ 2*q/(1-q) := by
  have hden : 0 < 1-q := sub_pos.mpr hq1
  have hden2 : 0 < 1-q^2 := by nlinarith
  have hs : 1-q ≤ Real.sqrt (1-q^2) := (Real.le_sqrt hden.le hden2.le).mpr (by nlinarith)
  have hfirst : q/Real.sqrt (1-q^2) ≤ q/(1-q) :=
    div_le_div_of_nonneg_left hq0 hden hs
  have hsecond : (q/Real.sqrt (1-q^2))^2 ≤ q/(1-q) := by
    rw [div_pow, Real.sq_sqrt hden2.le, div_le_div_iff₀ hden2 hden]
    nlinarith
  unfold seriesPerturbationFactor
  calc
    _ ≤ q/(1-q)+q/(1-q) := add_le_add hfirst hsecond
    _ = _ := by ring
theorem radialRootVector_analytic_in_parameter (m : ℕ) [NeZero m]
    (H : ℂ → ℂ → ℂ) (U : Set ℂ) (c x R : ℝ)
    (hc : 0 < c) (hx : 0 < x) (hRc : c < R)
    (ha : ∀ t ∈ ball (0 : ℂ) 1, AnalyticOnNhd ℂ (fun β => H β t) U)
    (z : ℝ × ZMod m) :
    AnalyticOnNhd ℂ (fun β => radialRootVector m (H β) c x R z) U := by
  have hR : 0 < R := hc.trans hRc
  have hm : 0 < max z.1 R := hR.trans_le (le_max_right _ _)
  have hq : 0 < c/max z.1 R := div_pos hc hm
  have hqt : c/max z.1 R < 1 := (div_lt_one hm).mpr (hRc.trans_le (le_max_right _ _))
  have ht : ((((c/max z.1 R)^x : ℝ) : ℂ)*ZMod.stdAddChar z.2) ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hq x), AddChar.norm_apply, mul_one] using
      Real.rpow_lt_one hq.le hqt hx
  exact analyticOnNhd_const.mul ((ha _ ht).sub analyticOnNhd_const)
theorem radialRootEnergy_variation (m : ℕ) [NeZero m]
    (H : ℂ → ℂ → ℂ) (b c x R E : ℝ) (hb : 0 < b)
    (hc : 0 < c) (hx : 0 < x) (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (ha : ∀ β ∈ ball (0 : ℂ) b, AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1))
    (hparam : ∀ t ∈ ball (0 : ℂ) 1,
      AnalyticOnNhd ℂ (fun β => H β t) (ball (0 : ℂ) b))
    (h0 : ∀ β ∈ ball (0 : ℂ) b, H β 0 = 1)
    (h1 : ∀ β ∈ ball (0 : ℂ) b, deriv (H β) 0 = 0)
    (hu : ∀ β ∈ ball (0 : ℂ) b, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2))
    (hE : ∀ β ∈ ball (0 : ℂ) b, (∑' k : ℕ,
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2) ≤ E)
    (β : ℂ) (hβ : ‖β‖ < b) :
    (∫ r in Ioi R, radialRootEnergy m (H β) c x r) -
      (∫ r in Ioi R, radialRootEnergy m (H 0) c x r) ≤
        2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4)))*‖β‖/(b-‖β‖) := by
  letI : MeasurableSpace (ZMod m) := ⊤
  letI : MeasurableSingletonClass (ZMod m) := ⟨fun _ => trivial⟩
  let μ : Measure (ℝ × ZMod m) := (volume.restrict (Ioi R)).prod Measure.count
  let V : (ℝ × ZMod m) → ℂ → ℂ := fun z t => radialRootVector m (H t) c x R z
  let B : ℝ := 2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))
  have hb0 : (0 : ℂ) ∈ ball 0 b := mem_ball_self hb
  have hβb : β ∈ ball (0 : ℂ) b := by simpa only [mem_ball, dist_zero_right] using hβ
  have hR : 0 < R := hc.trans hRc
  have hE0 : 0 ≤ E := (tsum_nonneg (fun _ => sq_nonneg _)).trans (hE 0 hb0)
  have hden : 0 < 1-(c/R)^4 := sub_pos.mpr
    (pow_lt_one₀ (div_pos hc hR).le ((div_lt_one hR).mpr hRc) (by norm_num))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have he (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :=
    radialRootEnergy_integral_bound m (H t) (ha t ht) (h0 t ht) (h1 t ht)
      c x R E hc hx hmx hRc (hu t ht) (hE t ht)
  have hvec (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      (∫⁻ z, ENNReal.ofReal (‖V z t‖^2) ∂μ) =
        ENNReal.ofReal (∫ r in Ioi R, radialRootEnergy m (H t) c x r) :=
    radialRootVector_integral m (H t) (ha t ht) c x R hc hx hRc (he t ht).1
  have hbound (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      (∫⁻ z, ENNReal.ofReal (‖V z t‖^2) ∂μ) ≤ ENNReal.ofReal B := by
    rw [hvec t ht]
    exact ENNReal.ofReal_le_ofReal (he t ht).2
  have hg := integrated_energy_growth_open_disk μ V b B hb hB
    (fun z => radialRootVector_analytic_in_parameter m H _ c x R hc hx hRc hparam z)
    (fun t ht => radialRootVector_measurable m (H t) (ha t ht) c x R hc hx hRc)
    hbound β hβ
  rw [hvec β hβb, hvec 0 hb0] at hg
  have hnon (t : ℂ) : 0 ≤ ∫ r in Ioi R, radialRootEnergy m (H t) c x r := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialRootEnergy_nonneg m (H t) c x r (hR.trans hr).le
  have heps : 0 ≤ seriesPerturbationFactor (‖β‖/b)*B :=
    mul_nonneg (seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hb.le)) hB
  have hgR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hg
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hnon β), ENNReal.toReal_ofReal (hnon 0),
    ENNReal.toReal_ofReal heps] at hgR
  have hfac := seriesPerturbationFactor_le_two_div (‖β‖/b)
    (div_nonneg (norm_nonneg _) hb.le) ((div_lt_one hb).mpr hβ)
  calc
    _ ≤ seriesPerturbationFactor (‖β‖/b)*B := by linarith
    _ ≤ (2*(‖β‖/b)/(1-‖β‖/b))*B := mul_le_mul_of_nonneg_right hfac hB
    _ = _ := by change _ = 2*B*‖β‖/(b-‖β‖); field_simp
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
theorem radialRootExcess_variation (m : ℕ) (hm : 2 ≤ m) [NeZero m]
    (H : ℂ → ℂ → ℂ) (b c x R E : ℝ) (hb : 0 < b)
    (hc : 0 < c) (hx : 0 < x) (hx2 : x < 2) (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (ha : ∀ β ∈ ball (0 : ℂ) b, AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1))
    (hparam : ∀ t ∈ ball (0 : ℂ) 1,
      AnalyticOnNhd ℂ (fun β => H β t) (ball (0 : ℂ) b))
    (hcoef : ∀ j, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) (ball (0 : ℂ) b))
    (h0 : ∀ β ∈ ball (0 : ℂ) b, H β 0 = 1)
    (h1 : ∀ β ∈ ball (0 : ℂ) b, deriv (H β) 0 = 0)
    (hu : ∀ β ∈ ball (0 : ℂ) b, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2))
    (hE : ∀ β ∈ ball (0 : ℂ) b, (∑' k : ℕ,
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2) ≤ E)
    (β : ℂ) (hβ : ‖β‖ < b) :
    (∫ r in Ioi R, radialRootExcess m (H β) c x r) -
      (∫ r in Ioi R, radialRootExcess m (H 0) c x r) ≤
        (4*(Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4))) +
          2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))))*‖β‖/(b-‖β‖) := by
  have hβb : β ∈ ball (0 : ℂ) b := by simpa only [mem_ball, dist_zero_right] using hβ
  have hb0 : (0 : ℂ) ∈ ball 0 b := mem_ball_self hb
  have hlin := exteriorLinearTail_variation m hm H b c x R E hb hc hRc hx2 hcoef hu hE β hβ
  have hquad := radialRootEnergy_variation m H b c x R E hb hc hx hmx hRc
    ha hparam h0 h1 hu hE β hβ
  have he (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :=
    (radialRootExcess_integral m hm (H t) (ha t ht) (h0 t ht) (h1 t ht)
      c x R E hc hx hx2 hmx hRc (hu t ht) (hE t ht)).2
  rw [he β hβb, he 0 hb0]
  have hre : (exteriorLinearTail m (H β) c x R).re -
      (exteriorLinearTail m (H 0) c x R).re ≤
        ‖exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R‖ := by
    simpa only [sub_re] using Complex.re_le_norm
      (exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R)
  calc
    _ ≤ 4*‖exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R‖ +
        ((∫ r in Ioi R, radialRootEnergy m (H β) c x r) -
          ∫ r in Ioi R, radialRootEnergy m (H 0) c x r) := by linarith
    _ ≤ 4*((Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4)))*‖β‖/(b-‖β‖)) +
        2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4)))*‖β‖/(b-‖β‖) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hlin (by norm_num)) hquad
    _ = _ := by ring
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology BigOperators
namespace EHP
theorem exterior_square_root_coefficients_analytic
    (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hg : ∀ β ∈ U, g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ β ∈ U, H β 0 = 1 ∧ AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H β t^2 = exteriorJacobian (g β) t) :
    ∀ j, AnalyticOnNhd ℂ (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U := by
  have hzero : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  intro j b hb
  apply exterior_jacobian_coefficient_analyticAt n (by omega) F g H b
    (fun i hi => hFa i hi b hb) _ _ j
  · filter_upwards [hU.mem_nhds hb] with β hβ
    refine ⟨(hF β hβ).1, (hF β hβ).2, (hg β hβ).1, (hg β hβ).2.1 0 hzero, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hzero] with t ht
    exact (hg β hβ).2.2 t ht
  · filter_upwards [hU.mem_nhds hb] with β hβ
    refine ⟨(hH β hβ).1, ((hH β hβ).2.1 0 hzero).continuousAt, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hzero] with t ht
    exact (hH β hβ).2.2 t ht
theorem exterior_straight_family_variation
    (n : ℕ) [UBound n] [CLSH] (hn : 2 ≤ n) [NeZero (2*n)]
    (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ) (b R : ℝ) (hb : 0 < b) (hR : 1 < R)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b))
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1)
    (hg : ∀ β ∈ ball (0 : ℂ) b,
      g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ β ∈ ball (0 : ℂ) b,
      H β 0 = 1 ∧ deriv (H β) 0 = 0 ∧ AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H β t^2 = exteriorJacobian (g β) t)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(1/R)^2/((2-x)*Real.sqrt (1-(1/R)^4))) +
          2*(2*E*R^(-3*x)/(3*x*(1-(1/R)^4))))*‖β‖/(b-‖β‖) := by
  dsimp only
  have hcoeff := exterior_square_root_coefficients_analytic n hn F g H _ isOpen_ball hFa
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) hg
    (fun t ht => ⟨(hH t ht).1, (hH t ht).2.2.1, (hH t ht).2.2.2⟩)
  have hparam := exterior_square_root_analytic_in_parameter n hn F g H _ isOpen_ball
    hFa hF hg (fun t ht => ⟨(hH t ht).1, (hH t ht).2.2.1, (hH t ht).2.2.2⟩)
  have he (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :=
    haveI : UBound (F t).natDegree := (by rw [(hF t ht).2.1]; infer_instance)
    exterior_coefficient_square_sum_bound (F t) (hF t ht).1
      (by simpa only [(hF t ht).2.1] using hn) (hF t ht).2.2 (g t) (H t)
      (hg t ht).1 (hg t ht).2.1 (hg t ht).2.2
      (hH t ht).1 (hH t ht).2.1 (hH t ht).2.2.1 (hH t ht).2.2.2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx2 : (n : ℝ)⁻¹ < 2 := by
    have hh := (inv_le_one₀ hn0).mpr (by linarith : (1 : ℝ) ≤ n)
    linarith
  have hmx : (2*n : ℕ)*(n : ℝ)⁻¹ = 2 := by push_cast; field_simp
  have hv := radialRootExcess_variation (2*n) (by omega) H b 1 (n : ℝ)⁻¹ R
    (mobiusUniversalBound n/(2*Real.pi)-1) hb zero_lt_one (inv_pos.mpr hn0) hx2 hmx hR
    (fun t ht => (hH t ht).2.2.1)
    (fun t ht => hparam t (by simpa only [mem_ball, dist_zero_right] using ht)) hcoeff
    (fun t ht => (hH t ht).1) (fun t ht => (hH t ht).2.1)
    (fun t ht => (summable_nat_add_iff 2).mpr (he t ht).1)
    (fun t ht => by simpa only [(hF t ht).2.1] using (he t ht).2) β hβ
  have hi (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      (∫ r in Ioi R, twoRayRelativeDensity (F t) r) =
        ∫ r in Ioi R, radialRootExcess (2*n) (H t) 1 (n : ℝ)⁻¹ r := by
    have hdeg := (hF t ht).2.1
    letI : NeZero (2*(F t).natDegree) := ⟨by rw [hdeg]; omega⟩
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hh := twoRayRelativeDensity_eq (F t) (by rw [hdeg]; omega)
      (hF t ht).2.2 (g t) (H t) (hg t ht).1 (hg t ht).2.1 (hg t ht).2.2
      (hH t ht).2.2.2 (hF t ht).1 r (hR.trans hr)
    simpa only [hdeg] using hh
  rw [hi β (by simpa only [mem_ball, dist_zero_right] using hβ), hi 0 (mem_ball_self hb)]
  simpa only [Real.one_rpow, mul_one] using hv
theorem exists_exterior_family_data (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1) :
    ∃ g H : ℂ → ℂ → ℂ,
      (∀ β ∈ U, g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1,
          bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1) ∧
      (∀ β ∈ U, H β 0 = 1 ∧ deriv (H β) 0 = 0 ∧
        AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1, H β t^2 = exteriorJacobian (g β) t) := by
  classical
  have hex (β : ℂ) : ∃ g H : ℂ → ℂ, β ∈ U →
      (g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1,
          bivariateEval (homogenizedPolynomial (F β)) t (g t) = 1) ∧
      (H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t) := by
    by_cases hβ : β ∈ U
    · have hdeg : 0 < (F β).natDegree := by rw [(hF β hβ).2.1]; exact hn
      obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk
        (F β) (hF β hβ).1 hdeg (hF β hβ).2.2
      obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root
        (F β) hdeg g hg0 hga (fun t ht => (hg t ht).1)
      exact ⟨g, H, fun _ => ⟨⟨hg0, hga, fun t ht => (hg t ht).1⟩,
        ⟨hH0, hH1, hHa, fun t ht => (hH t ht).1⟩⟩⟩
    · exact ⟨fun _ => 1, fun _ => 1, fun h => (hβ h).elim⟩
  choose g H h using hex
  exact ⟨g, H, (fun β hβ => (h β hβ).1), (fun β hβ => (h β hβ).2)⟩
theorem exterior_straight_family_bound
    (n : ℕ) [UBound n] [CLSH] (hn : 2 ≤ n) [NeZero (2*n)]
    (F : ℂ → ℂ[X]) (b R : ℝ) (hb : 0 < b) (hR : 1 < R)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b))
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(1/R)^2/((2-x)*Real.sqrt (1-(1/R)^4))) +
          2*(2*E*R^(-3*x)/(3*x*(1-(1/R)^4))))*‖β‖/(b-‖β‖) := by
  obtain ⟨g, H, hg, hH⟩ := exists_exterior_family_data n (by omega) F _ hF
  exact exterior_straight_family_variation n hn F g H b R hb hR hFa hF hg hH β hβ
end EHP
end
section
open Polynomial Complex Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem twoRayRelativeDensity_scaleRoots (p : ℂ[X]) (hn : 0 < p.natDegree)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    twoRayRelativeDensity (p.scaleRoots (s : ℂ)) (s^p.natDegree*r) =
      (s/s^p.natDegree)*twoRayRelativeDensity p r := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsN : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
  have hnR : 0 < (p.natDegree : ℝ) := by exact_mod_cast hn
  have hf : 0 ≤ s/s^p.natDegree := (div_pos hs (pow_pos hs _)).le
  have hplus := inverseSpeed_scaleRoots p (s : ℂ) (r : ℂ) hsC
  have hminus := inverseSpeed_scaleRoots p (s : ℂ) (-(r : ℂ)) hsC
  simp only [hsN, ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_neg] at hplus hminus
  have hpower : (s^p.natDegree*r)^((p.natDegree : ℝ)⁻¹-1) =
      (s/s^p.natDegree)*r^((p.natDegree : ℝ)⁻¹-1) := by
    rw [Real.mul_rpow (pow_pos hs _).le hr.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      mul_sub, mul_inv_cancel₀ hnR.ne', mul_one, Real.rpow_sub hs,
      Real.rpow_one, Real.rpow_natCast]
  unfold twoRayRelativeDensity
  rw [natDegree_scaleRoots, hplus, hminus, ← mul_add, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hf, hpower]
  ring
theorem twoRayRelativeDensity_integral_scaleRoots (p : ℂ[X])
    (hn : 0 < p.natDegree) (s R : ℝ) (hs : 0 < s) (hR : 0 < R) :
    (∫ r in Ioi (s^p.natDegree*R), twoRayRelativeDensity (p.scaleRoots (s : ℂ)) r) =
      s*(∫ r in Ioi R, twoRayRelativeDensity p r) := by
  have he : (fun r => twoRayRelativeDensity (p.scaleRoots (s : ℂ)) (s^p.natDegree*r))
      =ᵐ[volume.restrict (Ioi R)]
        (fun r => (s/s^p.natDegree)*twoRayRelativeDensity p r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact twoRayRelativeDensity_scaleRoots p hn s r hs (hR.trans hr)
  rw [← integral_comp_mul_left_Ioi' (twoRayRelativeDensity (p.scaleRoots (s : ℂ)))
    R (pow_pos hs p.natDegree), integral_congr_ae he, integral_const_mul]
  simp only [smul_eq_mul]
  field_simp
end EHP
end
section
open Polynomial Complex Set Metric MeasureTheory Filter
open scoped Topology
namespace EHP
theorem straight_tail_constant_scaling (c R x E : ℝ) (hc : 0 < c) (hR : 0 < R) :
    c^x * (4*(Real.sqrt E*(R/c)^x*(1/(R/c))^2 /
        ((2-x)*Real.sqrt (1-(1/(R/c))^4))) +
      2*(2*E*(R/c)^(-3*x)/(3*x*(1-(1/(R/c))^4)))) =
    4*(Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4))) +
      2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))) := by
  have hdiv : (1 : ℝ)/(R/c) = c/R := by field_simp
  have hlinear : c^x*(R/c)^x = R^x := by
    rw [Real.div_rpow hR.le hc.le]
    field_simp
  have hquad : c^x*(R/c)^(-3*x) = c^(4*x)*R^(-3*x) := by
    rw [Real.div_rpow hR.le hc.le]
    calc
      c^x*(R^(-3*x)/c^(-3*x)) = (c^x/c^(-3*x))*R^(-3*x) := by ring
      _ = c^(x-(-3*x))*R^(-3*x) := by rw [← Real.rpow_sub hc]
      _ = _ := by congr 2; ring
  rw [hdiv]
  calc
    c^x * (4*(Real.sqrt E*(R/c)^x*(c/R)^2 /
        ((2-x)*Real.sqrt (1-(c/R)^4))) +
      2*(2*E*(R/c)^(-3*x)/(3*x*(1-(c/R)^4)))) =
      4*(Real.sqrt E*(c^x*(R/c)^x)*(c/R)^2 /
        ((2-x)*Real.sqrt (1-(c/R)^4))) +
      2*(2*E*(c^x*(R/c)^(-3*x))/(3*x*(1-(c/R)^4))) := by ring
    _ = _ := by rw [hlinear, hquad]; ring
theorem exterior_straight_family_bound_radius
    (n : ℕ) [UBound n] [CLSH] (hn : 2 ≤ n) [NeZero (2*n)]
    (F : ℂ → ℂ[X]) (b c R : ℝ) (hb : 0 < b) (hc : 0 < c) (hR : c < R)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b))
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ c)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4))) +
          2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))))*‖β‖/(b-‖β‖) := by
  let x : ℝ := (n : ℝ)⁻¹
  let s : ℝ := c^(-x)
  let Q : ℂ → ℂ[X] := fun t => (F t).scaleRoots (s : ℂ)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < s := Real.rpow_pos_of_pos hc _
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsN : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
  have hsn : s^n = c⁻¹ := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    have he : -x*(n : ℝ) = -1 := by dsimp only [x]; field_simp
    rw [he, Real.rpow_neg_one]
  have hcs : c^x*s = 1 := by
    dsimp only [s]
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  have hQ : ∀ t ∈ ball (0 : ℂ) b, (Q t).Monic ∧ (Q t).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (Q t) ζ → ‖(Q t).eval ζ‖ ≤ 1 := by
    intro t ht
    refine ⟨(monic_scaleRoots_iff _).mpr (hF t ht).1,
      by simp only [Q, natDegree_scaleRoots, (hF t ht).2.1], ?_⟩
    intro ζ hζ
    have hh := criticalValues_scaleRoots_bound (F t) (s : ℂ) hsC c (hF t ht).2.2 ζ hζ
    simpa only [hsN, (hF t ht).2.1, hsn, inv_mul_cancel₀ hc.ne'] using hh
  have hQa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) (ball (0 : ℂ) b) := by
    intro j hj t ht
    have hh : AnalyticAt ℂ (fun a => (F a).coeff j*(s : ℂ)^(n-j)) t :=
      (hFa j hj t ht).mul analyticAt_const
    apply hh.congr
    filter_upwards [isOpen_ball.mem_nhds ht] with a ha
    simp only [Q, coeff_scaleRoots, (hF a ha).2.1]
  have hRc : 1 < R/c := (one_lt_div hc).mpr hR
  have hv := exterior_straight_family_bound n hn Q b (R/c) hb hRc hQa hQ β hβ
  have hi (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      c^x*(∫ r in Ioi (R/c), twoRayRelativeDensity (Q t) r) =
        ∫ r in Ioi R, twoRayRelativeDensity (F t) r := by
    have hh := twoRayRelativeDensity_integral_scaleRoots (F t)
      (by rw [(hF t ht).2.1]; omega) s R hs (hc.trans hR)
    rw [(hF t ht).2.1, hsn] at hh
    have hcut : c⁻¹*R = R/c := by ring
    rw [hcut] at hh
    rw [hh, ← mul_assoc, hcs, one_mul]
  have hm := mul_le_mul_of_nonneg_left hv (Real.rpow_pos_of_pos hc x).le
  dsimp only at hm ⊢
  rw [mul_sub, hi β (by simpa only [mem_ball, dist_zero_right] using hβ),
    hi 0 (mem_ball_self hb)] at hm
  convert! hm using 1
  have hh := straight_tail_constant_scaling c R x
    (mobiusUniversalBound n/(2*Real.pi)-1) hc (hc.trans hR)
  dsimp only [x] at hh ⊢
  linear_combination -(‖β‖/(b-‖β‖))*hh
end EHP
end
section
open Polynomial Complex Set Metric MeasureTheory
open scoped Topology
namespace EHP
theorem mobius_straight_tail_comparison
    (n : ℕ) [UBound n] [CLSH] (hn : 2 ≤ n) [NeZero (2*n)] (F : ℂ → ℂ[X])
    (b R : ℝ) (hb : 0 < b) (hb1 : b < 1) (hR : 1/(1-b) < R)
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) b → HasDerivAt
      (fun t => (F t).coeff j) ((deformationRemainder (F β)).coeff j) β)
    (hinit : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    let c := 1/(1-b)
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4))) +
          2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))))*‖β‖/(b-‖β‖) := by
  have hcv := mobius_flow_critical_value_bound n hn F (ball (0 : ℂ) b)
    isOpen_ball (convex_ball (0 : ℂ) b).isPreconnected (mem_ball_self hb)
    hF hcenter hder hinit b hb1 ball_subset_closedBall
  have ha (j : ℕ) : AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b) :=
    (show DifferentiableOn ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b) from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  exact exterior_straight_family_bound_radius n hn F b (1/(1-b)) R hb
    (one_div_pos.mpr (sub_pos.mpr hb1)) hR (fun j _ => ha j)
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2, hcv t ht⟩) β hβ
end EHP
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
namespace EHP
theorem pochhammerCoefficient_succ (a : ℝ) (k : ℕ) :
    pochhammerCoefficient a (k + 1) = pochhammerCoefficient a k * (a + k) / (k + 1) := by
  unfold pochhammerCoefficient
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
theorem pochhammerCoefficient_le_one (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (k : ℕ) :
    pochhammerCoefficient a k ≤ 1 := by
  induction k with
  | zero => simp [pochhammerCoefficient]
  | succ k ih =>
    rw [pochhammerCoefficient_succ]
    apply (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by linarith)
def betaHalfTerm (s : ℝ) (k : ℕ) : ℝ :=
  pochhammerCoefficient (1 - s) k * (1 / 2 : ℝ) ^ k / (s + k)
theorem betaHalfTerm_nonneg (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (k : ℕ) :
    0 ≤ betaHalfTerm s k := by
  unfold betaHalfTerm
  exact div_nonneg (mul_nonneg (pochhammerCoefficient_pos _ (by linarith) k).le
    (pow_nonneg (by norm_num) k)) (by positivity)
theorem betaHalfTerm_le_geometric (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (k : ℕ) :
    betaHalfTerm s k ≤ (1 / 2 : ℝ) ^ k / s := by
  unfold betaHalfTerm
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pochhammerCoefficient_le_one _ (by linarith) (by linarith) k)
    (pow_nonneg (by norm_num) k)) (by positivity)).trans
  simp only [one_mul]
  exact div_le_div_of_nonneg_left (pow_nonneg (by norm_num) k) hs (le_add_of_nonneg_right (Nat.cast_nonneg k))
theorem summable_betaHalfTerm (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Summable (betaHalfTerm s) := by
  apply Summable.of_nonneg_of_le (betaHalfTerm_nonneg s hs hs1)
    (betaHalfTerm_le_geometric s hs hs1)
  exact (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.div_const s
theorem lintegral_rpow_zero_Ioc (q s : ℝ) (hq : 0 < q) (hs : 0 < s) :
    (∫⁻ t in Ioc (0 : ℝ) q, ENNReal.ofReal (t ^ (s - 1))) =
      ENNReal.ofReal (q ^ s / s) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (s - 1)) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _)]
  rw [← intervalIntegral.integral_of_le hq.le,
    integral_rpow (Or.inl (by linarith : -1 < s - 1))]
  simp only [sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
theorem beta_half_integrand_series (s t : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (t ^ (s - 1) * (1 - t) ^ (s - 1)) =
      ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) := by
  have H := (hasSum_pochhammer_rpow (1 - s) t (by rw [abs_of_pos ht.1]; linarith [ht.2])).mul_left
    (t ^ (s - 1))
  have he (k : ℕ) : t ^ (s - 1) *
      ((ascPochhammer ℝ k).eval (1 - s) / (k.factorial : ℝ) * t ^ k) =
      pochhammerCoefficient (1 - s) k * t ^ (s + k - 1) := by
    rw [show s + (k : ℝ) - 1 = (s - 1) + k by ring, Real.rpow_add ht.1,
      Real.rpow_natCast]
    unfold pochhammerCoefficient
    ring
  have hr : 1 / (1 - t) ^ (1 - s) = (1 - t) ^ (s - 1) := by
    rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg (by linarith [ht.2])]
    exact one_div _
  have H' : HasSum (fun k : ℕ => pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))
      (t ^ (s - 1) * (1 - t) ^ (s - 1)) := by simpa only [he, hr] using H
  rw [← H'.tsum_eq]
  apply ENNReal.ofReal_tsum_of_nonneg _ H'.summable
  intro k
  exact mul_nonneg (pochhammerCoefficient_pos _ (by linarith) k).le (Real.rpow_nonneg ht.1.le _)
theorem lintegral_beta_half_series (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ (s - 1) * (1 - t) ^ (s - 1))) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ s * ∑' k : ℕ, betaHalfTerm s k) := by
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => beta_half_integrand_series s t hs hs1 ht
    _ = ∑' k : ℕ, ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) := by
      apply lintegral_tsum
      intro k
      have hm : Measurable (fun t : ℝ => ENNReal.ofReal
        (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))) := by fun_prop
      exact hm.aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ s * betaHalfTerm s k) := by
      apply tsum_congr
      intro k
      rw [show (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))) =
        (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient (1 - s) k) *
          ENNReal.ofReal (t ^ (s + k - 1))) by
        funext t; exact ENNReal.ofReal_mul (pochhammerCoefficient_pos _ (by linarith) k).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_rpow_zero_Ioc (1 / 2) (s + k) (by norm_num) (by positivity),
        ← ENNReal.ofReal_mul (pochhammerCoefficient_pos _ (by linarith) k).le,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast]
      congr 1
      unfold betaHalfTerm
      ring
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (betaHalfTerm_nonneg s hs hs1 k))
      ((summable_betaHalfTerm s hs hs1).mul_left _)).symm.trans (by
        rw [tsum_mul_left])
theorem realBetaIntegral_diagonal_half (s : ℝ) (hs : 0 < s) :
    realBetaIntegral s s =
      2 * ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
  have hi := realBetaIntegral_convergent s s hs hs
  have hmid : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by norm_num
  obtain ⟨hi₁, hi₂⟩ := (IntervalIntegrable.trans_iff hmid).mp hi
  have hsym : (∫ t in (1 / 2 : ℝ)..1, t ^ (s - 1) * (1 - t) ^ (s - 1)) =
      ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
    have H := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => t ^ (s - 1) * (1 - t) ^ (s - 1)) (a := (0 : ℝ)) (b := 1 / 2) 1
    norm_num only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show 1 - (1 - t) = t by ring, mul_comm]
  unfold realBetaIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hsym]
  ring
theorem realBetaIntegral_diagonal_series (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    realBetaIntegral s s =
      2 * (1 / 2 : ℝ) ^ s * ∑' k : ℕ, betaHalfTerm s k := by
  rw [realBetaIntegral_diagonal_half s hs]
  have hi := ((IntervalIntegrable.trans_iff
    (show (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 by norm_num)).mp (realBetaIntegral_convergent s s hs hs)).1
  have H := lintegral_beta_half_series s hs hs1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (1 / 2))]
      (fun t : ℝ => t ^ (s - 1) * (1 - t) ^ (s - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at H
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact integral_nonneg_of_ae hn
  have he := (ENNReal.ofReal_eq_ofReal_iff hnonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (tsum_nonneg (betaHalfTerm_nonneg s hs hs1)))).mp H
  rw [he]
  ring
end EHP
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
namespace EHP
def betaHalfPartial (s : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, betaHalfTerm s k
theorem betaHalfPartial_le (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    betaHalfPartial s N ≤ ∑' k : ℕ, betaHalfTerm s k :=
  (summable_betaHalfTerm s hs hs1).sum_le_tsum _ (fun k _ => betaHalfTerm_nonneg s hs hs1 k)
theorem betaHalfSeries_le (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    (∑' k : ℕ, betaHalfTerm s k) ≤ betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s := by
  have ht (k : ℕ) : betaHalfTerm s (k + N) ≤ ((1 / 2 : ℝ) ^ N / s) * (1 / 2 : ℝ) ^ k := by
    apply (betaHalfTerm_le_geometric s hs hs1 (k + N)).trans_eq
    rw [pow_add]
    ring
  have hsumm : Summable (fun k : ℕ => betaHalfTerm s (k + N)) :=
    (summable_nat_add_iff N).mpr (summable_betaHalfTerm s hs hs1)
  have hgeom := (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
    ((1 / 2 : ℝ) ^ N / s)
  have htail := hsumm.tsum_le_tsum ht hgeom.summable
  rw [hgeom.tsum_eq] at htail
  have hsplit := (summable_betaHalfTerm s hs hs1).sum_add_tsum_nat_add N
  dsimp only [betaHalfPartial]
  rw [← hsplit]
  have he : ((1 / 2 : ℝ) ^ N / s) * (1 - 1 / 2)⁻¹ = 2 * (1 / 2 : ℝ) ^ N / s := by ring
  rw [he] at htail
  exact add_le_add le_rfl htail
theorem realBetaIntegral_diagonal_bounds (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    2 * (1 / 2 : ℝ) ^ s * betaHalfPartial s N ≤ realBetaIntegral s s ∧
    realBetaIntegral s s ≤ 2 * (1 / 2 : ℝ) ^ s *
      (betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s) := by
  rw [realBetaIntegral_diagonal_series s hs hs1]
  constructor
  · exact mul_le_mul_of_nonneg_left (betaHalfPartial_le s hs hs1 N) (by positivity)
  · exact mul_le_mul_of_nonneg_left (betaHalfSeries_le s hs hs1 N) (by positivity)
end EHP
end
section
namespace EHP
theorem negative_gamma_ratio_beta (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    -Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 =
      1 / (x * realBetaIntegral ((1 - x) / 2) ((1 - x) / 2)) := by
  have hb : 0 < (1 - x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos hb).ne'
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  have hgn : Real.Gamma (-x) ≠ 0 := by
    have hp := Real.Gamma_pos_of_pos (show 0 < -x + 1 by linarith)
    rw [hrec] at hp
    exact (mul_ne_zero_iff.mp hp.ne').2
  rw [realBetaIntegral_eq_gamma _ _ hb hb,
    show (1 - x) / 2 + (1 - x) / 2 = -x + 1 by ring, hrec]
  field_simp
theorem mobiusUniversalBound_beta (n : ℕ) (hn : 2 ≤ n) :
    mobiusUniversalBound n = 2 * Real.pi + 2 * Real.pi * (n : ℝ) /
      realBetaIntegral ((1 - (n : ℝ)⁻¹) / 2) ((1 - (n : ℝ)⁻¹) / 2) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : (n : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hnR
  have H := negative_gamma_ratio_beta _ hx hx1
  unfold mobiusUniversalBound
  calc
    _ = 2 * Real.pi + 2 * Real.pi *
        (-Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2) := by ring
    _ = _ := by rw [H]; simp only [one_div, mul_inv_rev, inv_inv]; ring
end EHP
end
section
open Polynomial
open scoped BigOperators
namespace EHP
set_option maxHeartbeats 1000000 in
theorem quartic_beta_lower : (45853 / 10000 : ℝ) ≤ realBetaIntegral (3 / 8) (3 / 8) := by
  have hsum : (297323 / 100000 : ℝ) ≤ betaHalfPartial (3 / 8) 20 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (3 / 8 : ℝ)) ^ 8 = 32 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 8 : ℝ)) 8,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (154221 / 100000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (3 / 8 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    rw [hpow]
    norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3 / 8) (by norm_num) (by norm_num) 20).1
  have hm := mul_le_mul hpref hsum (by norm_num : (0 : ℝ) ≤ 297323 / 100000) (by positivity)
  norm_num at hm
  linarith
end EHP
end
section
open Polynomial
open scoped BigOperators
namespace EHP
theorem quartic_universal_energy_bound :
    mobiusUniversalBound 4/(2*Real.pi)-1 ≤ (7/8:ℝ) := by
  have hb := quartic_beta_lower
  have hp := Real.pi_pos
  have hbeta := realBetaIntegral_pos (3/8) (3/8) (by norm_num) (by norm_num)
  rw [mobiusUniversalBound_beta 4 (by norm_num)]
  norm_num only [Nat.cast_ofNat, show (1-(4:ℝ)⁻¹)/2 = 3/8 by norm_num]
  have he : (2*Real.pi+2*Real.pi*4/realBetaIntegral (3/8) (3/8))/(2*Real.pi)-1 =
      4/realBetaIntegral (3/8) (3/8) := by field_simp; ring
  rw [he]
  exact (div_le_iff₀ hbeta).mpr (by linarith)
end EHP
end
section
namespace EHP
theorem quartic_sqrt_energy_bound : Real.sqrt (7/8:ℝ) ≤ 15/16 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤7/8), Real.sqrt_nonneg (7/8:ℝ)]
end EHP
end
section
namespace EHP
theorem quartic_outer_scale_bound : (5/2:ℝ)^(1/4:ℝ) ≤ 63/50 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
  rw [← Real.rpow_natCast ((5/2:ℝ)^(1/4:ℝ)) 4,
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤5/2)]
  norm_num
theorem quartic_negative_scale_bound : (5/2:ℝ)^(-(3/4:ℝ)) ≤ 63/125 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
  rw [← Real.rpow_natCast ((5/2:ℝ)^(-(3/4:ℝ))) 4,
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤5/2)]
  norm_num [Real.rpow_neg, Real.rpow_natCast]
theorem quartic_real_tail_error_endpoint (τ E : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72)
    (hE0 : 0 ≤ E) (hE : E ≤ 7/8) :
    (4*(Real.sqrt E*(5/2:ℝ)^(1/4:ℝ)*(2/3)^2/((2-(1/4:ℝ))*Real.sqrt (1-(2/3:ℝ)^4)))+
      2*(2*E*(5/3:ℝ)^(4*(1/4:ℝ))*(5/2:ℝ)^(-3*(1/4:ℝ))/
        (3*(1/4:ℝ)*(1-(2/3:ℝ)^4))))*τ/((2/5:ℝ)-τ) ≤ 9/40 := by
  have hH : Real.sqrt E ≤ 15/16 :=
    (Real.sqrt_le_sqrt hE).trans quartic_sqrt_energy_bound
  have hroot : (179/200:ℝ) ≤ Real.sqrt (1-(2/3:ℝ)^4) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤1-(2/3:ℝ)^4),
      Real.sqrt_nonneg (1-(2/3:ℝ)^4)]
  have hrootpos : 0 < Real.sqrt (1-(2/3:ℝ)^4) := lt_of_lt_of_le (by norm_num) hroot
  have hA : Real.sqrt E*(5/2:ℝ)^(1/4:ℝ)*(2/3)^2/
      ((2-(1/4:ℝ))*Real.sqrt (1-(2/3:ℝ)^4)) ≤ 27/80 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hrootpos)).mpr
    have hm := mul_le_mul hH quartic_outer_scale_bound (by positivity) (by norm_num)
    nlinarith
  have hB : 2*E*(5/3:ℝ)^(4*(1/4:ℝ))*(5/2:ℝ)^(-3*(1/4:ℝ))/
      (3*(1/4:ℝ)*(1-(2/3:ℝ)^4)) ≤ 49/20 := by
    norm_num only [show 4*(1/4:ℝ) = 1 by norm_num, Real.rpow_one,
      show -3*(1/4:ℝ) = -(3/4:ℝ) by norm_num]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<65/108)).mpr
    have hm := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤2))
        (by norm_num : (0:ℝ)≤5/3))
      quartic_negative_scale_bound (by positivity) (by norm_num)
    norm_num at hm
    linarith
  have hd : 0 < (2/5:ℝ)-τ := by linarith
  apply (div_le_iff₀ hd).mpr
  have hb := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤4))
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤2))) hτ
  norm_num at hb ⊢
  linarith
end EHP
end
section
open scoped BigOperators
namespace EHP
end EHP
end
section
open Polynomial Complex MeasureTheory Set Metric
open scoped Topology ENNReal
namespace EHP
theorem imaginary_mobius_real_embedding (τ : ℝ) :
    MeasurableEmbedding (fun r : ℝ => mobius ((τ:ℂ)*I) (r:ℂ)) := by
  have hc : Continuous (fun r : ℝ => mobius ((τ:ℂ)*I) (r:ℂ)) :=
    Complex.continuous_ofReal.div
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
      (imaginary_mobius_real_no_pole τ)
  apply hc.measurableEmbedding
  intro r s he
  exact Complex.ofReal_injective ((mobius_injOn ((τ:ℂ)*I))
    (imaginary_mobius_real_no_pole τ r) (imaginary_mobius_real_no_pole τ s) he)
theorem inverse_moved_real_partition (p : ℂ[X]) (τ R : ℝ) (hR : 0 ≤ R) :
    μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ)))) =
      μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Icc (-R) R))) +
      μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R))) +
      μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R)) := by
  let f : ℝ → ℂ := fun r => mobius ((τ:ℂ)*I) (r:ℂ)
  have hm : MeasurableEmbedding f := imaginary_mobius_real_embedding τ
  have hpart : (univ : Set ℝ) = (Icc (-R) R ∪ Ioi R) ∪ Iio (-R) := by
    ext r
    simp only [mem_univ, mem_union, mem_Icc, mem_Ioi, mem_Iio, true_iff]
    by_cases h : r < -R
    · exact Or.inr h
    · by_cases hr : r ≤ R
      · exact Or.inl (Or.inl ⟨le_of_not_gt h, hr⟩)
      · exact Or.inl (Or.inr (lt_of_not_ge hr))
  have hneg : f '' Iio (-R) =
      (fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R := by
    ext w
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨-r, by simpa using neg_lt_neg (Set.mem_Iio.mp hr), ?_⟩
      simp only [f, Complex.ofReal_neg, neg_neg]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨-r, by simpa using neg_lt_neg (Set.mem_Ioi.mp hr), by simp [f]⟩
  have hc : MeasurableSet (p.eval ⁻¹' (f '' Icc (-R) R)) :=
    (hm.measurableSet_image.mpr measurableSet_Icc).preimage p.continuous.measurable
  have hp : MeasurableSet (p.eval ⁻¹' (f '' Ioi R)) :=
    (hm.measurableSet_image.mpr measurableSet_Ioi).preimage p.continuous.measurable
  have hn : MeasurableSet (p.eval ⁻¹' (f '' Iio (-R))) :=
    (hm.measurableSet_image.mpr measurableSet_Iio).preimage p.continuous.measurable
  have hcp : Disjoint (p.eval ⁻¹' (f '' Icc (-R) R)) (p.eval ⁻¹' (f '' Ioi R)) := by
    apply disjoint_left.mpr
    rintro z ⟨r, hr, he⟩ ⟨s, hs, hse⟩
    have hrs := hm.injective (he.trans hse.symm)
    subst s
    exact (not_lt_of_ge hr.2) hs
  have hcn : Disjoint ((p.eval ⁻¹' (f '' Icc (-R) R)) ∪
      (p.eval ⁻¹' (f '' Ioi R))) (p.eval ⁻¹' (f '' Iio (-R))) := by
    apply disjoint_left.mpr
    rintro z hz ⟨s, hs, he⟩
    rcases hz with ⟨r, hr, hre⟩ | ⟨r, hr, hre⟩
    · have hrs := hm.injective (hre.trans he.symm)
      subst s
      exact (not_lt_of_ge hr.1) hs
    · have hrs := hm.injective (hre.trans he.symm)
      subst s
      change R < r at hr
      change r < -R at hs
      linarith
  simp only [← image_comp]
  change μH[1] (p.eval ⁻¹' (f '' univ)) = _
  rw [hpart, image_union, image_union, preimage_union, preimage_union,
    measure_union hcn hn, measure_union hcp hp, hneg]
  rfl
theorem inverse_moved_real_length_finite (p : ℂ[X]) [UBound p.natDegree] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (τ : ℝ) (hτ : 0 < τ) (S : Set ℝ) :
    μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' S))) ≠ ⊤ := by
  have hh := inverse_moved_real_target_length_le p hp hn ((τ:ℂ)*I)
    (by simpa using hτ.ne') (Complex.ofReal '' S) (by rintro w ⟨r, hr, rfl⟩; simp)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
theorem inverse_moved_real_partition_toReal (p : ℂ[X]) [UBound p.natDegree] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (τ R : ℝ) (hτ : 0 < τ) (hR : 0 ≤ R) :
    (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal =
      (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Icc (-R) R)))).toReal +
      (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal +
      (μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal := by
  have hc := inverse_moved_real_length_finite p hp hn τ hτ (Icc (-R) R)
  have ht := inverse_moved_real_length_finite p hp hn τ hτ (Ioi R)
  have hneg : (fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R ⊆
      mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ)) := by
    rintro w ⟨r, hr, rfl⟩
    exact ⟨(-r:ℂ), ⟨-r, mem_univ _, by simp⟩, rfl⟩
  have hnfin := ne_top_of_le_ne_top (inverse_moved_real_length_finite p hp hn τ hτ univ)
    (measure_mono (preimage_mono hneg))
  rw [inverse_moved_real_partition p τ R hR,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hc, ht⟩) hnfin,
    ENNReal.toReal_add hc ht]
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem quartic_universal_energy_nonneg :
    0 ≤ mobiusUniversalBound 4/(2*Real.pi)-1 := by
  have hp := Real.pi_pos
  have hbeta := realBetaIntegral_pos (3/8) (3/8) (by norm_num) (by norm_num)
  have he : mobiusUniversalBound 4/(2*Real.pi)-1 = 4/realBetaIntegral (3/8) (3/8) := by
    rw [mobiusUniversalBound_beta 4 (by norm_num)]
    norm_num only [Nat.cast_ofNat, show (1-(4:ℝ)⁻¹)/2 = 3/8 by norm_num]
    field_simp
    ring
  rw [he]
  positivity
theorem quartic_straight_tail_comparison (F : ℂ → ℂ[X]) [UBound 4] [CLSH]
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72) :
    (∫ r in Ioi (5/2:ℝ), twoRayRelativeDensity (F ((τ:ℂ)*I)) r) -
      (∫ r in Ioi (5/2:ℝ), twoRayRelativeDensity (F 0) r) ≤ 9/40 := by
  have hsub : ball (0:ℂ) (2/5:ℝ) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hnorm : ‖(τ:ℂ)*I‖ = τ := by simp [norm_mul, abs_of_nonneg hτ]
  have hb := mobius_straight_tail_comparison 4 (by norm_num) F (2/5) (5/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩)
    (hF 0 (mem_ball_self zero_lt_one)).2.2
    (fun j β hβ => hder j β (hsub hβ)) hcv ((τ:ℂ)*I) (by rw [hnorm]; linarith)
  dsimp only at hb
  rw [hnorm] at hb
  have he := quartic_real_tail_error_endpoint τ (mobiusUniversalBound 4/(2*Real.pi)-1)
    hτ hsmall quartic_universal_energy_nonneg quartic_universal_energy_bound
  norm_num at hb he ⊢
  linarith only [hb, he]
end EHP
end
section
open Polynomial Complex MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
theorem twoRayRelativeDensity_integrable (p : ℂ[X]) [UBound p.natDegree] [CLSH] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 1 < R) :
    IntegrableOn (twoRayRelativeDensity p) (Ioi R) := by
  have hn0 : 0 < p.natDegree := by omega
  letI : NeZero (2*p.natDegree) := ⟨by omega⟩
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn0 hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn0
    g hg0 hga (fun t ht => (hg t ht).1)
  exact (exterior_straight_tail_integral p hp hn hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hH0 hH1 hHa (fun t ht => (hH t ht).1) R hR).1
theorem twoRayRelativeDensity_eq_relative_sum (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (r : ℝ) (hr : 1 < r) :
    twoRayRelativeDensity p r =
      ((inverseSpeed p (r:ℂ)).toReal-(inverseSpeed (X^p.natDegree : ℂ[X]) (r:ℂ)).toReal) +
      ((inverseSpeed p (-r:ℂ)).toReal-(inverseSpeed (X^p.natDegree : ℂ[X]) (-r:ℂ)).toReal) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  rw [twoRayRelativeDensity_eq_sum p (by omega) hcv r hr,
    inverseSpeed_X_pow p.natDegree hn _ hc,
    inverseSpeed_X_pow p.natDegree hn _ (neg_ne_zero.mpr hc)]
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr0.le _)]
  ring
theorem line_relative_outer_integral (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R T : ℝ) (hR : 1 < R) (hRT : R ≤ T) :
    (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal -
      (μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal =
    (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
      (μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
        ∫ r in R..T, twoRayRelativeDensity p r := by
  have hn0 : 0 < p.natDegree := by omega
  have hq0 : 0 < (X^p.natDegree : ℂ[X]).natDegree := by simpa using hn0
  let f : ℝ → ℝ := fun r => (inverseSpeed p (r:ℂ)).toReal
  let g : ℝ → ℝ := fun r => (inverseSpeed (X^p.natDegree : ℂ[X]) (r:ℂ)).toReal
  have hf : ∀ a b, IntervalIntegrable f volume a b := inverse_real_speed_interval_integrable p hn0
  have hg : ∀ a b, IntervalIntegrable g volume a b := inverse_real_speed_interval_integrable _ hq0
  have hs := symmetric_interval_outer_integral (fun r => f r-g r)
    (fun a b => (hf a b).sub (hg a b)) R T
  have hid : (∫ r in R..T, (f r-g r)+(f (-r)-g (-r))) =
      ∫ r in R..T, twoRayRelativeDensity p r := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hh : 1 < r := hR.trans_le ((uIcc_of_le hRT ▸ hr).1)
    simpa only [f, g, Complex.ofReal_neg] using
      (twoRayRelativeDensity_eq_relative_sum p hn hcv r hh).symm
  rw [hid, intervalIntegral.integral_sub (hf (-T) T) (hg (-T) T),
    intervalIntegral.integral_sub (hf (-R) R) (hg (-R) R)] at hs
  have hT0 : 0 < T := (zero_lt_one.trans hR).trans_le hRT
  have hpr := inverse_line_segment_real_integral p hn0 (-R) R (by linarith)
  have hpt := inverse_line_segment_real_integral p hn0 (-T) T (by linarith)
  have hqr := inverse_line_segment_real_integral (X^p.natDegree : ℂ[X]) hq0 (-R) R (by linarith)
  have hqt := inverse_line_segment_real_integral (X^p.natDegree : ℂ[X]) hq0 (-T) T (by linarith)
  simp only [eval_pow, eval_X] at hqr hqt
  rw [hpr, hpt, hqr, hqt]
  change (∫ r in (-T)..T, g r) - (∫ r in (-T)..T, f r) =
    (∫ r in (-R)..R, g r) - (∫ r in (-R)..R, f r) - _
  linarith
theorem lineDeficit_eq_core_sub_tail (p : ℂ[X]) [UBound p.natDegree] [CLSH] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 1 < R) :
    lineDeficit p =
    (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
      (μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
        ∫ r in Ioi R, twoRayRelativeDensity p r := by
  have hn0 : 0 < p.natDegree := by omega
  have hlim := intervalIntegral_tendsto_integral_Ioi R
    (twoRayRelativeDensity_integrable p hp hn hcv R hR)
    (tendsto_pow_atTop (α := ℝ) hn0.ne')
  have he : (fun U : ℝ => 2*p.natDegree*U-
      (μH[1] (inverseLineTruncation p U)).toReal) =ᶠ[atTop]
      (fun U : ℝ =>
        (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
          (μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
            ∫ r in R..U^p.natDegree, twoRayRelativeDensity p r) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),
      (tendsto_pow_atTop (α := ℝ) hn0.ne').eventually (eventually_ge_atTop R)] with U hU hUR
    have hh := line_relative_outer_integral p hn hcv R (U^p.natDegree) hR hUR
    rw [power_line_truncation_length p.natDegree hn0 U hU,
      ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  exact tendsto_nhds_unique (tendsto_lineDeficit p hp hn0)
    ((hlim.const_sub _).congr' he.symm)
end EHP
end
section
open Polynomial Complex MeasureTheory Set Metric
open scoped Topology ENNReal
namespace EHP
theorem imaginary_moved_circle_equation (τ : ℝ) (hτ : 0 < τ) (w : ℂ) :
    w ∈ sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)) ↔ w.im = τ*‖w‖^2 := by
  have he : 4*τ^2*‖w-(((1/(2*τ):ℝ):ℂ)*I)‖^2-1 =
      4*τ*(τ*‖w‖^2-w.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re,
      mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
      zero_add, add_zero, mul_one]
    field_simp
    ring
  have hr : 0 ≤ (1/(2*τ):ℝ) := by positivity
  rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr]
  have hd : (4*τ^2:ℝ) > 0 := by positivity
  have hcancel : 4*τ^2*(1/(2*τ))^2 = (1:ℝ) := by field_simp; ring
  constructor
  · intro hh
    rw [hh, hcancel, sub_self] at he
    have hv : τ*‖w‖^2-w.im = 0 := (mul_eq_zero.mp he.symm).resolve_left (by positivity)
    linarith
  · intro hh
    rw [← hh, sub_self, mul_zero] at he
    nlinarith
theorem imaginary_moved_real_union_endpoint (τ : ℝ) (hτ : 0 < τ) :
    (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))) ∪ {I/(τ:ℂ)} =
      sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)) := by
  have htc : (τ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  ext w
  constructor
  · rintro (⟨v, ⟨r, hr, rfl⟩, rfl⟩ | he)
    · have hh := mobius_real_mem_circle ((τ:ℂ)*I) (by simpa using hτ.ne') r
      simpa only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one,
        zero_mul, add_zero, abs_of_pos hτ] using hh
    · rw [mem_singleton_iff] at he
      subst w
      apply (imaginary_moved_circle_equation τ hτ _).mpr
      simp only [div_im, I_re, I_im, ofReal_re, ofReal_im,
        norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
        normSq_ofReal]
      field_simp
      ring
  · intro hw
    by_cases hend : w = I/(τ:ℂ)
    · exact Or.inr hend
    left
    have hd : 1-(-((τ:ℂ)*I))*w ≠ 0 := by
      intro he
      apply hend
      apply (eq_div_iff htc).mpr
      linear_combination (norm := (ring_nf; simp)) -I*he
    have him : (mobius (-((τ:ℂ)*I)) w).im = 0 := by
      have hh := (imaginary_moved_circle_equation τ hτ w).mp hw
      rw [Complex.sq_norm] at hh
      simp only [Complex.normSq_apply] at hh
      unfold mobius
      rw [div_im]
      simp only [sub_re, sub_im, one_re, one_im, neg_mul, neg_re, neg_im,
        mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      rw [← sub_div]
      apply div_eq_zero_iff.mpr
      left
      nlinarith [hh]
    refine ⟨mobius (-((τ:ℂ)*I)) w, ?_, ?_⟩
    · refine ⟨(mobius (-((τ:ℂ)*I)) w).re, mem_univ _, ?_⟩
      apply Complex.ext <;> simp [him]
    · simpa only [neg_neg] using mobius_inverse hd
theorem inverse_moved_real_length_eq_circle (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ : ℝ) (hτ : 0 < τ) :
    μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ)))) =
      μH[1] (p.eval ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ))) := by
  letI : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hz : μH[1] (p.eval ⁻¹' {I/(τ:ℂ)}) = 0 := (fiber_finite p hn _).measure_zero _
  rw [← imaginary_moved_real_union_endpoint τ hτ, preimage_union]
  apply le_antisymm (measure_mono subset_union_left)
  exact (measure_union_le _ _).trans_eq (by rw [hz, add_zero])
end EHP
end
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace EHP
theorem sphere_preimage_ne_top (p : ℂ[X]) (hn : 0 < p.natDegree) (c : ℂ) (r : ℝ) (hr : 0 < r) :
    μH[1] (p.eval ⁻¹' sphere c r) ≠ ⊤ := by
  have hq : (C ((r:ℂ)⁻¹) * (p - C c)).natDegree = p.natDegree := by
    rw [natDegree_C_mul (inv_ne_zero (by exact_mod_cast hr.ne')), natDegree_sub_C]
  have h := length_lt_top (C ((r:ℂ)⁻¹) * (p - C c)) (by rw [hq]; exact hn)
  have he : lemniscate (C ((r:ℂ)⁻¹) * (p - C c)) = p.eval ⁻¹' sphere c r := by
    ext z
    simp only [lemniscate, Set.mem_setOf_eq, Set.mem_preimage, mem_sphere_iff_norm, eval_mul, eval_C,
      eval_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    constructor
    · intro h; field_simp at h; linarith
    · intro h; rw [h]; field_simp
  rw [length, he] at h
  exact h.ne
end EHP
end

end

open Polynomial Complex Set Metric MeasureTheory Filter in
open scoped ENNReal NNReal Topology in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1.H4 := by
  intro hU hC F hF hder hcv τ hτ hs q m ℓ J A B V hBI hCT T L M
  haveI : EHP.UBound 4 := ⟨hU⟩
  haveI : EHP.CLSH := ⟨hC⟩
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have hβ : (τ:ℂ)*I ∈ ball (0:ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    linarith
  have hF' : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ EHP.IsCentered (F β) := by
    intro β hb
    obtain ⟨h1, h2, h3⟩ := hF β hb
    exact ⟨h1, h2, by rw [EHP.IsCentered, h2]; exact h3⟩
  have hunit (ζ : ℂ) (hζ : EHP.IsCriticalPoint (F 0) ζ) : ‖(F 0).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hcv ζ hζ
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using hr
  have hdβ := (hF _ hβ).2.1
  have hd0 := (hF 0 h0).2.1
  haveI : EHP.UBound (F ((τ:ℂ)*I)).natDegree := by rw [hdβ]; infer_instance
  haveI : EHP.UBound (F 0).natDegree := by rw [hd0]; infer_instance
  haveI : EHP.UBound (X^4 : ℂ[X]).natDegree := by rw [natDegree_X_pow]; infer_instance
  have hb : (μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹'
        (EHP.mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Icc (-5/2) (5/2))))).toReal -
      (μH[1] ((fun z : ℂ => z^4) ⁻¹'
        (EHP.mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Icc (-5/2) (5/2))))).toReal -
    ((μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-5/2) (5/2)))).toReal -
      (μH[1] ((fun z : ℂ => z^4) ⁻¹' (Complex.ofReal '' Icc (-5/2) (5/2)))).toReal) ≤ 3/5 := hBI
  have hc : (μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹'
        (EHP.mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi (5/2:ℝ))))).toReal -
      (μH[1] ((fun z : ℂ => z^4) ⁻¹'
        (EHP.mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi (5/2:ℝ))))).toReal +
    ((μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹'
        ((fun r : ℝ => EHP.mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi (5/2:ℝ)))).toReal -
      (μH[1] ((fun z : ℂ => z^4) ⁻¹'
        ((fun r : ℝ => EHP.mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi (5/2:ℝ)))).toReal) -
    ∫ r in Ioi (5/2:ℝ), EHP.twoRayRelativeDensity (F ((τ:ℂ)*I)) r ≤ 29/50 := hCT
  simp only [neg_div] at hb
  have ht := EHP.quartic_straight_tail_comparison F hF' hder hunit τ hτ.le hs
  have hline := EHP.lineDeficit_eq_core_sub_tail (F 0) (hF 0 h0).1 (by rw [hd0]; norm_num)
    hunit (5/2) (by norm_num)
  rw [hd0] at hline
  have hpartq := EHP.inverse_moved_real_partition_toReal (F ((τ:ℂ)*I)) (hF _ hβ).1
    (by rw [hdβ]; norm_num) τ (5/2) hτ (by norm_num)
  have hpart0 := EHP.inverse_moved_real_partition_toReal (X^4 : ℂ[X]) (monic_X_pow _)
    (by simp) τ (5/2) hτ (by norm_num)
  simp only [eval_pow, eval_X] at hpart0
  have key : EHP.lineDeficit (F 0) - (281/200:ℝ) ≤
      (μH[1] ((fun z : ℂ => z^4) ⁻¹'
        (EHP.mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal -
      (μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹'
        (EHP.mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal := by
    rw [hpart0, hpartq]
    linarith only [hb, hc, ht, hline]
  have hm := EHP.inverse_moved_real_length_eq_circle (X^4 : ℂ[X]) (by simp) τ hτ
  simp only [eval_pow, eval_X] at hm
  rw [hm, EHP.inverse_moved_real_length_eq_circle (F ((τ:ℂ)*I))
    (by rw [hdβ]; norm_num) τ hτ] at key
  have hld : EHP.lineDeficit (F 0) = limUnder atTop (fun R : ℝ => 8*R -
      (μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-(R^4)) (R^4)))).toReal) := by
    rw [EHP.lineDeficit]
    congr 1
    funext R
    rw [EHP.inverseLineTruncation, hd0]
    push_cast; ring_nf
  rw [hld] at key
  have hr : (0:ℝ) < 1/(2*τ) := by positivity
  refine ⟨EHP.sphere_preimage_ne_top _ (by rw [hdβ]; norm_num) _ _ hr, ?_, key⟩
  have := EHP.sphere_preimage_ne_top (X^4 : ℂ[X]) (by simp) (((1/(2*τ):ℝ):ℂ)*I) _ hr
  simpa only [eval_pow, eval_X] using this
