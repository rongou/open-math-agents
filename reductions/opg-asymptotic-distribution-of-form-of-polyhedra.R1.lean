import OMAStatements.S_opg_asymptotic_distribution_of_form_of_polyhedra
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The centered second moment implies convergence of the unscaled form to one half.
For the rescaled form we build its empirical probability law and identify its
characteristic function with a finite sum over vertex counts. Lévy convergence
then reduces the Gaussian limit to one explicit sum for each real frequency.
-/

namespace OMA.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open OMA.S_opg_asymptotic_distribution_of_form_of_polyhedra

def H1 : Prop :=
  Tendsto (fun e => uniformAverage e (fun v => (form e v - 1 / 2) ^ 2))
    admissibleEdgeLimit (𝓝 0)

def H2 : Prop :=
  ∀ t : ℝ, Tendsto (fun e =>
    ((totalCount e : ℝ)⁻¹) •
      ∑ v ∈ Finset.range (e + 1),
        (polyhedraCount e v : ℝ) •
          Complex.exp ((t : ℂ) * (Real.sqrt e * (form e v - 1 / 2) : ℝ) * Complex.I))
    admissibleEdgeLimit (𝓝 (charFun (gaussianReal 0 ((1 : ℝ≥0) / 32)) t))

lemma totalCount_pos_real {e : ℕ} (he : 0 < totalCount e) : (0 : ℝ) < (totalCount e : ℝ) := by
  exact_mod_cast he

lemma uniformAverage_const {e : ℕ} (he : 0 < totalCount e) (c : ℝ) :
    uniformAverage e (fun _ => c) = c := by
  unfold uniformAverage
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  change ((totalCount e : ℝ) * c) / (totalCount e : ℝ) = c
  have hne : (totalCount e : ℝ) ≠ 0 := ne_of_gt (totalCount_pos_real he)
  field_simp [hne]

lemma uniformAverage_add (e : ℕ) (a b : ℕ → ℝ) :
    uniformAverage e (fun v => a v + b v) = uniformAverage e a + uniformAverage e b := by
  unfold uniformAverage
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma uniformAverage_sub (e : ℕ) (a b : ℕ → ℝ) :
    uniformAverage e (fun v => a v - b v) = uniformAverage e a - uniformAverage e b := by
  unfold uniformAverage
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma uniformAverage_mul_const (e : ℕ) (c : ℝ) (a : ℕ → ℝ) :
    uniformAverage e (fun v => c * a v) = c * uniformAverage e a := by
  unfold uniformAverage
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma uniformAverage_mono {e : ℕ} {a b : ℕ → ℝ} (hab : ∀ v, a v ≤ b v) :
    uniformAverage e a ≤ uniformAverage e b := by
  unfold uniformAverage
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_left (hab v) (Nat.cast_nonneg _)

lemma abs_uniformAverage_le (e : ℕ) (a : ℕ → ℝ) :
    |uniformAverage e a| ≤ uniformAverage e (fun v => |a v|) := by
  unfold uniformAverage
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ totalCount e from Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    |∑ v ∈ Finset.range (e + 1), (polyhedraCount e v : ℝ) * a v|
      ≤ ∑ v ∈ Finset.range (e + 1), |(polyhedraCount e v : ℝ) * a v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v ∈ Finset.range (e + 1), (polyhedraCount e v : ℝ) * |a v| := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

lemma eventually_totalCount_pos :
    ∀ᶠ e in admissibleEdgeLimit, 0 < totalCount e :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

lemma lln_of_variance_tendsto_zero (h1 : H1) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun e => uniformAverage e (fun v => f (form e v)))
      admissibleEdgeLimit (𝓝 (f (1 / 2))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt f (1 / 2 : ℝ) := f.continuous.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  let M : ℝ := 2 * ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  let K : ℝ := M / δ ^ 2
  have hK_pos : 0 < K := div_pos hM_pos (pow_pos hδ_pos 2)
  have hpt : ∀ x : ℝ, |f x - f (1 / 2)| ≤ ε / 2 + K * (x - 1 / 2) ^ 2 := by
    intro x
    by_cases hx : |x - 1 / 2| < δ
    · have h1' : |f x - f (1 / 2)| < ε / 2 := by
        simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq] using hx)
      have hsq : 0 ≤ K * (x - 1 / 2) ^ 2 := by positivity
      linarith
    · push Not at hx
      have hfx : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
      have hfhalf : |f (1 / 2)| ≤ ‖f‖ := f.norm_coe_le_norm (1 / 2)
      have hdiff : |f x - f (1 / 2)| ≤ M := by
        have htri : |f x - f (1 / 2)| ≤ |f x| + |f (1 / 2)| := abs_sub (f x) (f (1 / 2))
        linarith
      have hsq_ge : δ ^ 2 ≤ (x - 1 / 2) ^ 2 := by
        exact sq_le_sq.mpr (by simpa [abs_of_pos hδ_pos] using hx)
      have hK_mul : M ≤ K * (x - 1 / 2) ^ 2 := by
        have h1' : M / δ ^ 2 * δ ^ 2 ≤ M / δ ^ 2 * (x - 1 / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hK_pos)
        have hne : δ ^ 2 ≠ 0 := ne_of_gt (pow_pos hδ_pos 2)
        have hcancel : M / δ ^ 2 * δ ^ 2 = M := div_mul_cancel₀ M hne
        linarith
      linarith
  have hvar_ev : ∀ᶠ e in admissibleEdgeLimit,
      |uniformAverage e (fun v => (form e v - 1 / 2) ^ 2)| < ε / (2 * K) := by
    have h := Metric.tendsto_nhds.mp h1 (ε / (2 * K)) (by positivity)
    filter_upwards [h] with e he
    simpa [Real.dist_eq] using he
  filter_upwards [eventually_totalCount_pos, hvar_ev] with e he hvar
  rw [Real.dist_eq]
  have hsub : uniformAverage e (fun v => f (form e v)) - f (1 / 2) =
      uniformAverage e (fun v => f (form e v) - f (1 / 2)) := by
    rw [uniformAverage_sub, uniformAverage_const he]
  rw [hsub]
  have hle1 : |uniformAverage e (fun v => f (form e v) - f (1 / 2))| ≤
      uniformAverage e (fun v => |f (form e v) - f (1 / 2)|) :=
    abs_uniformAverage_le e _
  have hle2 : uniformAverage e (fun v => |f (form e v) - f (1 / 2)|) ≤
      ε / 2 + K * uniformAverage e (fun v => (form e v - 1 / 2) ^ 2) := by
    calc
      uniformAverage e (fun v => |f (form e v) - f (1 / 2)|)
        ≤ uniformAverage e (fun v => ε / 2 + K * (form e v - 1 / 2) ^ 2) :=
          uniformAverage_mono (fun v => hpt (form e v))
      _ = ε / 2 + K * uniformAverage e (fun v => (form e v - 1 / 2) ^ 2) := by
          rw [uniformAverage_add, uniformAverage_const he, uniformAverage_mul_const]
  have hvar_lt : uniformAverage e (fun v => (form e v - 1 / 2) ^ 2) < ε / (2 * K) :=
    lt_of_le_of_lt (le_abs_self _) hvar
  have hK_lt : K * uniformAverage e (fun v => (form e v - 1 / 2) ^ 2) < ε / 2 := by
    have h1' := mul_lt_mul_of_pos_left hvar_lt hK_pos
    have hne : K ≠ 0 := ne_of_gt hK_pos
    have hcancel : K * (ε / (2 * K)) = ε / 2 := by field_simp [hne]
    linarith
  linarith

lemma clt_of_characteristic_functions (h2 : H2) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun e => uniformAverage e
        (fun v => f (Real.sqrt e * (form e v - 1 / 2))))
      admissibleEdgeLimit (𝓝 (∫ x, f x ∂(gaussianReal 0 ((1 : ℝ≥0) / 32)))) := by
  classical
  let point (e v : ℕ) : ℝ := Real.sqrt e * (form e v - 1 / 2)
  let atom (e v : ℕ) : Measure ℝ :=
    (polyhedraCount e v : ℝ≥0∞) • Measure.dirac (point e v)
  let mass (e : ℕ) : Measure ℝ := ∑ v ∈ Finset.range (e + 1), atom e v
  have huniv (e : ℕ) : mass e Set.univ = (totalCount e : ℝ≥0∞) := by
    simp only [mass, atom, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← Nat.cast_sum]
    rfl
  let target : ProbabilityMeasure ℝ :=
    ⟨gaussianReal 0 ((1 : ℝ≥0) / 32), inferInstance⟩
  let empirical (e : ℕ) (he : 0 < totalCount e) : ProbabilityMeasure ℝ :=
    ⟨(totalCount e : ℝ≥0∞)⁻¹ • mass e, ⟨by
      simp only [Measure.smul_apply, smul_eq_mul, huniv]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast he.ne') (ENNReal.natCast_ne_top _)⟩⟩
  -- On inadmissible indices the law is the target, to apply Lévy convergence at atTop.
  let law (e : ℕ) : ProbabilityMeasure ℝ :=
    if he : 0 < totalCount e then empirical e he else target
  have hintegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (g : ℝ → E) (e : ℕ) (he : 0 < totalCount e) :
      (∫ x, g x ∂(law e : Measure ℝ)) =
        ((totalCount e : ℝ)⁻¹) •
          ∑ v ∈ Finset.range (e + 1), (polyhedraCount e v : ℝ) • g (point e v) := by
    have hlaw : law e = empirical e he := dif_pos he
    rw [hlaw]
    change (∫ x, g x ∂((totalCount e : ℝ≥0∞)⁻¹ • mass e)) = _
    simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, mass]
    congr 1
    rw [integral_finsetSum_measure]
    · simp only [atom, integral_smul_measure, ENNReal.toReal_natCast, integral_dirac]
    · intro v _
      exact (integrable_dirac (by simp)).smul_measure (ENNReal.natCast_ne_top _)
  have hchar (t : ℝ) :
      Tendsto (fun e => charFun (law e : Measure ℝ) t) admissibleEdgeLimit
        (𝓝 (charFun (target : Measure ℝ) t)) := by
    refine (h2 t).congr' ?_
    filter_upwards [eventually_totalCount_pos] with e he
    rw [charFun_apply_real, hintegral _ e he]
  have hweak : Tendsto law atTop (𝓝 target) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    apply Filter.tendsto_iff_forall_eventually_mem.mpr
    intro s hs
    have hmem := Filter.eventually_inf_principal.mp ((hchar t).eventually_mem hs)
    filter_upwards [hmem] with e he
    by_cases hpos : 0 < totalCount e
    · exact he hpos
    · have hlaw : law e = target := dif_neg hpos
      rw [hlaw]
      exact mem_of_mem_nhds hs
  have htest := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hweak.mono_left (inf_le_left : admissibleEdgeLimit ≤ atTop))) f
  refine htest.congr' ?_
  filter_upwards [eventually_totalCount_pos] with e he
  rw [hintegral _ e he]
  simp only [uniformAverage, point, smul_eq_mul, div_eq_inv_mul]

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_asymptotic_distribution_of_form_of_polyhedra.main := by
  intro h1 h2 f
  exact ⟨lln_of_variance_tendsto_zero h1 f, clt_of_characteristic_functions h2 f⟩

end OMA.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1
