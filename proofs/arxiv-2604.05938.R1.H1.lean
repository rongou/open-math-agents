import OMAReductions.R_arxiv_2604_05938_R1
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.P_arxiv_2604_05938_R1_H1

open OMA.S_arxiv_2604_05938

/-! ## Part 1: Elementary real analysis helpers -/

private lemma exp_le_one_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound (x := u) hu (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.succ_eq_add_one, Nat.reduceAdd,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  have h1 : Real.exp u - (1 + u) ≤ |u| ^ 2 * (3 / (2 * 2)) :=
    (le_abs_self _).trans hb
  rw [sq_abs] at h1
  nlinarith [sq_nonneg u]

private lemma min_rpow_le {d a b γ : ℝ} (hd : 0 ≤ d) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ha : d ≤ a) (hb : d ≤ b) :
    d ≤ a ^ (1 - γ) * b ^ γ := by
  rcases eq_or_lt_of_le hd with rfl | hdpos
  · exact mul_nonneg (Real.rpow_nonneg (ha.trans' le_rfl) _) (Real.rpow_nonneg (hb.trans' le_rfl) _)
  · calc
      d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ = d ^ ((1 - γ) + γ) := by congr 1; ring
      _ = d ^ (1 - γ) * d ^ γ := Real.rpow_add hdpos (1 - γ) γ
      _ ≤ a ^ (1 - γ) * b ^ γ :=
        mul_le_mul (Real.rpow_le_rpow hd ha (by linarith))
          (Real.rpow_le_rpow hd hb (le_of_lt hγ0))
          (Real.rpow_nonneg hd _) (Real.rpow_nonneg (hd.trans ha) _)

private lemma sum_nat_rpow_le {p : ℝ} (hp0 : -1 < p) (hp1 : p < 0) :
    ∀ k : ℕ, ∑ m ∈ Finset.range k, ((m + 1 : ℕ) : ℝ) ^ p ≤ (k : ℝ) ^ (1 + p) / (1 + p) := by
  have h1p : 0 < 1 + p := by linarith
  intro k
  rw [le_div_iff₀ h1p]
  induction k with
  | zero =>
    simp [Real.zero_rpow (ne_of_gt h1p)]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hstep : ((k + 1 : ℕ) : ℝ) ^ p * (1 + p) ≤
        ((k + 1 : ℕ) : ℝ) ^ (1 + p) - (k : ℝ) ^ (1 + p) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow, one_mul,
          Real.zero_rpow (ne_of_gt h1p), sub_zero]
        linarith
      · have hlt : (k : ℝ) < (k + 1 : ℕ) := by push_cast; linarith
        have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
        have hcont : ContinuousOn (fun u : ℝ => u ^ (1 + p)) (Set.Icc (k : ℝ) (k + 1 : ℕ)) := by
          intro u hu
          exact (Real.continuousAt_rpow_const u (1 + p) (Or.inl (ne_of_gt (lt_of_lt_of_le hk0 hu.1)))).continuousWithinAt
        have hderiv : ∀ u ∈ Set.Ioo (k : ℝ) (k + 1 : ℕ),
            HasDerivAt (fun x : ℝ => x ^ (1 + p)) ((1 + p) * u ^ p) u := by
          intro u hu
          have h := Real.hasDerivAt_rpow_const (x := u) (p := 1 + p) (Or.inl (ne_of_gt (lt_trans hk0 hu.1)))
          simpa [add_sub_cancel_left] using h
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (1 + p))
          (fun u => (1 + p) * u ^ p) hlt hcont hderiv
        have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        rw [hdiff, div_one] at hslope
        have hcpos : 0 < c := lt_trans hk0 hc.1
        have hcle : ((k + 1 : ℕ) : ℝ) ^ p ≤ c ^ p :=
          Real.rpow_le_rpow_of_nonpos hcpos (le_of_lt hc.2) (le_of_lt hp1)
        have hmul := mul_le_mul_of_nonneg_left hcle (le_of_lt h1p)
        linarith
    linarith

private lemma two_pow_exp_bound {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      (2 : ℝ) ^ (12 * j) * Real.exp (-c2 * (2 : ℝ) ^ (c1 * (j : ℝ))) ≤ C * (1 / 2 : ℝ) ^ j := by
  let k : ℕ := Nat.ceil (13 / c1)
  have hk : 13 ≤ (k : ℝ) * c1 := by
    have h := Nat.le_ceil (13 / c1)
    exact (div_le_iff₀ hc1).mp h
  refine ⟨(k.factorial : ℝ) / c2 ^ k, by positivity, fun j => ?_⟩
  have hbase : 0 < (2 : ℝ) ^ (c1 * (j : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have harg : 0 < c2 * (2 : ℝ) ^ (c1 * (j : ℝ)) := mul_pos hc2 hbase
  have hexp : (c2 * (2 : ℝ) ^ (c1 * (j : ℝ))) ^ k / (k.factorial : ℝ) ≤
      Real.exp (c2 * (2 : ℝ) ^ (c1 * (j : ℝ))) :=
    Real.pow_div_factorial_le_exp _ (le_of_lt harg) k
  have hinv : Real.exp (-c2 * (2 : ℝ) ^ (c1 * (j : ℝ))) ≤
      (k.factorial : ℝ) / (c2 * (2 : ℝ) ^ (c1 * (j : ℝ))) ^ k := by
    rw [show -c2 * (2 : ℝ) ^ (c1 * (j : ℝ)) = -(c2 * (2 : ℝ) ^ (c1 * (j : ℝ))) by ring,
      Real.exp_neg, le_div_iff₀ (pow_pos harg k)]
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 := (div_le_iff₀ hfac).mp hexp
    have h2 : (Real.exp (c2 * (2 : ℝ) ^ (c1 * (j : ℝ))))⁻¹ * (c2 * (2 : ℝ) ^ (c1 * (j : ℝ))) ^ k ≤
        (Real.exp (c2 * (2 : ℝ) ^ (c1 * (j : ℝ))))⁻¹ *
          (Real.exp (c2 * (2 : ℝ) ^ (c1 * (j : ℝ))) * (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr (Real.exp_pos _)))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _)), one_mul] at h2
  have hpow : (2 : ℝ) ^ (13 * j) ≤ ((2 : ℝ) ^ (c1 * (j : ℝ))) ^ k := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (c1 * (j : ℝ))) k, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) (13 * j)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hmul : (2 : ℝ) ^ (12 * j) * Real.exp (-c2 * (2 : ℝ) ^ (c1 * (j : ℝ))) ≤
      (2 : ℝ) ^ (12 * j) * ((k.factorial : ℝ) / (c2 ^ k * ((2 : ℝ) ^ (c1 * (j : ℝ))) ^ k)) := by
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hden : c2 ^ k * (2 : ℝ) ^ (13 * j) ≤ c2 ^ k * ((2 : ℝ) ^ (c1 * (j : ℝ))) ^ k :=
    mul_le_mul_of_nonneg_left hpow (pow_nonneg (le_of_lt hc2) k)
  have hstep : (k.factorial : ℝ) / (c2 ^ k * ((2 : ℝ) ^ (c1 * (j : ℝ))) ^ k) ≤
      (k.factorial : ℝ) / (c2 ^ k * (2 : ℝ) ^ (13 * j)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
  calc
    (2 : ℝ) ^ (12 * j) * Real.exp (-c2 * (2 : ℝ) ^ (c1 * (j : ℝ)))
      ≤ (2 : ℝ) ^ (12 * j) * ((k.factorial : ℝ) / (c2 ^ k * (2 : ℝ) ^ (13 * j))) :=
        hmul.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
    _ = ((k.factorial : ℝ) / c2 ^ k) * (1 / 2 : ℝ) ^ j := by
        have h13 : (2 : ℝ) ^ (13 * j) = (2 : ℝ) ^ (12 * j) * (2 : ℝ) ^ j := by
          rw [← pow_add]; congr 1; omega
        rw [h13, one_div, inv_pow]
        field_simp

/-! ## Part 2: Elementary Bernstein inequality -/

private lemma bernstein_pos_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ℕ}
    {X : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun i : s => X i.1) μ)
    (hmeas : ∀ i ∈ s, Measurable (X i))
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    {B V lam : ℝ} (hB : 0 < B) (hV : 0 < V) (hlam : 0 < lam)
    (hbnd : ∀ i ∈ s, ∀ ω, |X i ω| ≤ B)
    (hvar : ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ ≤ V) :
    μ {ω | lam ≤ ∑ i ∈ s, X i ω} ≤
      ENNReal.ofReal (Real.exp (- (1 / 2) * min (lam / B) (lam ^ 2 / (2 * V)))) := by
  let t : ℝ := min (1 / B) (lam / (2 * V))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have htB : t * B ≤ 1 := by
    have h1 : t ≤ 1 / B := min_le_left _ _
    exact (le_div_iff₀ hB).mp h1
  have htV : t * V ≤ lam / 2 := by
    have h1 : t ≤ lam / (2 * V) := min_le_right _ _
    have h2 : t * (2 * V) ≤ lam := (le_div_iff₀ (by positivity)).mp h1
    linarith
  let E : s → Ω → ℝ := fun i ω => Real.exp (t * X i.1 ω)
  have hE_meas : ∀ i : s, Measurable (E i) := fun i =>
    Real.continuous_exp.measurable.comp (measurable_const.mul (hmeas i.1 i.2))
  have hE_ind : iIndepFun E μ :=
    hind.comp (fun _ x => Real.exp (t * x)) (fun _ => Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hE_int : ∫ ω, (∏ i : s, E i) ω ∂μ = ∏ i : s, ∫ ω, E i ω ∂μ :=
    hE_ind.integral_prod_eq_prod_integral (fun i => (hE_meas i).aestronglyMeasurable)
  have hE_eq : (fun ω => (∏ i : s, E i) ω) = (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) := by
    ext ω
    simp only [Finset.prod_apply, E, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_coe_sort s (fun i => Real.exp (t * X i ω))
  have hEach : ∀ i : s, ∫ ω, E i ω ∂μ ≤ Real.exp (t ^ 2 * ∫ ω, (X i.1 ω) ^ 2 ∂μ) := by
    intro i
    have hXi_int : Integrable (X i.1) μ :=
      Integrable.of_bound (hmeas i.1 i.2).aestronglyMeasurable B (ae_of_all μ (hbnd i.1 i.2))
    have hXi2_int : Integrable (fun ω => (X i.1 ω) ^ 2) μ :=
      Integrable.of_bound ((hmeas i.1 i.2).pow_const 2).aestronglyMeasurable (B ^ 2)
        (ae_of_all μ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbnd i.1 i.2 ω) 2)
    have hEi_int : Integrable (E i) μ :=
      Integrable.of_bound (hE_meas i).aestronglyMeasurable (Real.exp 1)
        (ae_of_all μ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
          apply Real.exp_le_exp.mpr
          have h1 : t * X i.1 ω ≤ |t * X i.1 ω| := le_abs_self _
          rw [abs_mul, abs_of_pos ht_pos] at h1
          exact h1.trans ((mul_le_mul_of_nonneg_left (hbnd i.1 i.2 ω) (le_of_lt ht_pos)).trans htB))
    have hpt : ∀ ω, E i ω ≤ 1 + t * X i.1 ω + t ^ 2 * (X i.1 ω) ^ 2 := by
      intro ω
      have hu : |t * X i.1 ω| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact (mul_le_mul_of_nonneg_left (hbnd i.1 i.2 ω) (le_of_lt ht_pos)).trans htB
      have h := exp_le_one_add_sq hu
      simpa [E, mul_pow] using h
    have h1_int : Integrable (fun ω => 1 + t * X i.1 ω) μ :=
      (integrable_const (1 : ℝ)).add (hXi_int.const_mul t)
    have h2_int : Integrable (fun ω => t ^ 2 * (X i.1 ω) ^ 2) μ := hXi2_int.const_mul (t ^ 2)
    have hrhs_int : Integrable (fun ω => 1 + t * X i.1 ω + t ^ 2 * (X i.1 ω) ^ 2) μ :=
      h1_int.add h2_int
    have hint_le : ∫ ω, E i ω ∂μ ≤ ∫ ω, (1 + t * X i.1 ω + t ^ 2 * (X i.1 ω) ^ 2) ∂μ :=
      integral_mono hEi_int hrhs_int hpt
    have hrhs_eq : ∫ ω, (1 + t * X i.1 ω + t ^ 2 * (X i.1 ω) ^ 2) ∂μ =
        1 + t ^ 2 * ∫ ω, (X i.1 ω) ^ 2 ∂μ := by
      rw [integral_add h1_int h2_int,
        integral_add (integrable_const (1 : ℝ)) (hXi_int.const_mul t),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        hmean i.1 i.2, mul_zero, add_zero]
    rw [hrhs_eq] at hint_le
    exact hint_le.trans (by linarith [Real.add_one_le_exp (t ^ 2 * ∫ ω, (X i.1 ω) ^ 2 ∂μ)])
  have hprod_le : ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂μ ≤ Real.exp (t ^ 2 * V) := by
    rw [← hE_eq, hE_int]
    calc
      ∏ i : s, ∫ ω, E i ω ∂μ ≤ ∏ i : s, Real.exp (t ^ 2 * ∫ ω, (X i.1 ω) ^ 2 ∂μ) :=
        Finset.prod_le_prod (fun i _ => integral_nonneg fun ω => le_of_lt (Real.exp_pos _)) (fun i _ => hEach i)
      _ = Real.exp (∑ i : s, t ^ 2 * ∫ ω, (X i.1 ω) ^ 2 ∂μ) := (Real.exp_sum _ _).symm
      _ = Real.exp (t ^ 2 * ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ) := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort s (fun i => ∫ ω, (X i ω) ^ 2 ∂μ)]
      _ ≤ Real.exp (t ^ 2 * V) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar (sq_nonneg t))
  have hS_meas : Measurable (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum s (fun i hi => hmeas i hi)))
  have hS_int : Integrable (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) μ :=
    Integrable.of_bound hS_meas.aestronglyMeasurable (Real.exp (s.card * (t * B)))
      (ae_of_all μ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
        apply Real.exp_le_exp.mpr
        have h1 : ∑ i ∈ s, X i ω ≤ ∑ i ∈ s, B :=
          Finset.sum_le_sum fun i hi => (le_abs_self _).trans (hbnd i hi ω)
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt ht_pos)
        linarith)
  have hmarkov : ENNReal.ofReal (Real.exp (t * lam)) * μ {ω | lam ≤ ∑ i ∈ s, X i ω} ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ s, X i ω)) ∂μ := by
    have hsub : {ω | lam ≤ ∑ i ∈ s, X i ω} ⊆
        {ω | ENNReal.ofReal (Real.exp (t * lam)) ≤ ENNReal.ofReal (Real.exp (t * ∑ i ∈ s, X i ω))} := by
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (le_of_lt ht_pos)))
    have hmono : ENNReal.ofReal (Real.exp (t * lam)) * μ {ω | lam ≤ ∑ i ∈ s, X i ω} ≤
        ENNReal.ofReal (Real.exp (t * lam)) *
          μ {ω | ENNReal.ofReal (Real.exp (t * lam)) ≤ ENNReal.ofReal (Real.exp (t * ∑ i ∈ s, X i ω))} := by
      gcongr
    exact hmono.trans
      (mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp hS_meas).aemeasurable _)
  rw [← ofReal_integral_eq_lintegral_ofReal hS_int (ae_of_all μ fun _ => le_of_lt (Real.exp_pos _))] at hmarkov
  have hmarkov2 : ENNReal.ofReal (Real.exp (t * lam)) * μ {ω | lam ≤ ∑ i ∈ s, X i ω} ≤
      ENNReal.ofReal (Real.exp (t ^ 2 * V)) :=
    hmarkov.trans (ENNReal.ofReal_le_ofReal hprod_le)
  have hcancel : ENNReal.ofReal (Real.exp (- (t * lam))) * ENNReal.ofReal (Real.exp (t * lam)) = 1 := by
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hstep : μ {ω | lam ≤ ∑ i ∈ s, X i ω} ≤ ENNReal.ofReal (Real.exp (t ^ 2 * V - t * lam)) := by
    calc
      μ {ω | lam ≤ ∑ i ∈ s, X i ω}
        = ENNReal.ofReal (Real.exp (-(t * lam))) *
            (ENNReal.ofReal (Real.exp (t * lam)) * μ {ω | lam ≤ ∑ i ∈ s, X i ω}) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(t * lam))) * ENNReal.ofReal (Real.exp (t ^ 2 * V)) := by gcongr
      _ = ENNReal.ofReal (Real.exp (t ^ 2 * V - t * lam)) := by
          rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
          congr 2; ring
  refine hstep.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have htlam : t * lam = min (lam / B) (lam ^ 2 / (2 * V)) := by
    dsimp [t]
    rw [min_mul_of_nonneg _ _ (le_of_lt hlam)]
    congr 1 <;> ring
  rw [← htlam]
  have : t * (t * V) ≤ t * (lam / 2) := mul_le_mul_of_nonneg_left htV (le_of_lt ht_pos)
  linarith

private lemma bernstein_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ℕ}
    {X : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun i : s => X i.1) μ)
    (hmeas : ∀ i ∈ s, Measurable (X i))
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    {B V lam : ℝ} (hB : 0 < B) (hV : 0 < V) (hlam : 0 < lam)
    (hbnd : ∀ i ∈ s, ∀ ω, |X i ω| ≤ B)
    (hvar : ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ ≤ V) :
    μ {ω | lam ≤ |∑ i ∈ s, X i ω|} ≤
      2 * ENNReal.ofReal (Real.exp (- (1 / 2) * min (lam / B) (lam ^ 2 / (2 * V)))) := by
  have hsub : {ω | lam ≤ |∑ i ∈ s, X i ω|} ⊆
      {ω | lam ≤ ∑ i ∈ s, X i ω} ∪ {ω | lam ≤ ∑ i ∈ s, (-X i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [Finset.sum_neg_distrib]
    rcases le_or_gt 0 (∑ i ∈ s, X i ω) with h | h
    · left; rwa [abs_of_nonneg h] at hω
    · right; rwa [abs_of_neg h] at hω
  have h1 := bernstein_pos_le hind hmeas hmean hB hV hlam hbnd hvar
  have hind_neg : iIndepFun (fun i : s => fun ω => -X i.1 ω) μ :=
    hind.comp (fun _ x => -x) (fun _ => measurable_neg)
  have h2 := bernstein_pos_le (X := fun i ω => -X i ω) hind_neg
    (fun i hi => (hmeas i hi).neg)
    (fun i hi => by rw [integral_neg, hmean i hi, neg_zero])
    hB hV hlam
    (fun i hi ω => by rw [abs_neg]; exact hbnd i hi ω)
    (by simpa [neg_sq] using hvar)
  calc
    μ {ω | lam ≤ |∑ i ∈ s, X i ω|}
      ≤ μ ({ω | lam ≤ ∑ i ∈ s, X i ω} ∪ {ω | lam ≤ ∑ i ∈ s, (-X i ω)}) := measure_mono hsub
    _ ≤ μ {ω | lam ≤ ∑ i ∈ s, X i ω} + μ {ω | lam ≤ ∑ i ∈ s, (-X i ω)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (- (1 / 2) * min (lam / B) (lam ^ 2 / (2 * V)))) +
        ENNReal.ofReal (Real.exp (- (1 / 2) * min (lam / B) (lam ^ 2 / (2 * V)))) := add_le_add h1 h2
    _ = 2 * ENNReal.ofReal (Real.exp (- (1 / 2) * min (lam / B) (lam ^ 2 / (2 * V)))) := by rw [← two_mul]

/-! ## Part 3: Canonical dyadic block decomposition -/

private lemma dyadic_prefix_sum_le (f : ℕ → ℝ) (j : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hblock : ∀ r ≤ j, ∀ u : ℕ, 2 ^ j ≤ u * 2 ^ r → (u + 1) * 2 ^ r ≤ 2 ^ (j + 1) →
      |∑ m ∈ Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r), f m| ≤ M) :
    ∀ r ≤ j, ∀ u : ℕ, 2 ^ j ≤ u * 2 ^ r → (u + 1) * 2 ^ r ≤ 2 ^ (j + 1) →
      ∀ b, u * 2 ^ r ≤ b → b ≤ (u + 1) * 2 ^ r →
        |∑ m ∈ Finset.Ico (u * 2 ^ r) b, f m| ≤ ((r : ℝ) + 1) * M := by
  intro r
  induction r with
  | zero =>
    intro hr u hu1 hu2 b hb1 hb2
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul] at hu1 hu2 hb1 hb2 ⊢
    by_cases hbe : b = u
    · subst hbe; simp [hM]
    · have hbu : b = u + 1 := by omega
      subst hbu
      simpa using hblock 0 hr u (by simpa using hu1) (by simpa using hu2)
  | succ r ih =>
    intro hr u hu1 hu2 b hb1 hb2
    let mid : ℕ := (2 * u + 1) * 2 ^ r
    have hlo : u * 2 ^ (r + 1) = (2 * u) * 2 ^ r := by ring
    have hhi : (u + 1) * 2 ^ (r + 1) = (2 * u + 2) * 2 ^ r := by ring
    have hmid_lo : 2 ^ j ≤ (2 * u) * 2 ^ r := by omega
    have hmid_hi : (2 * u + 1) * 2 ^ r ≤ 2 ^ (j + 1) := by
      have : (2 * u + 1) * 2 ^ r ≤ (2 * u + 2) * 2 ^ r := Nat.mul_le_mul_right _ (by omega)
      omega
    have hlo_le_mid : (2 * u) * 2 ^ r ≤ mid := by
      dsimp [mid]; exact Nat.mul_le_mul_right _ (by omega)
    have hmid_le_hi : mid ≤ (2 * u + 2) * 2 ^ r := by
      dsimp [mid]; exact Nat.mul_le_mul_right _ (by omega)
    by_cases hbm : b ≤ mid
    · have h1 := ih (by omega) (2 * u) hmid_lo hmid_hi b (by omega) hbm
      rw [hlo]
      exact h1.trans (by push_cast; nlinarith)
    · have hsplit : Finset.Ico (u * 2 ^ (r + 1)) b =
          Finset.Ico ((2 * u) * 2 ^ r) mid ∪ Finset.Ico mid b := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico ((2 * u) * 2 ^ r) mid) (Finset.Ico mid b) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hfirst : |∑ m ∈ Finset.Ico ((2 * u) * 2 ^ r) mid, f m| ≤ M :=
        hblock r (by omega) (2 * u) hmid_lo hmid_hi
      have hsec_hi : ((2 * u + 1) + 1) * 2 ^ r ≤ 2 ^ (j + 1) := by
        rw [show 2 * u + 1 + 1 = 2 * u + 2 by omega, ← hhi]; exact hu2
      have hsec : |∑ m ∈ Finset.Ico mid b, f m| ≤ ((r : ℝ) + 1) * M :=
        ih (by omega) (2 * u + 1) (hmid_lo.trans hlo_le_mid) hsec_hi b (by omega)
          (by rw [show 2 * u + 1 + 1 = 2 * u + 2 by omega, ← hhi]; exact hb2)
      calc
        |∑ m ∈ Finset.Ico ((2 * u) * 2 ^ r) mid, f m + ∑ m ∈ Finset.Ico mid b, f m|
          ≤ |∑ m ∈ Finset.Ico ((2 * u) * 2 ^ r) mid, f m| + |∑ m ∈ Finset.Ico mid b, f m| := abs_add_le _ _
        _ ≤ M + ((r : ℝ) + 1) * M := add_le_add hfirst hsec
        _ = (((r + 1 : ℕ) : ℝ) + 1) * M := by push_cast; ring

private lemma dyadic_shell_interval_le (f : ℕ → ℝ) (j : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hblock : ∀ r ≤ j, ∀ u : ℕ, 2 ^ j ≤ u * 2 ^ r → (u + 1) * 2 ^ r ≤ 2 ^ (j + 1) →
      |∑ m ∈ Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r), f m| ≤ M)
    {a b : ℕ} (ha : 2 ^ j ≤ a) (hab : a ≤ b) (hb : b ≤ 2 ^ (j + 1)) :
    |∑ m ∈ Finset.Ico a b, f m| ≤ 2 * ((j : ℝ) + 1) * M := by
  have h1 := dyadic_prefix_sum_le f j M hM hblock j le_rfl 1 (by simp) (by rw [pow_succ, mul_comm]) a (by simpa using ha) (by simpa [pow_succ, mul_comm] using hab.trans hb)
  have h2 := dyadic_prefix_sum_le f j M hM hblock j le_rfl 1 (by simp) (by rw [pow_succ, mul_comm]) b (by simpa using ha.trans hab) (by simpa [pow_succ, mul_comm] using hb)
  simp only [one_mul] at h1 h2
  have hsplit : Finset.Ico (2 ^ j) b = Finset.Ico (2 ^ j) a ∪ Finset.Ico a b := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico (2 ^ j) a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2; simp at hm1 hm2; omega
  have heq : ∑ m ∈ Finset.Ico a b, f m =
      (∑ m ∈ Finset.Ico (2 ^ j) b, f m) - (∑ m ∈ Finset.Ico (2 ^ j) a, f m) := by
    rw [hsplit, Finset.sum_union hdisj]; ring
  rw [heq]
  calc
    |(∑ m ∈ Finset.Ico (2 ^ j) b, f m) - (∑ m ∈ Finset.Ico (2 ^ j) a, f m)|
      ≤ |∑ m ∈ Finset.Ico (2 ^ j) b, f m| + |∑ m ∈ Finset.Ico (2 ^ j) a, f m| := abs_sub _ _
    _ ≤ ((j : ℝ) + 1) * M + ((j : ℝ) + 1) * M := add_le_add h2 h1
    _ = 2 * ((j : ℝ) + 1) * M := by ring

private lemma Ico_dyadic_sum_le (f : ℕ → ℝ) (B : ℕ → ℝ) (j0 : ℕ)
    (hshell : ∀ j ≥ j0, ∀ a b, 2 ^ j ≤ a → a ≤ b → b ≤ 2 ^ (j + 1) →
      |∑ m ∈ Finset.Ico a b, f m| ≤ B j)
    {K M : ℕ} (hK : 2 ^ j0 ≤ K) (hKM : K ≤ M) :
    ∃ J : ℕ, j0 ≤ J ∧ |∑ m ∈ Finset.Ico K M, f m| ≤ ∑ j ∈ Finset.Ico j0 J, B j := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, j0 ≤ J ∧ M ≤ 2 ^ J :=
    ⟨max j0 M, le_max_left _ _, le_trans (le_max_right _ _) (Nat.lt_two_pow_self.le)⟩
  refine ⟨J, hJ.1, ?_⟩
  have hpart : ∀ n : ℕ, j0 ≤ n → ∀ a b, 2 ^ j0 ≤ a → a ≤ b → b ≤ 2 ^ n →
      |∑ m ∈ Finset.Ico a b, f m| ≤ ∑ j ∈ Finset.Ico j0 n, B j := by
    intro n
    induction n with
    | zero =>
      intro hn a b ha hab hb
      have hj0 : j0 = 0 := by omega
      subst hj0
      have hba : a = b := by omega
      subst hba
      simp
    | succ n ih =>
      intro hn a b ha hab hb
      by_cases hlt : j0 ≤ n
      · rw [Finset.sum_Ico_succ_top hlt]
        by_cases hbn : b ≤ 2 ^ n
        · have hprev := ih hlt a b ha hab hbn
          have hBn : 0 ≤ B n := by
            have := hshell n hlt (2 ^ n) (2 ^ n) le_rfl le_rfl (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
            simpa using this
          linarith
        · by_cases han : a ≤ 2 ^ n
          · have hsplit : Finset.Ico a b = Finset.Ico a (2 ^ n) ∪ Finset.Ico (2 ^ n) b := by
              ext m; simp only [Finset.mem_Ico, Finset.mem_union]; omega
            have hdisj : Disjoint (Finset.Ico a (2 ^ n)) (Finset.Ico (2 ^ n) b) := by
              rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; omega
            rw [hsplit, Finset.sum_union hdisj]
            have h1 := ih hlt a (2 ^ n) ha han le_rfl
            have h2 := hshell n hlt (2 ^ n) b le_rfl (by omega) hb
            exact (abs_add_le _ _).trans (add_le_add h1 h2)
          · have hprev0 : 0 ≤ ∑ j ∈ Finset.Ico j0 n, B j := by
              refine Finset.sum_nonneg fun j hj => ?_
              have hj' := (Finset.mem_Ico.mp hj).1
              have := hshell j hj' (2 ^ j) (2 ^ j) le_rfl le_rfl (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
              simpa using this
            have h2 := hshell n hlt a b (by omega) hab hb
            linarith
      · have heq : j0 = n + 1 := by omega
        subst heq
        have hba : a = b := by omega
        subst hba
        simp
  exact hpart J hJ.1 K M hK hKM hJ.2

/-! ## Part 4: Tail + Centering summability -/

private noncomputable def truncVal (η : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ (m : ℝ) ^ η then x else 0

private noncomputable def tailVal (η : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ (m : ℝ) ^ η then 0 else x

private lemma trunc_add_tail (η : ℝ) (m : ℕ) (x : ℝ) :
    truncVal η m x + tailVal η m x = x := by
  unfold truncVal tailVal
  split_ifs <;> ring

private lemma measurable_truncVal (η : ℝ) (m : ℕ) : Measurable (truncVal η m) :=
  Measurable.ite (measurableSet_le measurable_abs measurable_const) measurable_id measurable_const

private lemma measurable_tailVal (η : ℝ) (m : ℕ) : Measurable (tailVal η m) :=
  Measurable.ite (measurableSet_le measurable_abs measurable_const) measurable_const measurable_id

private lemma lintegral_tail_tsum_ne_top (θ : Measure ℝ) [IsProbabilityMeasure θ]
    (hθ : centeredFiniteVariance θ) {α γ η : ℝ}
    (hγ0 : 0 < γ) (hα1 : α < 1) (h1ga : 1 + γ - α < η) (hη : η < 1 / 2) :
    ∑' m : ℕ, ∫⁻ x, ENNReal.ofReal
      (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m x|) ∂θ ≠ ⊤ := by
  have h1gapos : 0 < 1 + γ - α := by linarith
  have hηpos : 0 < η := lt_trans h1gapos h1ga
  have hgam : γ - α < 0 := by linarith
  have hmeas : ∀ m : ℕ, Measurable (fun x : ℝ =>
      ENNReal.ofReal (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m x|)) := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_tailVal η m).abs)
  rw [← lintegral_tsum (fun m => (hmeas m).aemeasurable)]
  have hpt : ∀ x : ℝ, (∑' m : ℕ, ENNReal.ofReal
      (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m x|)) ≤
      ENNReal.ofReal ((1 + x ^ 2) / (1 + γ - α)) := by
    intro x
    by_cases hx1 : |x| ≤ 1
    · have hzero : ∀ m : ℕ, ENNReal.ofReal
          (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m x|) = 0 := by
        intro m
        by_cases hm : m = 0
        · simp [hm]
        · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
          have hpow : (1 : ℝ) ≤ (m : ℝ) ^ η := Real.one_le_rpow hm1 (le_of_lt hηpos)
          simp [hm, tailVal, hx1.trans hpow]
      simp [hzero]
    · push Not at hx1
      let K : ℕ := Nat.floor (|x| ^ (1 / η))
      have hsupp : ∀ m : ℕ, m ∉ Finset.range (K + 1) →
          ENNReal.ofReal (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m x|) = 0 := by
        intro m hm
        simp only [Finset.mem_range, not_lt] at hm
        have hmpos : 0 < m := by omega
        have hm_gt : |x| ^ (1 / η) < (m : ℝ) :=
          lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hm)
        have hle : |x| ≤ (m : ℝ) ^ η := by
          have h1 : (|x| ^ (1 / η)) ^ η ≤ (m : ℝ) ^ η :=
            Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg x) _) (le_of_lt hm_gt) (le_of_lt hηpos)
          rw [← Real.rpow_mul (abs_nonneg x), one_div_mul_cancel (ne_of_gt hηpos), Real.rpow_one] at h1
          exact h1
        simp [Nat.ne_of_gt hmpos, tailVal, hle]
      rw [tsum_eq_sum hsupp, ← ENNReal.ofReal_sum_of_nonneg (fun m _ => by split_ifs <;> positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsum_le : (∑ m ∈ Finset.range (K + 1),
            if m = 0 then (0 : ℝ) else (m : ℝ) ^ (γ - α) * |tailVal η m x|) ≤
          |x| * ∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) ^ (γ - α) := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        have htail : |tailVal η (m + 1) x| ≤ |x| := by
          unfold tailVal; split_ifs <;> simp
        rw [mul_comm |x|]
        exact mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hrpow_sum := sum_nat_rpow_le (p := γ - α) (by linarith) hgam K
      rw [show 1 + (γ - α) = 1 + γ - α by ring] at hrpow_sum
      have hK_le : (K : ℝ) ≤ |x| ^ (1 / η) :=
        Nat.floor_le (Real.rpow_nonneg (abs_nonneg x) _)
      have hKp : (K : ℝ) ^ (1 + γ - α) ≤ |x| := by
        calc
          (K : ℝ) ^ (1 + γ - α) ≤ (|x| ^ (1 / η)) ^ (1 + γ - α) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hK_le (le_of_lt h1gapos)
          _ = |x| ^ ((1 + γ - α) / η) := by
            rw [← Real.rpow_mul (abs_nonneg x), one_div_mul_eq_div]
          _ ≤ |x| ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hx1) ((div_le_one hηpos).mpr (le_of_lt h1ga))
          _ = |x| := Real.rpow_one _
      calc
        (∑ m ∈ Finset.range (K + 1),
            if m = 0 then (0 : ℝ) else (m : ℝ) ^ (γ - α) * |tailVal η m x|)
          ≤ |x| * ((K : ℝ) ^ (1 + γ - α) / (1 + γ - α)) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left hrpow_sum (abs_nonneg x))
        _ ≤ |x| * (|x| / (1 + γ - α)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hKp (le_of_lt h1gapos)) (abs_nonneg x)
        _ = x ^ 2 / (1 + γ - α) := by rw [← mul_div_assoc, ← sq, sq_abs]
        _ ≤ (1 + x ^ 2) / (1 + γ - α) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt h1gapos)
  have hfin : (∫⁻ x, ENNReal.ofReal ((1 + x ^ 2) / (1 + γ - α)) ∂θ) ≠ ⊤ := by
    have hint : Integrable (fun x : ℝ => (1 + x ^ 2) / (1 + γ - α)) θ :=
      ((integrable_const (1 : ℝ)).add hθ.2).div_const (1 + γ - α)
    have hlt := hint.hasFiniteIntegral
    have heq : ∀ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) / (1 + γ - α)) =
        ‖(1 + x ^ 2) / (1 + γ - α)‖ₑ := fun x =>
      (Real.enorm_eq_ofReal (div_nonneg (by positivity) (le_of_lt h1gapos))).symm
    simp_rw [heq]
    exact hlt.ne
  exact ne_top_of_le_ne_top hfin (lintegral_mono hpt)

private lemma ae_Z_summable (θ : Measure ℝ) [IsProbabilityMeasure θ]
    (hθ : centeredFiniteVariance θ) {α γ η : ℝ}
    (hγ0 : 0 < γ) (hα1 : α < 1) (h1ga : 1 + γ - α < η) (hη : η < 1 / 2)
    (coord : ℕ → Fin 2 × ℤ) :
    ∀ᵐ ω ∂noiseLaw θ,
      Summable (fun m : ℕ =>
        if m = 0 then (0 : ℝ)
        else (m : ℝ) ^ (γ - α) * |tailVal η m (ω (coord m)) + ∫ x, truncVal η m x ∂θ|) := by
  have htsum_fin := lintegral_tail_tsum_ne_top θ hθ hγ0 hα1 h1ga hη
  have hx_int : Integrable (fun x : ℝ => x) θ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hθ.2) measurable_id.aestronglyMeasurable
      (ae_of_all θ fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hmean_eq : ∀ m : ℕ, |∫ x, truncVal η m x ∂θ| ≤ ∫ x, |tailVal η m x| ∂θ := by
    intro m
    have htr_int : Integrable (truncVal η m) θ := by
      refine Integrable.mono hx_int (measurable_truncVal η m).aestronglyMeasurable (ae_of_all θ fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; unfold truncVal; split_ifs <;> simp
    have hta_int : Integrable (tailVal η m) θ := by
      refine Integrable.mono hx_int (measurable_tailVal η m).aestronglyMeasurable (ae_of_all θ fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; unfold tailVal; split_ifs <;> simp
    have hadd : ∫ x, truncVal η m x ∂θ + ∫ x, tailVal η m x ∂θ = 0 := by
      rw [← integral_add htr_int hta_int]
      simp_rw [trunc_add_tail]
      exact hθ.1
    have hneg : ∫ x, truncVal η m x ∂θ = - ∫ x, tailVal η m x ∂θ := eq_neg_of_add_eq_zero_left hadd
    rw [hneg, abs_neg]
    exact abs_integral_le_integral_abs
  have hdet_summable : Summable (fun m : ℕ =>
      if m = 0 then (0 : ℝ) else (m : ℝ) ^ (γ - α) * |∫ x, truncVal η m x ∂θ|) := by
    have hle : ∀ m : ℕ,
        ENNReal.ofReal (if m = 0 then (0 : ℝ) else (m : ℝ) ^ (γ - α) * |∫ x, truncVal η m x ∂θ|) ≤
        ∫⁻ x, ENNReal.ofReal (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m x|) ∂θ := by
      intro m
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        have hta_int : Integrable (fun x => (m : ℝ) ^ (γ - α) * |tailVal η m x|) θ := by
          refine (Integrable.mono hx_int (measurable_tailVal η m).abs.aestronglyMeasurable
            (ae_of_all θ fun x => ?_)).const_mul _
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]; unfold tailVal; split_ifs <;> simp
        rw [← ofReal_integral_eq_lintegral_ofReal hta_int (ae_of_all θ fun _ => by positivity),
          integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmean_eq m) (by positivity))
    have hfin : (∑' m : ℕ, ENNReal.ofReal
        (if m = 0 then (0 : ℝ) else (m : ℝ) ^ (γ - α) * |∫ x, truncVal η m x ∂θ|)) ≠ ⊤ :=
      ne_top_of_le_ne_top htsum_fin (ENNReal.tsum_le_tsum hle)
    exact (ENNReal.summable_toReal hfin).congr fun m =>
      ENNReal.toReal_ofReal (by split_ifs <;> positivity)
  have hrand_fin : (∫⁻ ω, ∑' m : ℕ, ENNReal.ofReal
      (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m (ω (coord m))|) ∂noiseLaw θ) ≠ ⊤ := by
    have hmeas : ∀ m : ℕ, Measurable (fun ω : WaveNoise =>
        ENNReal.ofReal (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m (ω (coord m))|)) := by
      intro m
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((measurable_tailVal η m).comp (measurable_pi_apply (coord m))).abs)
    rw [lintegral_tsum (fun m => (hmeas m).aemeasurable)]
    have hmp : ∀ m : ℕ,
        ∫⁻ ω, ENNReal.ofReal (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m (ω (coord m))|) ∂noiseLaw θ =
        ∫⁻ x, ENNReal.ofReal (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m x|) ∂θ := by
      intro m
      have hm_base : Measurable (fun x : ℝ =>
          ENNReal.ofReal (if m = 0 then 0 else (m : ℝ) ^ (γ - α) * |tailVal η m x|)) := by
        by_cases hm : m = 0
        · simp [hm]
        · simp only [hm, ↓reduceIte]
          exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_tailVal η m).abs)
      exact (measurePreserving_eval_infinitePi (fun _ : Fin 2 × ℤ => θ) (coord m)).lintegral_comp hm_base
    simp_rw [hmp]
    exact htsum_fin
  filter_upwards [ae_lt_top (Measurable.tsum fun m => by
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_tailVal η m).comp (measurable_pi_apply (coord m))).abs)) hrand_fin]
    with ω hω
  have hrand_sum : Summable (fun m : ℕ =>
      if m = 0 then (0 : ℝ) else (m : ℝ) ^ (γ - α) * |tailVal η m (ω (coord m))|) := by
    have h := ENNReal.summable_toReal (ne_of_lt hω)
    refine h.congr fun m => ?_
    rw [ENNReal.toReal_ofReal (by split_ifs <;> positivity)]
  refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
    (hrand_sum.add hdet_summable)
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

/-! ## Part 5: Uniform dyadic Bernstein + grid bound -/

private lemma ae_dyadic_grid_bound (θ : Measure ℝ) [IsProbabilityMeasure θ]
    (hθ : centeredFiniteVariance θ) {β α η δ : ℝ}
    (hβ0 : 0 < β) (hα1 : α < 1) (hβα : β < α)
    (hη0 : 0 < η) (hη : η < 1 / 2) (hδ0 : 0 < δ)
    (coord : ℕ → Fin 2 × ℤ) (hinj : Function.Injective coord)
    (b : ℕ → ℝ → ℝ)
    (hb_bnd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, |b m t| ≤ (m : ℝ) ^ (-α))
    (hb_lip : ∀ m : ℕ, 1 ≤ m → ∀ t t' : ℝ, |b m t - b m t'| ≤ (m : ℝ) ^ (β - α) * |t - t'|)
    (ψ : ℝ → ℝ) (hψ_bnd : ∀ u, |ψ u| ≤ 1) (hψ_lip : ∀ u v, |ψ u - ψ v| ≤ |u - v|)
    (hψ_per : ∀ u, ψ (u + 2 * Real.pi) = ψ u)
    (R : ℕ) (hR : 1 ≤ R) :
    ∀ᵐ ω ∂noiseLaw θ, ∀ᶠ j : ℕ in Filter.atTop,
      ∀ r ≤ j, ∀ u : ℕ, 2 ^ j ≤ u * 2 ^ r → (u + 1) * 2 ^ r ≤ 2 ^ (j + 1) →
        ∀ t ∈ Set.Icc (-(R : ℝ)) (R : ℝ), ∀ x : ℝ,
          |∑ m ∈ Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r),
              (truncVal η m (ω (coord m)) - ∫ y, truncVal η m y ∂θ) *
                b m t * ψ (2 * Real.pi * (m : ℝ) * x)| ≤
            2 * (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) := by
  have hprob : IsProbabilityMeasure (noiseLaw θ) := by unfold noiseLaw; infer_instance
  let Y : ℕ → ℝ → ℝ := fun m y => truncVal η m y - ∫ z, truncVal η m z ∂θ
  let σ2 : ℝ := ∫ x, x ^ 2 ∂θ
  have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun x => sq_nonneg x
  let Vconst : ℝ := σ2 + 1
  have hVconst : 0 < Vconst := by linarith
  have hx_int : Integrable (fun x : ℝ => x) θ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hθ.2) measurable_id.aestronglyMeasurable
      (ae_of_all θ fun x => ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hY_meas : ∀ m, Measurable (Y m) := fun m => (measurable_truncVal η m).sub measurable_const
  have hY_bnd : ∀ m : ℕ, 1 ≤ m → ∀ y : ℝ, |Y m y| ≤ 2 * (m : ℝ) ^ η := by
    intro m hm y
    have htr : ∀ z, |truncVal η m z| ≤ (m : ℝ) ^ η := fun z => by
      unfold truncVal; split_ifs with h
      · exact h
      · rw [abs_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg m) _
    have hmu : |∫ z, truncVal η m z ∂θ| ≤ (m : ℝ) ^ η := by
      calc
        |∫ z, truncVal η m z ∂θ| ≤ ∫ z, |truncVal η m z| ∂θ := abs_integral_le_integral_abs
        _ ≤ ∫ _z, (m : ℝ) ^ η ∂θ := by
          refine integral_mono ?_ (integrable_const _) htr
          exact Integrable.of_bound (measurable_truncVal η m).abs.aestronglyMeasurable ((m : ℝ) ^ η)
            (ae_of_all θ fun z => by rw [Real.norm_eq_abs, abs_abs]; exact htr z)
        _ = (m : ℝ) ^ η := by rw [integral_const, probReal_univ, one_smul]
    calc
      |Y m y| ≤ |truncVal η m y| + |∫ z, truncVal η m z ∂θ| := abs_sub _ _
      _ ≤ (m : ℝ) ^ η + (m : ℝ) ^ η := add_le_add (htr y) hmu
      _ = 2 * (m : ℝ) ^ η := by ring
  have hY_mean : ∀ m, ∫ y, Y m y ∂θ = 0 := by
    intro m
    have htr_int : Integrable (truncVal η m) θ :=
      Integrable.mono hx_int (measurable_truncVal η m).aestronglyMeasurable
        (ae_of_all θ fun x => by rw [Real.norm_eq_abs, Real.norm_eq_abs]; unfold truncVal; split_ifs <;> simp)
    rw [integral_sub htr_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hY_var : ∀ m, ∫ y, (Y m y) ^ 2 ∂θ ≤ Vconst := by
    intro m
    have htr_int : Integrable (truncVal η m) θ :=
      Integrable.mono hx_int (measurable_truncVal η m).aestronglyMeasurable
        (ae_of_all θ fun x => by rw [Real.norm_eq_abs, Real.norm_eq_abs]; unfold truncVal; split_ifs <;> simp)
    have htr2_int : Integrable (fun y => (truncVal η m y) ^ 2) θ :=
      Integrable.mono' hθ.2 ((measurable_truncVal η m).pow_const 2).aestronglyMeasurable
        (ae_of_all θ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          unfold truncVal; split_ifs <;> simp [sq_nonneg])
    let c := ∫ z, truncVal η m z ∂θ
    have hexp : ∀ y, (Y m y) ^ 2 = (truncVal η m y) ^ 2 - 2 * c * truncVal η m y + c ^ 2 := fun y => by
      dsimp [Y, c]; ring
    simp_rw [hexp]
    have hsub_int : Integrable (fun y => (truncVal η m y) ^ 2 - 2 * c * truncVal η m y) θ :=
      htr2_int.sub (htr_int.const_mul (2 * c))
    rw [integral_add hsub_int (integrable_const _),
      integral_sub htr2_int (htr_int.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hle : ∫ y, (truncVal η m y) ^ 2 ∂θ ≤ σ2 :=
      integral_mono htr2_int hθ.2 fun y => by unfold truncVal; split_ifs <;> simp [sq_nonneg]
    have hc_eq : ∫ y, truncVal η m y ∂θ = c := rfl
    rw [hc_eq]
    nlinarith [sq_nonneg c]
  -- Define bad event on finite grid at dyadic level j
  let L : ℕ → ℕ := fun j => 2 ^ (5 * j)
  let lam : ℕ → ℝ := fun j => (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ))
  let tGrid : ℕ → Finset ℕ := fun j => Finset.range (2 * R * L j + 1)
  let xGrid : ℕ → Finset ℕ := fun j => Finset.range (L j + 1)
  let tPt : ℕ → ℕ → ℝ := fun j kt => -(R : ℝ) + (kt : ℝ) / (L j : ℝ)
  let xPt : ℕ → ℕ → ℝ := fun j kx => (kx : ℝ) / (L j : ℝ)
  let badGrid (j : ℕ) : Set WaveNoise :=
    ⋃ r ∈ Finset.range (j + 1),
    ⋃ u ∈ Finset.Ico (2 ^ (j - r)) (2 ^ (j + 1 - r)),
    ⋃ kt ∈ tGrid j,
    ⋃ kx ∈ xGrid j,
      {ω | lam j ≤ |∑ m ∈ Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r),
        Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)|}
  -- Bound the measure of `badGrid j` via Bernstein + union bound
  let c1 : ℝ := min (1 / 2 - η + δ) (2 * δ)
  let c2 : ℝ := (1 / 2) * min (1 / 4) (1 / (2 * Vconst))
  have hc1 : 0 < c1 := lt_min (by linarith) (by linarith)
  have hc2 : 0 < c2 := mul_pos (by norm_num) (lt_min (by norm_num) (by positivity))
  have hbad_meas : ∀ j : ℕ, noiseLaw θ (badGrid j) ≤
      ENNReal.ofReal (64 * (R : ℝ) * (2 : ℝ) ^ (12 * j) * Real.exp (-c2 * (2 : ℝ) ^ (c1 * (j : ℝ)))) := by
    intro j
    have hsingle : ∀ r ∈ Finset.range (j + 1), ∀ u ∈ Finset.Ico (2 ^ (j - r)) (2 ^ (j + 1 - r)),
        ∀ kt ∈ tGrid j, ∀ kx ∈ xGrid j,
          noiseLaw θ {ω | lam j ≤ |∑ m ∈ Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r),
            Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)|} ≤
          2 * ENNReal.ofReal (Real.exp (-c2 * (2 : ℝ) ^ (c1 * (j : ℝ)))) := by
      intro r hr u hu kt _ kx _
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hu1 : 2 ^ j ≤ u * 2 ^ r := by
        have := (Finset.mem_Ico.mp hu).1
        calc 2 ^ j = 2 ^ (j - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hrj]
          _ ≤ u * 2 ^ r := Nat.mul_le_mul_right _ this
      have hu2 : (u + 1) * 2 ^ r ≤ 2 ^ (j + 1) := by
        have := (Finset.mem_Ico.mp hu).2
        calc (u + 1) * 2 ^ r ≤ 2 ^ (j + 1 - r) * 2 ^ r := Nat.mul_le_mul_right _ this
          _ = 2 ^ (j + 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      let s : Finset ℕ := Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r)
      let W : ℕ → WaveNoise → ℝ := fun m ω =>
        Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)
      have h0 : iIndepFun (fun i (ω : WaveNoise) => ω i) (noiseLaw θ) :=
        iIndepFun_infinitePi (fun _ => measurable_id)
      have hemb : Function.Injective (fun k : s => coord k.1) := fun a b hab =>
        Subtype.ext (hinj hab)
      have hW_ind : iIndepFun (fun k : s => W k.1) (noiseLaw θ) :=
        (h0.precomp hemb).comp
          (fun k y => Y k.1 y * b k.1 (tPt j kt) * ψ (2 * Real.pi * (k.1 : ℝ) * xPt j kx))
          (fun k => ((hY_meas k.1).mul_const _).mul_const _)
      have hW_meas : ∀ m ∈ s, Measurable (W m) := fun m _ =>
        (((hY_meas m).comp (measurable_pi_apply (coord m))).mul_const _).mul_const _
      have hmp_int : ∀ m : ℕ, ∀ f : ℝ → ℝ, Measurable f →
          ∫ ω, f (ω (coord m)) ∂noiseLaw θ = ∫ y, f y ∂θ := by
        intro m f hf
        have hmp := measurePreserving_eval_infinitePi (fun _ : Fin 2 × ℤ => θ) (coord m)
        conv_rhs => rw [← hmp.map_eq]
        rw [integral_map (measurable_pi_apply (coord m)).aemeasurable hf.aestronglyMeasurable]
        rfl
      have hW_mean : ∀ m ∈ s, ∫ ω, W m ω ∂noiseLaw θ = 0 := by
        intro m _
        have heq : ∫ ω, W m ω ∂noiseLaw θ =
            (∫ ω, Y m (ω (coord m)) ∂noiseLaw θ) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx) := by
          simp only [W, integral_mul_const]
        rw [heq, hmp_int m (Y m) (hY_meas m), hY_mean m, zero_mul, zero_mul]
      let Bj : ℝ := 4 * (2 : ℝ) ^ ((η - α) * (j : ℝ))
      let Vj : ℝ := Vconst * (2 : ℝ) ^ ((1 - 2 * α) * (j : ℝ))
      have hBj : 0 < Bj := by positivity
      have hVj : 0 < Vj := by positivity
      have hlamj : 0 < lam j := Real.rpow_pos_of_pos (by norm_num) _
      have hW_bnd : ∀ m ∈ s, ∀ ω, |W m ω| ≤ Bj := by
        intro m hm ω
        have hm1 : 2 ^ j ≤ m := hu1.trans (Finset.mem_Ico.mp hm).1
        have hm2 : m < 2 ^ (j + 1) := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hu2
        have hmpos : 1 ≤ m := le_trans (Nat.one_le_two_pow) hm1
        have hm_r1 : (2 : ℝ) ^ (j : ℝ) ≤ (m : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hm1
        have hm_r2 : (m : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) + 1) := by
          rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
          exact_mod_cast (le_of_lt hm2)
        have hm_eta : (m : ℝ) ^ η ≤ 2 * (2 : ℝ) ^ (η * (j : ℝ)) := by
          calc
            (m : ℝ) ^ η ≤ ((2 : ℝ) ^ ((j : ℝ) + 1)) ^ η :=
              Real.rpow_le_rpow (Nat.cast_nonneg m) hm_r2 (le_of_lt hη0)
            _ = (2 : ℝ) ^ (η * (j : ℝ) + η) := by
              rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
            _ = (2 : ℝ) ^ (η * (j : ℝ)) * (2 : ℝ) ^ η := Real.rpow_add (by norm_num) _ _
            _ ≤ (2 : ℝ) ^ (η * (j : ℝ)) * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
              calc (2 : ℝ) ^ η ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 2 := Real.rpow_one 2
            _ = 2 * (2 : ℝ) ^ (η * (j : ℝ)) := mul_comm _ _
        have hm_ma : (m : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-α * (j : ℝ)) := by
          calc
            (m : ℝ) ^ (-α) ≤ ((2 : ℝ) ^ (j : ℝ)) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) _) hm_r1 (by linarith)
            _ = (2 : ℝ) ^ (-α * (j : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
        calc
          |W m ω| = |Y m (ω (coord m))| * |b m (tPt j kt)| * |ψ (2 * Real.pi * (m : ℝ) * xPt j kx)| := by
            simp only [W, abs_mul]
          _ ≤ (2 * (m : ℝ) ^ η) * (m : ℝ) ^ (-α) * 1 := by
            refine mul_le_mul (mul_le_mul (hY_bnd m hmpos _) (hb_bnd m hmpos _) (abs_nonneg _) (by positivity))
              (hψ_bnd _) (abs_nonneg _) (by positivity)
          _ ≤ (2 * (2 * (2 : ℝ) ^ (η * (j : ℝ)))) * (2 : ℝ) ^ (-α * (j : ℝ)) * 1 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hm_eta (by norm_num)) hm_ma
              (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)) (by norm_num)
          _ = Bj := by
            dsimp [Bj]
            rw [mul_one, show 2 * (2 * (2 : ℝ) ^ (η * (j : ℝ))) * (2 : ℝ) ^ (-α * (j : ℝ)) =
                4 * ((2 : ℝ) ^ (η * (j : ℝ)) * (2 : ℝ) ^ (-α * (j : ℝ))) by ring,
              ← Real.rpow_add (by norm_num)]
            congr 2; ring
      have hW_var : ∑ m ∈ s, ∫ ω, (W m ω) ^ 2 ∂noiseLaw θ ≤ Vj := by
        have hterm : ∀ m ∈ s, ∫ ω, (W m ω) ^ 2 ∂noiseLaw θ ≤ Vconst * (2 : ℝ) ^ (-2 * α * (j : ℝ)) := by
          intro m hm
          have hm1 : 2 ^ j ≤ m := hu1.trans (Finset.mem_Ico.mp hm).1
          have hmpos : 1 ≤ m := le_trans Nat.one_le_two_pow hm1
          have hm_r1 : (2 : ℝ) ^ (j : ℝ) ≤ (m : ℝ) := by
            rw [Real.rpow_natCast]; exact_mod_cast hm1
          have hm_ma : (m : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-α * (j : ℝ)) := by
            calc
              (m : ℝ) ^ (-α) ≤ ((2 : ℝ) ^ (j : ℝ)) ^ (-α) :=
                Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) _) hm_r1 (by linarith)
              _ = (2 : ℝ) ^ (-α * (j : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
          have hcoef : (b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)) ^ 2 ≤
              (2 : ℝ) ^ (-2 * α * (j : ℝ)) := by
            have hab : |b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)| ≤ (2 : ℝ) ^ (-α * (j : ℝ)) := by
              rw [abs_mul]
              calc
                |b m (tPt j kt)| * |ψ (2 * Real.pi * (m : ℝ) * xPt j kx)|
                  ≤ (m : ℝ) ^ (-α) * 1 := mul_le_mul (hb_bnd m hmpos _) (hψ_bnd _) (abs_nonneg _) (by positivity)
                _ ≤ (2 : ℝ) ^ (-α * (j : ℝ)) := by rw [mul_one]; exact hm_ma
            calc
              (b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)) ^ 2
                = |b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)| ^ 2 := (sq_abs _).symm
              _ ≤ ((2 : ℝ) ^ (-α * (j : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
              _ = (2 : ℝ) ^ (-2 * α * (j : ℝ)) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α * (j : ℝ))) 2, ← Real.rpow_mul (by norm_num)]
                congr 1; push_cast; ring
          have heq : ∫ ω, (W m ω) ^ 2 ∂noiseLaw θ =
              (∫ ω, (Y m (ω (coord m))) ^ 2 ∂noiseLaw θ) *
                (b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)) ^ 2 := by
            have h1 : ∀ ω, (W m ω) ^ 2 = (Y m (ω (coord m))) ^ 2 *
                (b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)) ^ 2 := fun ω => by dsimp [W]; ring
            simp_rw [h1, integral_mul_const]
          rw [heq, hmp_int m (fun y => (Y m y) ^ 2) ((hY_meas m).pow_const 2)]
          exact mul_le_mul (hY_var m) hcoef (sq_nonneg _) (le_of_lt hVconst)
        calc
          ∑ m ∈ s, ∫ ω, (W m ω) ^ 2 ∂noiseLaw θ
            ≤ ∑ _m ∈ s, (Vconst * (2 : ℝ) ^ (-2 * α * (j : ℝ))) := Finset.sum_le_sum hterm
          _ = (s.card : ℝ) * (Vconst * (2 : ℝ) ^ (-2 * α * (j : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (j : ℝ) * (Vconst * (2 : ℝ) ^ (-2 * α * (j : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : s.card ≤ 2 ^ j := by
              rw [Nat.card_Ico, show (u + 1) * 2 ^ r - u * 2 ^ r = 2 ^ r by
                rw [add_mul, one_mul, Nat.add_sub_cancel_left]]
              exact Nat.pow_le_pow_right (by norm_num) hrj
            rw [Real.rpow_natCast]; exact_mod_cast hcard
          _ = Vj := by
            dsimp [Vj]
            rw [show (2 : ℝ) ^ (j : ℝ) * (Vconst * (2 : ℝ) ^ (-2 * α * (j : ℝ))) =
                Vconst * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-2 * α * (j : ℝ))) by ring,
              ← Real.rpow_add (by norm_num)]
            congr 2; ring
      have hbern := @bernstein_abs_le _ _ _ hprob s W hW_ind hW_meas hW_mean Bj Vj (lam j) hBj hVj hlamj hW_bnd hW_var
      have hexp_le : -(1 / 2) * min (lam j / Bj) ((lam j) ^ 2 / (2 * Vj)) ≤
          -c2 * (2 : ℝ) ^ (c1 * (j : ℝ)) := by
        -- Compare Bernstein exponent with `-c2 * 2^(c1 * j)`
        have h1 : (1 / 4 : ℝ) * (2 : ℝ) ^ (c1 * (j : ℝ)) ≤ lam j / Bj := by
          dsimp [lam, Bj]
          rw [show (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) / (4 * (2 : ℝ) ^ ((η - α) * (j : ℝ))) =
              (1 / 4) * ((2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) * ((2 : ℝ) ^ ((η - α) * (j : ℝ)))⁻¹) by ring,
            ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
          have : c1 ≤ 1 / 2 - η + δ := min_le_left _ _
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have h2 : (1 / (2 * Vconst)) * (2 : ℝ) ^ (c1 * (j : ℝ)) ≤ (lam j) ^ 2 / (2 * Vj) := by
          dsimp [lam, Vj]
          have hsq : ((2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ))) ^ 2 = (2 : ℝ) ^ ((1 - 2 * α + 2 * δ) * (j : ℝ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
          rw [hsq, show (2 : ℝ) ^ ((1 - 2 * α + 2 * δ) * (j : ℝ)) / (2 * (Vconst * (2 : ℝ) ^ ((1 - 2 * α) * (j : ℝ)))) =
              (1 / (2 * Vconst)) * ((2 : ℝ) ^ ((1 - 2 * α + 2 * δ) * (j : ℝ)) *
                ((2 : ℝ) ^ ((1 - 2 * α) * (j : ℝ)))⁻¹) by ring,
            ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
          have : c1 ≤ 2 * δ := min_le_right _ _
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hmin : min (1 / 4) (1 / (2 * Vconst)) * (2 : ℝ) ^ (c1 * (j : ℝ)) ≤
            min (lam j / Bj) ((lam j) ^ 2 / (2 * Vj)) := by
          rw [min_mul_of_nonneg _ _ (Real.rpow_nonneg (by norm_num) _)]
          exact le_min (le_trans (min_le_left _ _) h1) (le_trans (min_le_right _ _) h2)
        dsimp [c2]
        linarith
      exact hbern.trans (by gcongr)
    -- Sum over the 4 finite index sets
    let term : ℝ≥0∞ := 2 * ENNReal.ofReal (Real.exp (-c2 * (2 : ℝ) ^ (c1 * (j : ℝ))))
    have hstep1 : noiseLaw θ (badGrid j) ≤
        ∑ r ∈ Finset.range (j + 1),
        ∑ u ∈ Finset.Ico (2 ^ (j - r)) (2 ^ (j + 1 - r)),
        ∑ _kt ∈ tGrid j,
        ∑ _kx ∈ xGrid j, term := by
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun kt hkt => ?_)
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun kx hkx => ?_)
      exact hsingle r hr u hu kt hkt kx hkx
    have hcard_sum : (∑ r ∈ Finset.range (j + 1),
        ∑ _u ∈ Finset.Ico (2 ^ (j - r)) (2 ^ (j + 1 - r)),
        ∑ _kt ∈ tGrid j,
        ∑ _kx ∈ xGrid j, (1 : ℕ)) ≤ 32 * R * 2 ^ (12 * j) := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico, Finset.card_range, tGrid, xGrid]
      have hru : ∑ r ∈ Finset.range (j + 1), (2 ^ (j + 1 - r) - 2 ^ (j - r)) *
          ((2 * R * L j + 1) * (L j + 1)) ≤
          (2 ^ (j + 1)) * ((2 * R * L j + 1) * (L j + 1)) := by
        rw [← Finset.sum_mul]
        refine Nat.mul_le_mul_right _ ?_
        have hsub : ∀ r ∈ Finset.range (j + 1), 2 ^ (j + 1 - r) - 2 ^ (j - r) = 2 ^ (j - r) := by
          intro r hr
          have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [show j + 1 - r = (j - r) + 1 by omega, pow_succ, mul_two, Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl hsub]
        have hgeom : ∑ r ∈ Finset.range (j + 1), 2 ^ (j - r) ≤ 2 ^ (j + 1) := by
          have hle : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), 2 ^ k = 2 ^ (n + 1) - 1 := by
            intro n; induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, ih, pow_succ (2 : ℕ) (n + 1)]
              have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
              omega
          have hrev : ∑ r ∈ Finset.range (j + 1), 2 ^ (j - r) = ∑ k ∈ Finset.range (j + 1), 2 ^ k := by
            rw [← Finset.sum_range_reflect (fun k => 2 ^ k) (j + 1)]
            exact Finset.sum_congr rfl fun r _ => rfl
          rw [hrev, hle j]
          exact Nat.sub_le _ _
        exact hgeom
      have h1 : 2 * R * L j + 1 ≤ 4 * R * L j := by
        have : 1 ≤ L j := Nat.one_le_two_pow
        nlinarith
      have h2 : L j + 1 ≤ 2 * L j := by
        have : 1 ≤ L j := Nat.one_le_two_pow
        omega
      have h3 : (2 * R * L j + 1) * (L j + 1) ≤ (4 * R * L j) * (2 * L j) := Nat.mul_le_mul h1 h2
      have h4 : 2 ^ (j + 1) * ((4 * R * L j) * (2 * L j)) = 16 * R * 2 ^ (11 * j) := by
        dsimp [L]
        have : 2 ^ (j + 1) * (2 ^ (5 * j) * 2 ^ (5 * j)) = 2 * 2 ^ (11 * j) := by
          rw [← pow_add, ← pow_add, show j + 1 + (5 * j + 5 * j) = 11 * j + 1 by omega, pow_succ, mul_comm]
        calc
          2 ^ (j + 1) * (4 * R * 2 ^ (5 * j) * (2 * 2 ^ (5 * j)))
            = 8 * R * (2 ^ (j + 1) * (2 ^ (5 * j) * 2 ^ (5 * j))) := by ring
          _ = 8 * R * (2 * 2 ^ (11 * j)) := by rw [this]
          _ = 16 * R * 2 ^ (11 * j) := by ring
      have h5 : 16 * R * 2 ^ (11 * j) ≤ 32 * R * 2 ^ (12 * j) := by
        have hpow : 2 ^ (11 * j) ≤ 2 ^ (12 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc
          16 * R * 2 ^ (11 * j) ≤ 16 * R * 2 ^ (12 * j) := Nat.mul_le_mul_left _ hpow
          _ ≤ 32 * R * 2 ^ (12 * j) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      exact hru.trans ((Nat.mul_le_mul_left _ h3).trans (h4 ▸ h5))
    have hsum_eq : (∑ r ∈ Finset.range (j + 1),
        ∑ _u ∈ Finset.Ico (2 ^ (j - r)) (2 ^ (j + 1 - r)),
        ∑ _kt ∈ tGrid j,
        ∑ _kx ∈ xGrid j, term) =
        ((∑ r ∈ Finset.range (j + 1),
          ∑ _u ∈ Finset.Ico (2 ^ (j - r)) (2 ^ (j + 1 - r)),
          ∑ _kt ∈ tGrid j,
          ∑ _kx ∈ xGrid j, (1 : ℕ)) : ℕ) * term := by
      simp only [Finset.sum_const, nsmul_eq_mul, smul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_sum]
      simp only [← Finset.sum_mul, ← mul_assoc]
    rw [hsum_eq] at hstep1
    calc
      noiseLaw θ (badGrid j)
        ≤ ((32 * R * 2 ^ (12 * j) : ℕ) : ℝ≥0∞) * term := by
          have hcast : ((∑ r ∈ Finset.range (j + 1),
              ∑ _u ∈ Finset.Ico (2 ^ (j - r)) (2 ^ (j + 1 - r)),
              ∑ _kt ∈ tGrid j,
              ∑ _kx ∈ xGrid j, (1 : ℕ) : ℕ) : ℝ≥0∞) ≤ ((32 * R * 2 ^ (12 * j) : ℕ) : ℝ≥0∞) :=
            Nat.cast_le.mpr hcard_sum
          exact hstep1.trans (by gcongr)
      _ = ENNReal.ofReal (64 * (R : ℝ) * (2 : ℝ) ^ (12 * j) * Real.exp (-c2 * (2 : ℝ) ^ (c1 * (j : ℝ)))) := by
        dsimp [term]
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring
  -- Borel-Cantelli
  have htsum_ne_top : (∑' j : ℕ, noiseLaw θ (badGrid j)) ≠ ⊤ := by
    obtain ⟨C, hC0, hC⟩ := two_pow_exp_bound hc1 hc2
    have hle : ∀ j : ℕ, noiseLaw θ (badGrid j) ≤ ENNReal.ofReal (64 * (R : ℝ) * C * (1 / 2 : ℝ) ^ j) := by
      intro j
      refine (hbad_meas j).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := mul_le_mul_of_nonneg_left (hC j) (by positivity : 0 ≤ 64 * (R : ℝ))
      linarith
    have hgeom : Summable (fun j : ℕ => 64 * (R : ℝ) * C * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hfin : (∑' j : ℕ, ENNReal.ofReal (64 * (R : ℝ) * C * (1 / 2 : ℝ) ^ j)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum hle)
  -- Deterministic grid-to-continuum interpolation
  have hgrid_err_small : ∀ᶠ j : ℕ in Filter.atTop,
      4 * (1 + 4 * Real.pi) * (2 : ℝ) ^ (-(2 : ℝ) * (j : ℝ)) ≤ lam j := by
    have hexp_pos : 0 < 5 / 2 - α + δ := by linarith
    obtain ⟨J0, hJ0⟩ := exists_nat_gt (4 * (1 + 4 * Real.pi))
    refine Filter.eventually_atTop.mpr ⟨J0, fun j hj => ?_⟩
    have h1 : 4 * (1 + 4 * Real.pi) ≤ (2 : ℝ) ^ ((5 / 2 - α + δ) * (j : ℝ)) := by
      have hjr : (J0 : ℝ) ≤ j := Nat.cast_le.mpr hj
      have h2j : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
      have hpow : (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ ((5 / 2 - α + δ) * (j : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      rw [Real.rpow_natCast] at hpow
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(2 : ℝ) * (j : ℝ)))
    have hprod : (2 : ℝ) ^ ((5 / 2 - α + δ) * (j : ℝ)) * (2 : ℝ) ^ (-(2 : ℝ) * (j : ℝ)) = lam j := by
      dsimp [lam]; rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    linarith
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  filter_upwards [hω, hgrid_err_small] with j hj_good hj_err
  intro r hrj u hu1 hu2 t ht x
  -- Shift x into [0, 1) using 1-periodicity of ψ(2π m ·)
  let x' : ℝ := Int.fract x
  have hx'0 : 0 ≤ x' := Int.fract_nonneg x
  have hx'1 : x' < 1 := Int.fract_lt_one x
  have hper_m : ∀ m : ℕ, ψ (2 * Real.pi * (m : ℝ) * x) = ψ (2 * Real.pi * (m : ℝ) * x') := by
    intro m
    have hper_z : ∀ (k : ℤ) (v : ℝ), ψ (v + (k : ℝ) * (2 * Real.pi)) = ψ v := by
      intro k
      induction k using Int.induction_on with
      | zero => intro v; simp
      | succ n ih =>
        intro v
        rw [show ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) + 2 * Real.pi by push_cast; ring,
          ← add_assoc, hψ_per]
        exact ih v
      | pred n ih =>
        intro v
        have h1 : ψ (v + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi) =
            ψ (v + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi)) := hψ_per _
        rw [← h1]
        have h2 : v + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            v + ((-n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [h2]; exact ih v
    have hxf : x = x' + (Int.floor x : ℝ) := by
      dsimp [x']; linarith [Int.fract_add_floor x]
    have heq : 2 * Real.pi * (m : ℝ) * x =
        2 * Real.pi * (m : ℝ) * x' + (((m : ℤ) * Int.floor x : ℤ) : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [hxf]
      push_cast; ring
    rw [heq, hper_z]
  -- Pick nearest grid point (kt, kx)
  let kt : ℕ := Nat.floor ((t + (R : ℝ)) * (L j : ℝ))
  let kx : ℕ := Nat.floor (x' * (L j : ℝ))
  have hLj_pos : (0 : ℝ) < (L j : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hkt_mem : kt ∈ tGrid j := by
    rw [Finset.mem_range]
    have h1 : (t + (R : ℝ)) * (L j : ℝ) ≤ (2 * R * L j : ℕ) := by
      have : t + (R : ℝ) ≤ 2 * (R : ℝ) := by linarith [ht.2]
      push_cast; nlinarith
    have h2 : kt ≤ 2 * R * L j := Nat.floor_le_of_le h1
    omega
  have hkx_mem : kx ∈ xGrid j := by
    rw [Finset.mem_range]
    have h1 : x' * (L j : ℝ) ≤ (L j : ℕ) := by nlinarith
    have h2 : kx ≤ L j := Nat.floor_le_of_le h1
    omega
  have ht_dist : |t - tPt j kt| ≤ 1 / (L j : ℝ) := by
    have hnn : 0 ≤ (t + (R : ℝ)) * (L j : ℝ) := mul_nonneg (by linarith [ht.1]) (le_of_lt hLj_pos)
    have hlo : (kt : ℝ) ≤ (t + (R : ℝ)) * (L j : ℝ) := Nat.floor_le hnn
    have hhi : (t + (R : ℝ)) * (L j : ℝ) < (kt : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo' : (kt : ℝ) / (L j : ℝ) ≤ t + (R : ℝ) := (div_le_iff₀ hLj_pos).mpr hlo
    have hhi' : t + (R : ℝ) < (kt : ℝ) / (L j : ℝ) + 1 / (L j : ℝ) := by
      rw [← add_div]; exact (lt_div_iff₀ hLj_pos).mpr hhi
    rw [abs_le]; dsimp [tPt]; constructor <;> linarith
  have hx_dist : |x' - xPt j kx| ≤ 1 / (L j : ℝ) := by
    have hnn : 0 ≤ x' * (L j : ℝ) := mul_nonneg hx'0 (le_of_lt hLj_pos)
    have hlo : (kx : ℝ) ≤ x' * (L j : ℝ) := Nat.floor_le hnn
    have hhi : x' * (L j : ℝ) < (kx : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo' : (kx : ℝ) / (L j : ℝ) ≤ x' := (div_le_iff₀ hLj_pos).mpr hlo
    have hhi' : x' < (kx : ℝ) / (L j : ℝ) + 1 / (L j : ℝ) := by
      rw [← add_div]; exact (lt_div_iff₀ hLj_pos).mpr hhi
    rw [abs_le]; dsimp [xPt]; constructor <;> linarith
  -- Extract grid bound from `ω ∉ badGrid j`
  have hu_mem : u ∈ Finset.Ico (2 ^ (j - r)) (2 ^ (j + 1 - r)) := by
    rw [Finset.mem_Ico]
    have hpow1 : 2 ^ (j - r) * 2 ^ r = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hrj]
    have hpow2 : 2 ^ (j + 1 - r) * 2 ^ r = 2 ^ (j + 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h2r : 0 < 2 ^ r := Nat.two_pow_pos r
    constructor
    · exact Nat.le_of_mul_le_mul_right (hpow1.trans_le hu1) h2r
    · have : (u + 1) * 2 ^ r ≤ 2 ^ (j + 1 - r) * 2 ^ r := hu2.trans_eq hpow2.symm
      have := Nat.le_of_mul_le_mul_right this h2r
      omega
  have hgrid_val : |∑ m ∈ Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r),
      Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)| ≤ lam j := by
    by_contra! hgt
    apply hj_good
    simp only [badGrid, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨r, Finset.mem_range.mpr (by omega), u, hu_mem, kt, hkt_mem, kx, hkx_mem, le_of_lt hgt⟩
  -- Bound the Lipschitz difference between (t, x') and (tPt j kt, xPt j kx)
  let s := Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r)
  have hdiff : |(∑ m ∈ s, Y m (ω (coord m)) * b m t * ψ (2 * Real.pi * (m : ℝ) * x')) -
      (∑ m ∈ s, Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx))| ≤
      4 * (1 + 4 * Real.pi) * (2 : ℝ) ^ (-(2 : ℝ) * (j : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m ∈ s,
        |Y m (ω (coord m)) * b m t * ψ (2 * Real.pi * (m : ℝ) * x') -
         Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)| ≤
        4 * (1 + 4 * Real.pi) * (2 : ℝ) ^ (-(3 : ℝ) * (j : ℝ)) := by
      intro m hm
      have hm1 : 2 ^ j ≤ m := hu1.trans (Finset.mem_Ico.mp hm).1
      have hm2 : m < 2 ^ (j + 1) := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hu2
      have hmpos : 1 ≤ m := le_trans Nat.one_le_two_pow hm1
      have hm_r1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
      have hm_r2 : (m : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
        have : m ≤ 2 ^ (j + 1) := le_of_lt hm2
        rw [pow_succ, mul_comm] at this
        exact_mod_cast this
      have hY_le : |Y m (ω (coord m))| ≤ 4 * (2 : ℝ) ^ j := by
        calc
          |Y m (ω (coord m))| ≤ 2 * (m : ℝ) ^ η := hY_bnd m hmpos _
          _ ≤ 2 * (m : ℝ) ^ (1 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hm_r1 (by linarith)) (by norm_num)
          _ = 2 * (m : ℝ) := by rw [Real.rpow_one]
          _ ≤ 4 * (2 : ℝ) ^ j := by linarith
      have hb_le1 : |b m (tPt j kt)| ≤ 1 :=
        (hb_bnd m hmpos _).trans (Real.rpow_le_one_of_one_le_of_nonpos hm_r1 (by linarith))
      have hblip1 : |b m t - b m (tPt j kt)| ≤ 1 / (L j : ℝ) := by
        calc
          |b m t - b m (tPt j kt)| ≤ (m : ℝ) ^ (β - α) * |t - tPt j kt| := hb_lip m hmpos _ _
          _ ≤ 1 * (1 / (L j : ℝ)) := mul_le_mul
            (Real.rpow_le_one_of_one_le_of_nonpos hm_r1 (by linarith)) ht_dist (abs_nonneg _) (by norm_num)
          _ = 1 / (L j : ℝ) := one_mul _
      have hψlip : |ψ (2 * Real.pi * (m : ℝ) * x') - ψ (2 * Real.pi * (m : ℝ) * xPt j kx)| ≤
          4 * Real.pi * (2 : ℝ) ^ j / (L j : ℝ) := by
        calc
          |ψ (2 * Real.pi * (m : ℝ) * x') - ψ (2 * Real.pi * (m : ℝ) * xPt j kx)|
            ≤ |2 * Real.pi * (m : ℝ) * x' - 2 * Real.pi * (m : ℝ) * xPt j kx| := hψ_lip _ _
          _ = 2 * Real.pi * (m : ℝ) * |x' - xPt j kx| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ 2 * Real.pi * (2 * (2 : ℝ) ^ j) * (1 / (L j : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_r2 (by positivity)) hx_dist (abs_nonneg _) (by positivity)
          _ = 4 * Real.pi * (2 : ℝ) ^ j / (L j : ℝ) := by ring
      have hsplit_term :
          Y m (ω (coord m)) * b m t * ψ (2 * Real.pi * (m : ℝ) * x') -
          Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx) =
          Y m (ω (coord m)) * ((b m t - b m (tPt j kt)) * ψ (2 * Real.pi * (m : ℝ) * x') +
            b m (tPt j kt) * (ψ (2 * Real.pi * (m : ℝ) * x') - ψ (2 * Real.pi * (m : ℝ) * xPt j kx))) := by
        ring
      rw [hsplit_term, abs_mul]
      have hinner : |(b m t - b m (tPt j kt)) * ψ (2 * Real.pi * (m : ℝ) * x') +
          b m (tPt j kt) * (ψ (2 * Real.pi * (m : ℝ) * x') - ψ (2 * Real.pi * (m : ℝ) * xPt j kx))| ≤
          (1 + 4 * Real.pi) * (2 : ℝ) ^ j / (L j : ℝ) := by
        calc
          _ ≤ |(b m t - b m (tPt j kt)) * ψ (2 * Real.pi * (m : ℝ) * x')| +
              |b m (tPt j kt) * (ψ (2 * Real.pi * (m : ℝ) * x') - ψ (2 * Real.pi * (m : ℝ) * xPt j kx))| :=
            abs_add_le _ _
          _ = |b m t - b m (tPt j kt)| * |ψ (2 * Real.pi * (m : ℝ) * x')| +
              |b m (tPt j kt)| * |ψ (2 * Real.pi * (m : ℝ) * x') - ψ (2 * Real.pi * (m : ℝ) * xPt j kx)| := by
            rw [abs_mul, abs_mul]
          _ ≤ (1 / (L j : ℝ)) * 1 + 1 * (4 * Real.pi * (2 : ℝ) ^ j / (L j : ℝ)) :=
            add_le_add (mul_le_mul hblip1 (hψ_bnd _) (abs_nonneg _) (by positivity))
              (mul_le_mul hb_le1 hψlip (abs_nonneg _) (by norm_num))
          _ ≤ (1 * (2 : ℝ) ^ j / (L j : ℝ)) + (4 * Real.pi * (2 : ℝ) ^ j / (L j : ℝ)) := by
            have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            have hdiv : 1 / (L j : ℝ) ≤ (2 : ℝ) ^ j / (L j : ℝ) :=
              div_le_div_of_nonneg_right h12 (le_of_lt hLj_pos)
            rw [mul_one, one_mul, one_mul]
            linarith
          _ = (1 + 4 * Real.pi) * (2 : ℝ) ^ j / (L j : ℝ) := by ring
      have hLj_eq : (L j : ℝ) = (2 : ℝ) ^ ((5 : ℝ) * (j : ℝ)) := by
        dsimp [L]; push_cast; rw [← Real.rpow_natCast (2 : ℝ) (5 * j)]; push_cast; rfl
      calc
        |Y m (ω (coord m))| * _
          ≤ (4 * (2 : ℝ) ^ j) * ((1 + 4 * Real.pi) * (2 : ℝ) ^ j / (L j : ℝ)) :=
            mul_le_mul hY_le hinner (abs_nonneg _) (by positivity)
        _ = 4 * (1 + 4 * Real.pi) * (2 : ℝ) ^ (-(3 : ℝ) * (j : ℝ)) := by
          rw [hLj_eq, ← Real.rpow_natCast (2 : ℝ) j]
          have hpow : (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (j : ℝ) / (2 : ℝ) ^ ((5 : ℝ) * (j : ℝ))) =
              (2 : ℝ) ^ (-(3 : ℝ) * (j : ℝ)) := by
            rw [div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add (by norm_num),
              ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
          calc
            4 * (2 : ℝ) ^ (j : ℝ) * ((1 + 4 * Real.pi) * (2 : ℝ) ^ (j : ℝ) / (2 : ℝ) ^ ((5 : ℝ) * (j : ℝ)))
              = 4 * (1 + 4 * Real.pi) * ((2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (j : ℝ) / (2 : ℝ) ^ ((5 : ℝ) * (j : ℝ)))) := by ring
            _ = 4 * (1 + 4 * Real.pi) * (2 : ℝ) ^ (-(3 : ℝ) * (j : ℝ)) := by rw [hpow]
    calc
      ∑ m ∈ s, |Y m (ω (coord m)) * b m t * ψ (2 * Real.pi * (m : ℝ) * x') -
         Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)|
        ≤ ∑ _m ∈ s, (4 * (1 + 4 * Real.pi) * (2 : ℝ) ^ (-(3 : ℝ) * (j : ℝ))) := Finset.sum_le_sum hterm
      _ = (s.card : ℝ) * (4 * (1 + 4 * Real.pi) * (2 : ℝ) ^ (-(3 : ℝ) * (j : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (j : ℝ) * (4 * (1 + 4 * Real.pi) * (2 : ℝ) ^ (-(3 : ℝ) * (j : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : s.card ≤ 2 ^ j := by
          rw [Nat.card_Ico, show (u + 1) * 2 ^ r - u * 2 ^ r = 2 ^ r by
            rw [add_mul, one_mul, Nat.add_sub_cancel_left]]
          exact Nat.pow_le_pow_right (by norm_num) hrj
        rw [Real.rpow_natCast]; exact_mod_cast hcard
      _ = 4 * (1 + 4 * Real.pi) * (2 : ℝ) ^ (-(2 : ℝ) * (j : ℝ)) := by
        rw [show (2 : ℝ) ^ (j : ℝ) * (4 * (1 + 4 * Real.pi) * (2 : ℝ) ^ (-(3 : ℝ) * (j : ℝ))) =
            4 * (1 + 4 * Real.pi) * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) * (j : ℝ))) by ring,
          ← Real.rpow_add (by norm_num)]
        congr 2; ring
  have hsum_eq : ∑ m ∈ s, Y m (ω (coord m)) * b m t * ψ (2 * Real.pi * (m : ℝ) * x) =
      ∑ m ∈ s, Y m (ω (coord m)) * b m t * ψ (2 * Real.pi * (m : ℝ) * x') :=
    Finset.sum_congr rfl fun m _ => by rw [hper_m m]
  rw [hsum_eq]
  have htri : |∑ m ∈ s, Y m (ω (coord m)) * b m t * ψ (2 * Real.pi * (m : ℝ) * x')| ≤
      |∑ m ∈ s, Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)| +
      |(∑ m ∈ s, Y m (ω (coord m)) * b m t * ψ (2 * Real.pi * (m : ℝ) * x')) -
       (∑ m ∈ s, Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx))| := by
    have := abs_add_le
      (∑ m ∈ s, Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx))
      ((∑ m ∈ s, Y m (ω (coord m)) * b m t * ψ (2 * Real.pi * (m : ℝ) * x')) -
       (∑ m ∈ s, Y m (ω (coord m)) * b m (tPt j kt) * ψ (2 * Real.pi * (m : ℝ) * xPt j kx)))
    simpa only [add_sub_cancel] using this
  have hlam_eq : lam j = (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) := rfl
  linarith

/-! ## Part 6: Single real coordinate series C^γ Cauchy convergence -/

private lemma single_series_cauchy (θ : Measure ℝ) [IsProbabilityMeasure θ]
    (hθ : centeredFiniteVariance θ) {β α γ : ℝ}
    (hβ0 : 0 < β) (_hβ1 : β < 1 / 2) (_hα0 : 1 / 2 < α) (hα1 : α < 1 - β)
    (hγ0 : 0 < γ) (hγα : γ < α - 1 / 2)
    (coord : ℕ → Fin 2 × ℤ) (hinj : Function.Injective coord)
    (a : ℕ → ℝ → ℝ)
    (ha_bnd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, |a m t| ≤ (m : ℝ) ^ (-α))
    (ha_lip : ∀ m : ℕ, 1 ≤ m → ∀ t t' : ℝ, |a m t - a m t'| ≤ (m : ℝ) ^ (β - α) * |t - t'|)
    (φ φ' : ℝ → ℝ)
    (hφ_deriv : ∀ u, HasDerivAt φ (φ' u) u)
    (hφ_bnd : ∀ u, |φ u| ≤ 1) (hφ_lip : ∀ u v, |φ u - φ v| ≤ |u - v|)
    (hφ_per : ∀ u, φ (u + 2 * Real.pi) = φ u)
    (hφ'_bnd : ∀ u, |φ' u| ≤ 1) (hφ'_lip : ∀ u v, |φ' u - φ' v| ≤ |u - v|)
    (hφ'_per : ∀ u, φ' (u + 2 * Real.pi) = φ' u) :
    ∀ᵐ ω ∂noiseLaw θ,
      ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N, K ≤ M →
        ∀ t ∈ Set.Icc (-R) R, ∀ x y : ℝ,
          let d : ℝ → ℝ := fun z =>
            ∑ m ∈ Finset.Ioc K M, ω (coord m) * a m t * φ (2 * Real.pi * (m : ℝ) * z)
          |d x| ≤ ε ∧ |d x - d y| ≤ ε * |x - y| ^ γ := by
  have hα_lt1 : α < 1 := by linarith
  have hβα : β < α := by linarith
  have hγ_lt1 : γ < 1 := by linarith
  let η : ℝ := (1 + γ - α + 1 / 2) / 2
  have h1ga : 1 + γ - α < η := by dsimp [η]; linarith
  have hη_lt : η < 1 / 2 := by dsimp [η]; linarith
  have hη0 : 0 < η := by dsimp [η]; linarith
  let δ : ℝ := (α - 1 / 2 - γ) / 4
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  let b1 : ℕ → ℝ → ℝ := fun m t =>
    if m = 0 then 0 else ((m : ℝ) / (2 : ℝ) ^ (Nat.log 2 m + 1)) * a m t
  have hb1_bnd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, |b1 m t| ≤ (m : ℝ) ^ (-α) := by
    intro m hm t
    have hm0 : m ≠ 0 := by omega
    simp only [b1, hm0, ↓reduceIte, abs_mul]
    have hlt : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 m + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m).le
    have hfrac : |(m : ℝ) / (2 : ℝ) ^ (Nat.log 2 m + 1)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr hlt
    calc
      |(m : ℝ) / (2 : ℝ) ^ (Nat.log 2 m + 1)| * |a m t| ≤ 1 * (m : ℝ) ^ (-α) :=
        mul_le_mul hfrac (ha_bnd m hm t) (abs_nonneg _) (by norm_num)
      _ = (m : ℝ) ^ (-α) := one_mul _
  have hb1_lip : ∀ m : ℕ, 1 ≤ m → ∀ t t' : ℝ, |b1 m t - b1 m t'| ≤ (m : ℝ) ^ (β - α) * |t - t'| := by
    intro m hm t t'
    have hm0 : m ≠ 0 := by omega
    simp only [b1, hm0, ↓reduceIte, ← mul_sub, abs_mul]
    have hlt : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 m + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m).le
    have hfrac : |(m : ℝ) / (2 : ℝ) ^ (Nat.log 2 m + 1)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr hlt
    calc
      |(m : ℝ) / (2 : ℝ) ^ (Nat.log 2 m + 1)| * |a m t - a m t'|
        ≤ 1 * ((m : ℝ) ^ (β - α) * |t - t'|) :=
          mul_le_mul hfrac (ha_lip m hm t t') (abs_nonneg _) (by norm_num)
      _ = (m : ℝ) ^ (β - α) * |t - t'| := one_mul _
  have hae_Z := ae_Z_summable θ hθ hγ0 hα_lt1 h1ga hη_lt coord
  have hae_F : ∀ᵐ ω ∂noiseLaw θ, ∀ Rn : ℕ,
      ∀ᶠ j : ℕ in Filter.atTop,
        ∀ r ≤ j, ∀ u : ℕ, 2 ^ j ≤ u * 2 ^ r → (u + 1) * 2 ^ r ≤ 2 ^ (j + 1) →
          ∀ t ∈ Set.Icc (-((Rn + 1 : ℕ) : ℝ)) ((Rn + 1 : ℕ) : ℝ), ∀ x : ℝ,
            |∑ m ∈ Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r),
                (truncVal η m (ω (coord m)) - ∫ y, truncVal η m y ∂θ) *
                  a m t * φ (2 * Real.pi * (m : ℝ) * x)| ≤
              2 * (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) :=
    ae_all_iff.mpr fun Rn =>
      ae_dyadic_grid_bound θ hθ hβ0 hα_lt1 hβα hη0 hη_lt hδ0 coord hinj a ha_bnd ha_lip
        φ hφ_bnd hφ_lip hφ_per (Rn + 1) (by omega)
  have hae_G : ∀ᵐ ω ∂noiseLaw θ, ∀ Rn : ℕ,
      ∀ᶠ j : ℕ in Filter.atTop,
        ∀ r ≤ j, ∀ u : ℕ, 2 ^ j ≤ u * 2 ^ r → (u + 1) * 2 ^ r ≤ 2 ^ (j + 1) →
          ∀ t ∈ Set.Icc (-((Rn + 1 : ℕ) : ℝ)) ((Rn + 1 : ℕ) : ℝ), ∀ x : ℝ,
            |∑ m ∈ Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r),
                (truncVal η m (ω (coord m)) - ∫ y, truncVal η m y ∂θ) *
                  b1 m t * φ' (2 * Real.pi * (m : ℝ) * x)| ≤
              2 * (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) :=
    ae_all_iff.mpr fun Rn =>
      ae_dyadic_grid_bound θ hθ hβ0 hα_lt1 hβα hη0 hη_lt hδ0 coord hinj b1 hb1_bnd hb1_lip
        φ' hφ'_bnd hφ'_lip hφ'_per (Rn + 1) (by omega)
  filter_upwards [hae_Z, hae_F, hae_G] with ω hZ hF hG
  intro R ε hR hε
  let Rn : ℕ := Nat.ceil R
  have hR_le : R ≤ (Rn + 1 : ℕ) := by
    have := Nat.le_ceil R; push_cast; linarith
  obtain ⟨J1, hJ1⟩ := Filter.eventually_atTop.mp (hF Rn)
  obtain ⟨J2, hJ2⟩ := Filter.eventually_atTop.mp (hG Rn)
  -- Summability of geometric dyadic bounds
  let Bdyad : ℕ → ℝ := fun j => 2 * ((j : ℝ) + 1) * (8 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)))
  have hBdyad_sum : Summable Bdyad := by
    have hq : (2 : ℝ) ^ (-(2 * δ)) < 1 := by
      have : (2 : ℝ) ^ (-(2 * δ)) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    have hbase : Summable (fun j : ℕ => ((2 : ℝ) ^ (-(2 * δ))) ^ j) :=
      summable_geometric_of_lt_one (by positivity) hq
    obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ((j : ℝ) + 1) ≤ C * (2 : ℝ) ^ (δ * (j : ℝ)) := by
      refine ⟨1 + (1 / δ) / Real.log 2, by positivity, fun j => ?_⟩
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hexp : 1 + δ * (j : ℝ) * Real.log 2 ≤ Real.exp (δ * (j : ℝ) * Real.log 2) := by
        linarith [Real.add_one_le_exp (δ * (j : ℝ) * Real.log 2)]
      have hpow : (2 : ℝ) ^ (δ * (j : ℝ)) = Real.exp (δ * (j : ℝ) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
      rw [hpow]
      have h1 : (j : ℝ) ≤ ((1 / δ) / Real.log 2) * (δ * (j : ℝ) * Real.log 2) := by
        field_simp; linarith
      have h2 : 1 ≤ Real.exp (δ * (j : ℝ) * Real.log 2) := by
        have : 0 ≤ δ * (j : ℝ) * Real.log 2 := by positivity
        exact Real.one_le_exp this
      have h3 : ((1 / δ) / Real.log 2) * (δ * (j : ℝ) * Real.log 2) ≤
          ((1 / δ) / Real.log 2) * Real.exp (δ * (j : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    refine Summable.of_nonneg_of_le (fun j => by dsimp [Bdyad]; positivity) (fun j => ?_)
      (hbase.mul_left (16 * Real.pi * C))
    dsimp [Bdyad]
    have hpow1 : ((2 : ℝ) ^ (-(2 * δ))) ^ j = (2 : ℝ) ^ (-(2 * δ) * (j : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hpow1]
    have hmul := mul_le_mul_of_nonneg_right (hC j)
      (by positivity : 0 ≤ 16 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)))
    have hpow2 : (2 : ℝ) ^ (δ * (j : ℝ)) * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)) =
        (2 : ℝ) ^ (-(2 * δ) * (j : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    calc
      2 * ((j : ℝ) + 1) * (8 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)))
        = ((j : ℝ) + 1) * (16 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ))) := by ring
      _ ≤ C * (2 : ℝ) ^ (δ * (j : ℝ)) * (16 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ))) := hmul
      _ = 16 * Real.pi * C * ((2 : ℝ) ^ (δ * (j : ℝ)) * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ))) := by ring
      _ = 16 * Real.pi * C * (2 : ℝ) ^ (-(2 * δ) * (j : ℝ)) := by rw [hpow2]
  -- Choose tail cutoffs for both Bdyad and Z
  have hBtail := (summable_iff_vanishing_norm.mp hBdyad_sum) (ε / 2) (by linarith)
  obtain ⟨sB, hsB⟩ := hBtail
  let J0 : ℕ := max (max J1 J2) (sB.sup id + 1)
  have hZtail := (summable_iff_vanishing_norm.mp hZ) (ε / (4 * Real.pi)) (by positivity)
  obtain ⟨sZ, hsZ⟩ := hZtail
  let N : ℕ := max (2 ^ J0) (sZ.sup id + 1)
  refine ⟨N, fun M hMN K hKN hKM t ht x y => ?_⟩
  have htR : t ∈ Set.Icc (-((Rn + 1 : ℕ) : ℝ)) ((Rn + 1 : ℕ) : ℝ) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let Yf : ℕ → ℝ := fun m => truncVal η m (ω (coord m)) - ∫ z, truncVal η m z ∂θ
  let Zf : ℕ → ℝ := fun m => tailVal η m (ω (coord m)) + ∫ z, truncVal η m z ∂θ
  have hYZ : ∀ m, ω (coord m) = Yf m + Zf m := fun m => by
    dsimp [Yf, Zf]; linarith [trunc_add_tail η m (ω (coord m))]
  -- Split d into Y-part and Z-part
  let dY : ℝ → ℝ := fun z => ∑ m ∈ Finset.Ioc K M, Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * z)
  let dZ : ℝ → ℝ := fun z => ∑ m ∈ Finset.Ioc K M, Zf m * a m t * φ (2 * Real.pi * (m : ℝ) * z)
  have hd_eq : ∀ z, (∑ m ∈ Finset.Ioc K M, ω (coord m) * a m t * φ (2 * Real.pi * (m : ℝ) * z)) =
      dY z + dZ z := by
    intro z
    dsimp [dY, dZ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hYZ m]; ring
  -- Bound Z-part (both sup norm and C^γ seminorm)
  have hZ_sum_le : ∑ m ∈ Finset.Ioc K M, (m : ℝ) ^ (γ - α) * |Zf m| ≤ ε / (4 * Real.pi) := by
    have hdisj : Disjoint (Finset.Ioc K M) sZ := by
      rw [Finset.disjoint_left]
      intro m hm hms
      have h1 : K < m := (Finset.mem_Ioc.mp hm).1
      have h2 : m ≤ sZ.sup id := Finset.le_sup (f := id) hms
      have h3 : sZ.sup id + 1 ≤ N := le_max_right _ _
      omega
    have hnorm := hsZ (Finset.Ioc K M) hdisj
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun m _ => by split_ifs <;> positivity)] at hnorm
    have heq : ∑ m ∈ Finset.Ioc K M, (m : ℝ) ^ (γ - α) * |Zf m| =
        ∑ m ∈ Finset.Ioc K M, if m = 0 then (0 : ℝ) else (m : ℝ) ^ (γ - α) * |Zf m| := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm).1; omega
      simp [hm0]
    rw [heq]; exact le_of_lt hnorm
  have hdZ_sup : |dZ x| ≤ ε / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ m ∈ Finset.Ioc K M, |Zf m * a m t * φ (2 * Real.pi * (m : ℝ) * x)| ≤
        ∑ m ∈ Finset.Ioc K M, (m : ℝ) ^ (γ - α) * |Zf m| := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hma : (m : ℝ) ^ (-α) ≤ (m : ℝ) ^ (γ - α) :=
        Real.rpow_le_rpow_of_exponent_le hmr (by linarith)
      rw [abs_mul, abs_mul]
      calc
        |Zf m| * |a m t| * |φ (2 * Real.pi * (m : ℝ) * x)|
          ≤ |Zf m| * (m : ℝ) ^ (-α) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (ha_bnd m hm1 t) (abs_nonneg _))
              (hφ_bnd _) (abs_nonneg _) (by positivity)
        _ ≤ (m : ℝ) ^ (γ - α) * |Zf m| := by
            rw [mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right hma (abs_nonneg _)
    have hpi : ε / (4 * Real.pi) ≤ ε / 2 := by
      have : 2 ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
      exact div_le_div_of_nonneg_left (le_of_lt hε) (by norm_num) this
    exact (hle.trans hZ_sum_le).trans hpi
  have hdZ_hol : |dZ x - dZ y| ≤ (ε / 2) * |x - y| ^ γ := by
    dsimp [dZ]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ m ∈ Finset.Ioc K M,
          |Zf m * a m t * φ (2 * Real.pi * (m : ℝ) * x) -
           Zf m * a m t * φ (2 * Real.pi * (m : ℝ) * y)| ≤
        (2 * Real.pi * |x - y| ^ γ) * ∑ m ∈ Finset.Ioc K M, (m : ℝ) ^ (γ - α) * |Zf m| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hφ_diff : |φ (2 * Real.pi * (m : ℝ) * x) - φ (2 * Real.pi * (m : ℝ) * y)| ≤
          2 * Real.pi * (m : ℝ) ^ γ * |x - y| ^ γ := by
        have h1 : |φ (2 * Real.pi * (m : ℝ) * x) - φ (2 * Real.pi * (m : ℝ) * y)| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [hφ_bnd (2 * Real.pi * (m : ℝ) * x), hφ_bnd (2 * Real.pi * (m : ℝ) * y)])
        have h2 : |φ (2 * Real.pi * (m : ℝ) * x) - φ (2 * Real.pi * (m : ℝ) * y)| ≤
            2 * Real.pi * (m : ℝ) * |x - y| := by
          calc
            _ ≤ |2 * Real.pi * (m : ℝ) * x - 2 * Real.pi * (m : ℝ) * y| := hφ_lip _ _
            _ = 2 * Real.pi * (m : ℝ) * |x - y| := by rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        have h3 := min_rpow_le (abs_nonneg _) hγ0 hγ_lt1 h1 h2
        rw [Real.mul_rpow (by positivity) (abs_nonneg _), Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at h3
        have hconst : (2 : ℝ) ^ (1 - γ) * (2 * Real.pi) ^ γ ≤ 2 * Real.pi := by
          have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
          calc
            (2 : ℝ) ^ (1 - γ) * (2 * Real.pi) ^ γ
              ≤ (2 * Real.pi) ^ (1 - γ) * (2 * Real.pi) ^ γ :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) h2pi (by linarith)) (by positivity)
            _ = (2 * Real.pi) ^ ((1 - γ) + γ) := (Real.rpow_add (by positivity) _ _).symm
            _ = 2 * Real.pi := by rw [sub_add_cancel, Real.rpow_one]
        calc
          _ ≤ (2 : ℝ) ^ (1 - γ) * (2 * Real.pi) ^ γ * ((m : ℝ) ^ γ * |x - y| ^ γ) := by linarith
          _ ≤ (2 * Real.pi) * ((m : ℝ) ^ γ * |x - y| ^ γ) :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = 2 * Real.pi * (m : ℝ) ^ γ * |x - y| ^ γ := by ring
      rw [← mul_sub, abs_mul, abs_mul]
      calc
        |Zf m| * |a m t| * |φ (2 * Real.pi * (m : ℝ) * x) - φ (2 * Real.pi * (m : ℝ) * y)|
          ≤ |Zf m| * (m : ℝ) ^ (-α) * (2 * Real.pi * (m : ℝ) ^ γ * |x - y| ^ γ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (ha_bnd m hm1 t) (abs_nonneg _))
              hφ_diff (abs_nonneg _) (by positivity)
        _ = 2 * Real.pi * |x - y| ^ γ * (((m : ℝ) ^ (-α) * (m : ℝ) ^ γ) * |Zf m|) := by ring
        _ = 2 * Real.pi * |x - y| ^ γ * ((m : ℝ) ^ (γ - α) * |Zf m|) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]; congr 3; ring
    calc
      _ ≤ (2 * Real.pi * |x - y| ^ γ) * (ε / (4 * Real.pi)) :=
        hle.trans (mul_le_mul_of_nonneg_left hZ_sum_le (by positivity))
      _ = (ε / 2) * |x - y| ^ γ := by field_simp; ring
  -- Bound Y-part via dyadic decomposition + MVT + Hölder interpolation
  have hIoc_eq : Finset.Ioc K M = Finset.Ico (K + 1) (M + 1) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hK1 : 2 ^ J0 ≤ K + 1 := by
    have : 2 ^ J0 ≤ N := le_max_left _ _
    omega
  have hBsum_small : ∀ J : ℕ, J0 ≤ J → ∑ j ∈ Finset.Ico J0 J, Bdyad j ≤ ε / 2 := by
    intro J _
    have hdisj : Disjoint (Finset.Ico J0 J) sB := by
      rw [Finset.disjoint_left]
      intro j hj hjs
      have h1 : J0 ≤ j := (Finset.mem_Ico.mp hj).1
      have h2 : j ≤ sB.sup id := Finset.le_sup (f := id) hjs
      have h3 : sB.sup id + 1 ≤ J0 := le_max_right _ _
      omega
    have hnorm := hsB (Finset.Ico J0 J) hdisj
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => by dsimp [Bdyad]; positivity)] at hnorm
    exact le_of_lt hnorm
  -- Sup norm of dY x
  have hdY_sup : |dY x| ≤ ε / 2 := by
    have hshell : ∀ j ≥ J0, ∀ a0 b0, 2 ^ j ≤ a0 → a0 ≤ b0 → b0 ≤ 2 ^ (j + 1) →
        |∑ m ∈ Finset.Ico a0 b0, Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * x)| ≤ Bdyad j := by
      intro j hj a0 b0 ha0 hab0 hb0
      have hj1 : J1 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
      have hM_nn : 0 ≤ 8 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)) := by positivity
      refine dyadic_shell_interval_le _ j (8 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ))) hM_nn ?_ ha0 hab0 hb0
      intro r hr u hu1 hu2
      have h1 := hJ1 j hj1 r hr u hu1 hu2 t htR x
      refine h1.trans ?_
      have h2pi : (2 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
      have hexp : (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) ≤ (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        dsimp [δ]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      exact mul_le_mul h2pi hexp (by positivity) (by positivity)
    obtain ⟨J, hJ, hle⟩ := Ico_dyadic_sum_le (M := M + 1)
      (fun m => Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * x)) Bdyad J0 hshell hK1 (by omega)
    dsimp [dY]; rw [hIoc_eq]
    exact hle.trans (hBsum_small J hJ)
  -- C^γ seminorm of dY
  have hdY_hol : |dY x - dY y| ≤ (ε / 2) * |x - y| ^ γ := by
    have hshell : ∀ j ≥ J0, ∀ a0 b0, 2 ^ j ≤ a0 → a0 ≤ b0 → b0 ≤ 2 ^ (j + 1) →
        |∑ m ∈ Finset.Ico a0 b0,
          (Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * x) -
           Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * y))| ≤
          Bdyad j * |x - y| ^ γ := by
      intro j hj a0 b0 ha0 hab0 hb0
      have hj1 : J1 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
      have hj2 : J2 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
      have hM_nn : 0 ≤ 8 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)) * |x - y| ^ γ := by positivity
      have hblock : ∀ r ≤ j, ∀ u : ℕ, 2 ^ j ≤ u * 2 ^ r → (u + 1) * 2 ^ r ≤ 2 ^ (j + 1) →
          |∑ m ∈ Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r),
            (Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * x) -
             Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * y))| ≤
            8 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)) * |x - y| ^ γ := by
        intro r hr u hu1 hu2
        let sb := Finset.Ico (u * 2 ^ r) ((u + 1) * 2 ^ r)
        let Fb : ℝ → ℝ := fun z => ∑ m ∈ sb, Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * z)
        let Gb : ℝ → ℝ := fun z =>
          ∑ m ∈ sb, Yf m * a m t * (2 * Real.pi * (m : ℝ)) * φ' (2 * Real.pi * (m : ℝ) * z)
        have hsub_eq : (∑ m ∈ sb, (Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * x) -
            Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * y))) = Fb x - Fb y := by
          dsimp [Fb]; rw [Finset.sum_sub_distrib]
        rw [hsub_eq]
        have hF_bnd : ∀ z, |Fb z| ≤ 2 * (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) :=
          fun z => hJ1 j hj1 r hr u hu1 hu2 t htR z
        have hG_bnd : ∀ z, |Gb z| ≤ 8 * Real.pi * (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) := by
          intro z
          have hGb_eq : Gb z = (2 * Real.pi * (2 : ℝ) ^ (j + 1)) *
              ∑ m ∈ sb, Yf m * b1 m t * φ' (2 * Real.pi * (m : ℝ) * z) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm1 : 2 ^ j ≤ m := hu1.trans (Finset.mem_Ico.mp hm).1
            have hm2 : m < 2 ^ (j + 1) := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hu2
            have hlog : Nat.log 2 m = j := Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩) |>.mpr ⟨hm1, hm2⟩
            have hm0 : m ≠ 0 := by have := Nat.one_le_two_pow (n := j); omega
            dsimp [b1]
            simp only [hm0, ↓reduceIte, hlog]
            have h2pos : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
            field_simp [h2pos]
          rw [hGb_eq, abs_mul, abs_of_nonneg (by positivity)]
          have h2 := hJ2 j hj2 r hr u hu1 hu2 t htR z
          calc
            2 * Real.pi * (2 : ℝ) ^ (j + 1) * |∑ m ∈ sb, Yf m * b1 m t * φ' (2 * Real.pi * (m : ℝ) * z)|
              ≤ 2 * Real.pi * (2 : ℝ) ^ (j + 1) * (2 * (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ))) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 8 * Real.pi * (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) := by
                rw [Real.rpow_natCast, pow_succ]; ring
        have hderiv : ∀ z, HasDerivAt Fb (Gb z) z := by
          intro z
          have hterm : ∀ m ∈ sb, HasDerivAt (fun w => Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * w))
              (Yf m * a m t * (2 * Real.pi * (m : ℝ)) * φ' (2 * Real.pi * (m : ℝ) * z)) z := by
            intro m _
            have hlin : HasDerivAt (fun w => 2 * Real.pi * (m : ℝ) * w) (2 * Real.pi * (m : ℝ)) z := by
              simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * (m : ℝ))
            have hcomp := (hφ_deriv (2 * Real.pi * (m : ℝ) * z)).comp z hlin
            have hcm := hcomp.const_mul (Yf m * a m t)
            rw [show Yf m * a m t * (2 * Real.pi * (m : ℝ)) * φ' (2 * Real.pi * (m : ℝ) * z) =
              Yf m * a m t * (φ' (2 * Real.pi * (m : ℝ) * z) * (2 * Real.pi * (m : ℝ))) by ring]
            exact hcm
          exact HasDerivAt.fun_sum hterm
        have hlip : |Fb x - Fb y| ≤
            (8 * Real.pi * (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ))) * |x - y| := by
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := Fb) (f' := Gb) (s := Set.univ)
            (fun z _ => (hderiv z).hasDerivWithinAt)
            (fun z _ => by simpa [Real.norm_eq_abs] using hG_bnd z)
            convex_univ (Set.mem_univ y) (Set.mem_univ x)
          simpa [Real.norm_eq_abs] using hmv
        have hsup2 : |Fb x - Fb y| ≤ 4 * (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ)) :=
          (abs_sub _ _).trans (by linarith [hF_bnd x, hF_bnd y])
        have hinterp := min_rpow_le (abs_nonneg _) hγ0 hγ_lt1 hsup2 hlip
        let L0 : ℝ := (2 : ℝ) ^ ((1 / 2 - α + δ) * (j : ℝ))
        have hL0 : 0 < L0 := Real.rpow_pos_of_pos (by norm_num) _
        have hrhs : (4 * L0) ^ (1 - γ) * (8 * Real.pi * (2 : ℝ) ^ (j : ℝ) * L0 * |x - y|) ^ γ ≤
            8 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)) * |x - y| ^ γ := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hL0),
            Real.mul_rpow (by positivity) (abs_nonneg _),
            Real.mul_rpow (by positivity) (le_of_lt hL0),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (by norm_num) _)]
          have hL0_comb : L0 ^ (1 - γ) * L0 ^ γ = L0 := by
            rw [← Real.rpow_add hL0, sub_add_cancel, Real.rpow_one]
          have hconst : (4 : ℝ) ^ (1 - γ) * (8 * Real.pi) ^ γ ≤ 8 * Real.pi := by
            have h48 : (4 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
            calc
              (4 : ℝ) ^ (1 - γ) * (8 * Real.pi) ^ γ
                ≤ (8 * Real.pi) ^ (1 - γ) * (8 * Real.pi) ^ γ :=
                  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) h48 (by linarith)) (by positivity)
              _ = (8 * Real.pi) ^ ((1 - γ) + γ) := (Real.rpow_add (by positivity) _ _).symm
              _ = 8 * Real.pi := by rw [sub_add_cancel, Real.rpow_one]
          have h2pow : ((2 : ℝ) ^ (j : ℝ)) ^ γ * L0 = (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)) := by
            dsimp [L0, δ]
            rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
          calc
            (4 : ℝ) ^ (1 - γ) * L0 ^ (1 - γ) *
                ((8 * Real.pi) ^ γ * ((2 : ℝ) ^ (j : ℝ)) ^ γ * L0 ^ γ * |x - y| ^ γ)
              = ((4 : ℝ) ^ (1 - γ) * (8 * Real.pi) ^ γ) *
                  (((2 : ℝ) ^ (j : ℝ)) ^ γ * (L0 ^ (1 - γ) * L0 ^ γ)) * |x - y| ^ γ := by ring
            _ = ((4 : ℝ) ^ (1 - γ) * (8 * Real.pi) ^ γ) * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)) * |x - y| ^ γ := by
                rw [hL0_comb, h2pow]
            _ ≤ 8 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)) * |x - y| ^ γ := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
        exact hinterp.trans hrhs
      have hres := dyadic_shell_interval_le _ j
        (8 * Real.pi * (2 : ℝ) ^ (-(3 * δ) * (j : ℝ)) * |x - y| ^ γ) hM_nn hblock ha0 hab0 hb0
      simpa [Bdyad, mul_assoc] using hres
    obtain ⟨J, hJ, hle⟩ := Ico_dyadic_sum_le (M := M + 1)
      (fun m => Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * x) - Yf m * a m t * φ (2 * Real.pi * (m : ℝ) * y))
      (fun j => Bdyad j * |x - y| ^ γ) J0 hshell hK1 (by omega)
    dsimp [dY]
    rw [hIoc_eq, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (hBsum_small J hJ) (by positivity))
  -- Combine Y-part and Z-part
  dsimp only
  constructor
  · rw [hd_eq x]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [hd_eq x, hd_eq y, show dY x + dZ x - (dY y + dZ y) = (dY x - dY y) + (dZ x - dZ y) by ring]
    exact (abs_add_le _ _).trans (by linarith)

/-! ## Part 7: Deterministic bounds for the two wave multipliers and assembly -/

private lemma waveBracket_nonneg (n : ℤ) : 0 ≤ waveBracket n :=
  Real.sqrt_nonneg _

private lemma waveBracket_ge_two_pi_mul (m : ℕ) :
    2 * Real.pi * (m : ℝ) ≤ waveBracket (m : ℤ) := by
  unfold waveBracket
  rw [Real.le_sqrt (by positivity) (by positivity)]
  push_cast
  nlinarith

private lemma a0_bounds {β α : ℝ} (hβ0 : 0 < β) (_hα0 : 0 < α) (hβα : β < α) :
    let a0 : ℕ → ℝ → ℝ := fun m t =>
      waveBracket (m : ℤ) ^ (-α) * Real.cos (t * (2 * Real.pi * (m : ℝ)) ^ β)
    (∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, |a0 m t| ≤ (m : ℝ) ^ (-α)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ t t' : ℝ, |a0 m t - a0 m t'| ≤ (m : ℝ) ^ (β - α) * |t - t'|) := by
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  constructor
  · intro m hm t
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hbr : (m : ℝ) ≤ waveBracket (m : ℤ) := by
      have h1 : (m : ℝ) ≤ 2 * Real.pi * (m : ℝ) := by nlinarith
      exact h1.trans (waveBracket_ge_two_pi_mul m)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (waveBracket_nonneg _) _)]
    calc
      waveBracket (m : ℤ) ^ (-α) * |Real.cos (t * (2 * Real.pi * (m : ℝ)) ^ β)|
        ≤ waveBracket (m : ℤ) ^ (-α) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.rpow_nonneg (waveBracket_nonneg _) _)
      _ = waveBracket (m : ℤ) ^ (-α) := mul_one _
      _ ≤ (m : ℝ) ^ (-α) := Real.rpow_le_rpow_of_nonpos hmpos hbr (by linarith)
  · intro m hm t t'
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h2pim_pos : (0 : ℝ) < 2 * Real.pi * (m : ℝ) := by positivity
    have hbr := waveBracket_ge_two_pi_mul m
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (waveBracket_nonneg _) _)]
    have hcos : |Real.cos (t * (2 * Real.pi * (m : ℝ)) ^ β) -
        Real.cos (t' * (2 * Real.pi * (m : ℝ)) ^ β)| ≤
        (2 * Real.pi * (m : ℝ)) ^ β * |t - t'| := by
      have hlip := Real.lipschitzWith_cos.dist_le_mul
        (t * (2 * Real.pi * (m : ℝ)) ^ β) (t' * (2 * Real.pi * (m : ℝ)) ^ β)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← sub_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (le_of_lt h2pim_pos) _)] at hlip
      linarith
    calc
      waveBracket (m : ℤ) ^ (-α) * |Real.cos _ - Real.cos _|
        ≤ (2 * Real.pi * (m : ℝ)) ^ (-α) * ((2 * Real.pi * (m : ℝ)) ^ β * |t - t'|) :=
          mul_le_mul (Real.rpow_le_rpow_of_nonpos h2pim_pos hbr (by linarith)) hcos (abs_nonneg _) (by positivity)
      _ = (2 * Real.pi * (m : ℝ)) ^ (β - α) * |t - t'| := by
          rw [← mul_assoc, ← Real.rpow_add h2pim_pos]; congr 2; ring
      _ ≤ (m : ℝ) ^ (β - α) * |t - t'| :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hmpos (by nlinarith) (by linarith)) (abs_nonneg _)

private lemma a1_bounds {β α : ℝ} (hβ0 : 0 < β) (hβα : β < α) :
    let a1 : ℕ → ℝ → ℝ := fun m t =>
      waveBracket (m : ℤ) ^ (-(α - β)) *
        (Real.sin (t * (2 * Real.pi * (m : ℝ)) ^ β) / (2 * Real.pi * (m : ℝ)) ^ β)
    (∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, |a1 m t| ≤ (m : ℝ) ^ (-α)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ t t' : ℝ, |a1 m t - a1 m t'| ≤ (m : ℝ) ^ (β - α) * |t - t'|) := by
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  constructor
  · intro m hm t
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h2pim_pos : (0 : ℝ) < 2 * Real.pi * (m : ℝ) := by positivity
    have hbr := waveBracket_ge_two_pi_mul m
    rw [abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg (waveBracket_nonneg _) _),
      abs_of_pos (Real.rpow_pos_of_pos h2pim_pos β)]
    calc
      waveBracket (m : ℤ) ^ (-(α - β)) * (|Real.sin _| / (2 * Real.pi * (m : ℝ)) ^ β)
        ≤ (2 * Real.pi * (m : ℝ)) ^ (-(α - β)) * (1 / (2 * Real.pi * (m : ℝ)) ^ β) :=
          mul_le_mul (Real.rpow_le_rpow_of_nonpos h2pim_pos hbr (by linarith))
            (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))
            (by positivity) (by positivity)
      _ = (2 * Real.pi * (m : ℝ)) ^ (-α) := by
          rw [one_div, ← Real.rpow_neg (le_of_lt h2pim_pos), ← Real.rpow_add h2pim_pos]
          congr 1; ring
      _ ≤ (m : ℝ) ^ (-α) := Real.rpow_le_rpow_of_nonpos hmpos (by nlinarith) (by linarith)
  · intro m hm t t'
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h2pim_pos : (0 : ℝ) < 2 * Real.pi * (m : ℝ) := by positivity
    have hbr := waveBracket_ge_two_pi_mul m
    have hfreq_pos : 0 < (2 * Real.pi * (m : ℝ)) ^ β := Real.rpow_pos_of_pos h2pim_pos β
    rw [← mul_sub, ← sub_div, abs_mul, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (waveBracket_nonneg _) _), abs_of_pos hfreq_pos]
    have hsin : |Real.sin (t * (2 * Real.pi * (m : ℝ)) ^ β) -
        Real.sin (t' * (2 * Real.pi * (m : ℝ)) ^ β)| ≤
        (2 * Real.pi * (m : ℝ)) ^ β * |t - t'| := by
      have hlip := Real.lipschitzWith_sin.dist_le_mul
        (t * (2 * Real.pi * (m : ℝ)) ^ β) (t' * (2 * Real.pi * (m : ℝ)) ^ β)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← sub_mul, abs_mul,
        abs_of_pos hfreq_pos] at hlip
      linarith
    have hdiv : |Real.sin (t * (2 * Real.pi * (m : ℝ)) ^ β) -
        Real.sin (t' * (2 * Real.pi * (m : ℝ)) ^ β)| / (2 * Real.pi * (m : ℝ)) ^ β ≤ |t - t'| :=
      (div_le_iff₀ hfreq_pos).mpr (by linarith)
    calc
      waveBracket (m : ℤ) ^ (-(α - β)) * (|Real.sin _ - Real.sin _| / (2 * Real.pi * (m : ℝ)) ^ β)
        ≤ (2 * Real.pi * (m : ℝ)) ^ (-(α - β)) * |t - t'| :=
          mul_le_mul (Real.rpow_le_rpow_of_nonpos h2pim_pos hbr (by linarith)) hdiv (by positivity) (by positivity)
      _ = (2 * Real.pi * (m : ℝ)) ^ (β - α) * |t - t'| := by congr 2; ring
      _ ≤ (m : ℝ) ^ (β - α) * |t - t'| :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hmpos (by nlinarith) (by linarith)) (abs_nonneg _)

private lemma z_diff_decomp (sample : WaveNoise) (β α : ℝ) {K M : ℕ} (hKM : K ≤ M) (t x : ℝ) :
    let z : ℕ → ℝ → ℝ → ℝ := fun N t x =>
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
        let freq := |2 * Real.pi * (n : ℝ)| ^ β
        (truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
          truncatedData sample 1 (α - β) N n * ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
          Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re
    let a0 : ℕ → ℝ → ℝ := fun m t =>
      waveBracket (m : ℤ) ^ (-α) * Real.cos (t * (2 * Real.pi * (m : ℝ)) ^ β)
    let a1 : ℕ → ℝ → ℝ := fun m t =>
      waveBracket (m : ℤ) ^ (-(α - β)) *
        (Real.sin (t * (2 * Real.pi * (m : ℝ)) ^ β) / (2 * Real.pi * (m : ℝ)) ^ β)
    z M t x - z K t x =
      2 * ((∑ m ∈ Finset.Ioc K M, sample (0, (m : ℤ)) * a0 m t * Real.cos (2 * Real.pi * (m : ℝ) * x)) -
           (∑ m ∈ Finset.Ioc K M, sample (0, -(m : ℤ)) * a0 m t * Real.sin (2 * Real.pi * (m : ℝ) * x)) +
           (∑ m ∈ Finset.Ioc K M, sample (1, (m : ℤ)) * a1 m t * Real.cos (2 * Real.pi * (m : ℝ) * x)) -
           (∑ m ∈ Finset.Ioc K M, sample (1, -(m : ℤ)) * a1 m t * Real.sin (2 * Real.pi * (m : ℝ) * x))) := by
  intro z a0 a1
  let f : ℤ → ℝ := fun n =>
    let freq := |2 * Real.pi * (n : ℝ)| ^ β
    ((fourierNoise sample 0 n / ((waveBracket n ^ α : ℝ) : ℂ) * (Real.cos (t * freq) : ℂ) +
      fourierNoise sample 1 n / ((waveBracket n ^ (α - β) : ℝ) : ℂ) *
        ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
      Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re
  have hz_eq : ∀ N : ℕ, z N t x = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n := by
    intro N
    dsimp [z]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hna : n.natAbs ≤ N := by
      have h1 := (Finset.mem_Icc.mp hn).1
      have h2 := (Finset.mem_Icc.mp hn).2
      omega
    simp only [truncatedData, hna, ↓reduceIte, f]
  rw [hz_eq M, hz_eq K]
  have hpart : Finset.Icc (-(M : ℤ)) (M : ℤ) =
      Finset.Icc (-(K : ℤ)) (K : ℤ) ∪
      ((Finset.Ioc K M).image (fun m : ℕ => (m : ℤ)) ∪
       (Finset.Ioc K M).image (fun m : ℕ => -(m : ℤ))) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hk : -(K : ℤ) ≤ n ∧ n ≤ (K : ℤ)
      · exact Or.inl hk
      · right
        by_cases hpos : 0 < n
        · left; exact ⟨n.toNat, ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨(-n).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
  have hdisj1 : Disjoint (Finset.Icc (-(K : ℤ)) (K : ℤ))
      ((Finset.Ioc K M).image (fun m : ℕ => (m : ℤ)) ∪ (Finset.Ioc K M).image (fun m : ℕ => -(m : ℤ))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_Ioc] at hn1 hn2
    rcases hn2 with ⟨m, ⟨hm1, _⟩, rfl⟩ | ⟨m, ⟨hm1, _⟩, rfl⟩ <;> omega
  have hdisj2 : Disjoint ((Finset.Ioc K M).image (fun m : ℕ => (m : ℤ)))
      ((Finset.Ioc K M).image (fun m : ℕ => -(m : ℤ))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_image, Finset.mem_Ioc] at hn1 hn2
    rcases hn1 with ⟨m1, ⟨h1, _⟩, rfl⟩
    rcases hn2 with ⟨m2, ⟨h2, _⟩, heq⟩
    omega
  rw [hpart, Finset.sum_union hdisj1, add_sub_cancel_left, Finset.sum_union hdisj2,
    Finset.sum_image (f := f) (g := fun m : ℕ => (m : ℤ)) (fun _ _ _ _ h => Nat.cast_injective h),
    Finset.sum_image (f := f) (g := fun m : ℕ => -(m : ℤ)) (fun _ _ _ _ h => Nat.cast_injective (neg_inj.mp h))]
  rw [← Finset.sum_add_distrib]
  have hpair : ∀ m ∈ Finset.Ioc K M,
      f (m : ℤ) + f (-(m : ℤ)) =
      2 * (sample (0, (m : ℤ)) * a0 m t * Real.cos (2 * Real.pi * (m : ℝ) * x) -
           sample (0, -(m : ℤ)) * a0 m t * Real.sin (2 * Real.pi * (m : ℝ) * x) +
           sample (1, (m : ℤ)) * a1 m t * Real.cos (2 * Real.pi * (m : ℝ) * x) -
           sample (1, -(m : ℤ)) * a1 m t * Real.sin (2 * Real.pi * (m : ℝ) * x)) := by
    intro m hm
    have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hm_ne : (m : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hmpos)
    have hnm_ne : (-(m : ℤ)) ≠ 0 := neg_ne_zero.mpr hm_ne
    have hgt : (0 : ℤ) < (m : ℤ) := by omega
    have hnotgt : ¬ (0 : ℤ) < -(m : ℤ) := by omega
    have habs_pos : |2 * Real.pi * ((m : ℤ) : ℝ)| = 2 * Real.pi * (m : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have habs_neg : |2 * Real.pi * ((-(m : ℤ) : ℤ) : ℝ)| = 2 * Real.pi * (m : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast, mul_neg, abs_neg, abs_of_nonneg (by positivity)]
    have hwb_neg : waveBracket (-(m : ℤ)) = waveBracket (m : ℤ) := by
      unfold waveBracket; congr 1; push_cast; ring
    have hwb_inv0 : (waveBracket (m : ℤ) ^ α)⁻¹ = waveBracket (m : ℤ) ^ (-α) :=
      (Real.rpow_neg (Real.sqrt_nonneg _) α).symm
    have hwb_inv1 : (waveBracket (m : ℤ) ^ (α - β))⁻¹ = waveBracket (m : ℤ) ^ (-(α - β)) :=
      (Real.rpow_neg (Real.sqrt_nonneg _) (α - β)).symm
    dsimp [f, a0, a1]
    rw [habs_pos, habs_neg]
    simp only [hm_ne, hnm_ne, ↓reduceIte, hwb_neg, fourierNoise, hgt, hnotgt,
      Int.natAbs_natCast, Int.natAbs_neg, Int.cast_neg, Int.cast_natCast]
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv, hwb_inv0, hwb_inv1,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, sub_zero, mul_one, zero_add,
      show 2 * Real.pi * -(m : ℝ) * x = -(2 * Real.pi * (m : ℝ) * x) by ring,
      Real.cos_neg, Real.sin_neg]
    ring
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem main_proof : OMA.R_arxiv_2604_05938_R1.H1 := by
  intro θ _ hθ β α s hβ0 hβ1 hα0 hα1 hs0 hs
  let γ : ℝ := (s + α - 1 / 2) / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγα : γ < α - 1 / 2 := by dsimp [γ]; linarith
  have hβα : β < α := by linarith
  have hα_pos : 0 < α := by linarith
  obtain ⟨ha0_bnd, ha0_lip⟩ := a0_bounds hβ0 hα_pos hβα
  obtain ⟨ha1_bnd, ha1_lip⟩ := a1_bounds hβ0 hβα
  have hcos_lip : ∀ u v, |Real.cos u - Real.cos v| ≤ |u - v| := fun u v => by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul u v
  have hsin_lip : ∀ u v, |Real.sin u - Real.sin v| ≤ |u - v| := fun u v => by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul u v
  have hnsin_lip : ∀ u v, |-Real.sin u - -Real.sin v| ≤ |u - v| := fun u v => by
    rw [show -Real.sin u - -Real.sin v = -(Real.sin u - Real.sin v) by ring, abs_neg]
    exact hsin_lip u v
  have h0p := single_series_cauchy θ hθ hβ0 hβ1 hα0 hα1 hγ0 hγα
    (fun m => (0, (m : ℤ))) (fun a b h => by injection h with _ h2; exact Int.ofNat.inj h2)
    _ ha0_bnd ha0_lip Real.cos (fun u => -Real.sin u)
    Real.hasDerivAt_cos Real.abs_cos_le_one hcos_lip Real.cos_add_two_pi
    (fun u => by rw [abs_neg]; exact Real.abs_sin_le_one u) hnsin_lip
    (fun u => by rw [Real.sin_add_two_pi])
  have h0m := single_series_cauchy θ hθ hβ0 hβ1 hα0 hα1 hγ0 hγα
    (fun m => (0, -(m : ℤ))) (fun a b h => by injection h with _ h2; exact Int.ofNat.inj (neg_inj.mp h2))
    _ ha0_bnd ha0_lip Real.sin Real.cos
    Real.hasDerivAt_sin Real.abs_sin_le_one hsin_lip Real.sin_add_two_pi
    Real.abs_cos_le_one hcos_lip Real.cos_add_two_pi
  have h1p := single_series_cauchy θ hθ hβ0 hβ1 hα0 hα1 hγ0 hγα
    (fun m => (1, (m : ℤ))) (fun a b h => by injection h with _ h2; exact Int.ofNat.inj h2)
    _ ha1_bnd ha1_lip Real.cos (fun u => -Real.sin u)
    Real.hasDerivAt_cos Real.abs_cos_le_one hcos_lip Real.cos_add_two_pi
    (fun u => by rw [abs_neg]; exact Real.abs_sin_le_one u) hnsin_lip
    (fun u => by rw [Real.sin_add_two_pi])
  have h1m := single_series_cauchy θ hθ hβ0 hβ1 hα0 hα1 hγ0 hγα
    (fun m => (1, -(m : ℤ))) (fun a b h => by injection h with _ h2; exact Int.ofNat.inj (neg_inj.mp h2))
    _ ha1_bnd ha1_lip Real.sin Real.cos
    Real.hasDerivAt_sin Real.abs_sin_le_one hsin_lip Real.sin_add_two_pi
    Real.abs_cos_le_one hcos_lip Real.cos_add_two_pi
  filter_upwards [h0p, h0m, h1p, h1m] with sample hs0p hs0m hs1p hs1m
  let z : ℕ → ℝ → ℝ → ℝ := fun N t x =>
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
      let freq := |2 * Real.pi * (n : ℝ)| ^ β
      (truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
        truncatedData sample 1 (α - β) N n * ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
        Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re
  refine ⟨z, fun _ _ _ => rfl, fun R ε hR hε => ?_⟩
  obtain ⟨N0p, hN0p⟩ := hs0p R (ε / 8) hR (by linarith)
  obtain ⟨N0m, hN0m⟩ := hs0m R (ε / 8) hR (by linarith)
  obtain ⟨N1p, hN1p⟩ := hs1p R (ε / 8) hR (by linarith)
  obtain ⟨N1m, hN1m⟩ := hs1m R (ε / 8) hR (by linarith)
  let N : ℕ := max (max N0p N0m) (max N1p N1m)
  refine ⟨N, fun M hMN K hKN t ht x y => ?_⟩
  have hord : ∀ A B : ℕ, N ≤ A → N ≤ B → A ≤ B →
      |z B t x - z A t x| ≤ ε ∧
      |(z B t x - z A t x) - (z B t y - z A t y)| ≤ ε * |x - y| ^ γ := by
    intro A B hAN hBN hAB
    have b0p := hN0p B (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hBN)
      A (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hAN) hAB t ht x y
    have b0m := hN0m B (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hBN)
      A (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hAN) hAB t ht x y
    have b1p := hN1p B (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBN)
      A (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hAN) hAB t ht x y
    have b1m := hN1m B (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hBN)
      A (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hAN) hAB t ht x y
    have hdx := z_diff_decomp sample β α hAB t x
    have hdy := z_diff_decomp sample β α hAB t y
    set S0px := ∑ m ∈ Finset.Ioc A B, sample (0, (m : ℤ)) *
      (waveBracket (m : ℤ) ^ (-α) * Real.cos (t * (2 * Real.pi * (m : ℝ)) ^ β)) *
      Real.cos (2 * Real.pi * (m : ℝ) * x)
    set S0py := ∑ m ∈ Finset.Ioc A B, sample (0, (m : ℤ)) *
      (waveBracket (m : ℤ) ^ (-α) * Real.cos (t * (2 * Real.pi * (m : ℝ)) ^ β)) *
      Real.cos (2 * Real.pi * (m : ℝ) * y)
    set S0mx := ∑ m ∈ Finset.Ioc A B, sample (0, -(m : ℤ)) *
      (waveBracket (m : ℤ) ^ (-α) * Real.cos (t * (2 * Real.pi * (m : ℝ)) ^ β)) *
      Real.sin (2 * Real.pi * (m : ℝ) * x)
    set S0my := ∑ m ∈ Finset.Ioc A B, sample (0, -(m : ℤ)) *
      (waveBracket (m : ℤ) ^ (-α) * Real.cos (t * (2 * Real.pi * (m : ℝ)) ^ β)) *
      Real.sin (2 * Real.pi * (m : ℝ) * y)
    set S1px := ∑ m ∈ Finset.Ioc A B, sample (1, (m : ℤ)) *
      (waveBracket (m : ℤ) ^ (-(α - β)) *
        (Real.sin (t * (2 * Real.pi * (m : ℝ)) ^ β) / (2 * Real.pi * (m : ℝ)) ^ β)) *
      Real.cos (2 * Real.pi * (m : ℝ) * x)
    set S1py := ∑ m ∈ Finset.Ioc A B, sample (1, (m : ℤ)) *
      (waveBracket (m : ℤ) ^ (-(α - β)) *
        (Real.sin (t * (2 * Real.pi * (m : ℝ)) ^ β) / (2 * Real.pi * (m : ℝ)) ^ β)) *
      Real.cos (2 * Real.pi * (m : ℝ) * y)
    set S1mx := ∑ m ∈ Finset.Ioc A B, sample (1, -(m : ℤ)) *
      (waveBracket (m : ℤ) ^ (-(α - β)) *
        (Real.sin (t * (2 * Real.pi * (m : ℝ)) ^ β) / (2 * Real.pi * (m : ℝ)) ^ β)) *
      Real.sin (2 * Real.pi * (m : ℝ) * x)
    set S1my := ∑ m ∈ Finset.Ioc A B, sample (1, -(m : ℤ)) *
      (waveBracket (m : ℤ) ^ (-(α - β)) *
        (Real.sin (t * (2 * Real.pi * (m : ℝ)) ^ β) / (2 * Real.pi * (m : ℝ)) ^ β)) *
      Real.sin (2 * Real.pi * (m : ℝ) * y)
    constructor
    · rw [hdx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := abs_sub (S0px - S0mx + S1px) S1mx
      have h2 := abs_add_le (S0px - S0mx) S1px
      have h3 := abs_sub S0px S0mx
      linarith [b0p.1, b0m.1, b1p.1, b1m.1]
    · rw [hdx, hdy]
      have hrearr :
          2 * (S0px - S0mx + S1px - S1mx) - 2 * (S0py - S0my + S1py - S1my) =
          2 * (((S0px - S0py) - (S0mx - S0my)) + ((S1px - S1py) - (S1mx - S1my))) := by ring
      rw [hrearr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := abs_add_le ((S0px - S0py) - (S0mx - S0my)) ((S1px - S1py) - (S1mx - S1my))
      have h2 := abs_sub (S0px - S0py) (S0mx - S0my)
      have h3 := abs_sub (S1px - S1py) (S1mx - S1my)
      linarith [b0p.2, b0m.2, b1p.2, b1m.2]
  rcases le_total K M with hKM | hMK
  · exact hord K M hKN hMN hKM
  · obtain ⟨h1, h2⟩ := hord M K hMN hKN hMK
    dsimp only
    constructor
    · rw [show z M t x - z K t x = -(z K t x - z M t x) by ring, abs_neg]; exact h1
    · rw [show (z M t x - z K t x) - (z M t y - z K t y) =
          -((z K t x - z M t x) - (z K t y - z M t y)) by ring, abs_neg]; exact h2

end OMA.P_arxiv_2604_05938_R1_H1

theorem OMA.solution : OMA.R_arxiv_2604_05938_R1.H1 :=
  OMA.P_arxiv_2604_05938_R1_H1.main_proof
