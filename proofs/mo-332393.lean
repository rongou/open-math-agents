import OMAStatements.S_mo_332393

open MeasureTheory Set
open scoped ENNReal

namespace OMAPf

open OMA.S_mo_332393

/-! ## The one-dimensional measure -/

lemma dens_meas :
    Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)) :=
  ((Real.continuous_exp.comp ((continuous_norm.pow 2).neg)).measurable.div_const _).ennreal_ofReal

lemma integral_sCN {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E) :
    ∫ w, g w ∂standardCN = ∫ w, (Real.exp (-‖w‖ ^ 2) / Real.pi) • g w := by
  unfold standardCN
  rw [integral_withDensity_eq_integral_toReal_smul dens_meas
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  congr 1
  funext w
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma integrable_sCN {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E) :
    Integrable g standardCN ↔ Integrable (fun w => (Real.exp (-‖w‖ ^ 2) / Real.pi) • g w) := by
  unfold standardCN
  rw [integrable_withDensity_iff_integrable_smul' dens_meas
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have e : ∀ w : ℂ, (ENNReal.ofReal (Real.exp (-‖w‖ ^ 2) / Real.pi)).toReal
      = Real.exp (-‖w‖ ^ 2) / Real.pi := fun w => ENNReal.toReal_ofReal (by positivity)
  simp only [e]

lemma dens_int : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2) / Real.pi) := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 0) (b := 1)
    (by norm_num) (by norm_num) one_pos
  have hne : ∫ x : ℂ, ‖x‖ ^ (0:ℝ) * Real.exp (-1 * ‖x‖ ^ (2:ℝ)) ≠ 0 := by
    rw [h, show (-((0:ℝ) + 2) / 2) = -1 by norm_num, show ((0:ℝ) + 2) / 2 = 1 by norm_num,
      Real.Gamma_one, Real.one_rpow]
    have := Real.pi_pos
    positivity
  refine ((Integrable.of_integral_ne_zero hne).div_const Real.pi).congr
    (Filter.Eventually.of_forall (fun x => ?_))
  simp only [Real.rpow_zero, one_mul, Real.rpow_two, neg_one_mul]

instance sCN_fin : IsFiniteMeasure standardCN := by
  unfold standardCN
  exact isFiniteMeasure_withDensity_ofReal dens_int.hasFiniteIntegral

instance vCN_fin (n : ℕ) : IsFiniteMeasure (vectorCN n) := by
  unfold vectorCN
  infer_instance

/-! ## Moments -/

lemma cmom (q c : ℝ) (hq : -2 < q) (hc : 0 ≤ c) :
    ∫ w, ‖w‖ ^ q * Real.exp (-(c * ‖w‖ ^ 2)) ∂standardCN
      = Real.pi⁻¹ * (2 * Real.pi / 2 * (1 + c) ^ (-(q + 2) / 2) * Real.Gamma ((q + 2) / 2)) := by
  rw [integral_sCN]
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := 1 + c)
    (by norm_num) hq (by linarith)
  rw [← h, ← integral_const_mul]
  congr 1
  funext w
  rw [smul_eq_mul, Real.rpow_two,
    show -(1 + c) * ‖w‖ ^ 2 = -‖w‖ ^ 2 + -(c * ‖w‖ ^ 2) by ring, Real.exp_add]
  ring

lemma M0 (c : ℝ) (hc : 0 ≤ c) :
    ∫ w, Real.exp (-(c * ‖w‖ ^ 2)) ∂standardCN = (1 + c)⁻¹ := by
  have h := cmom 0 c (by norm_num) hc
  simp only [Real.rpow_zero, one_mul] at h
  rw [h, show (-((0:ℝ) + 2) / 2) = -1 by norm_num, show ((0:ℝ) + 2) / 2 = 1 by norm_num,
    Real.rpow_neg_one, Real.Gamma_one, mul_one, show 2 * Real.pi / 2 = Real.pi by ring,
    ← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', one_mul]

lemma M1 (c : ℝ) (hc : 0 ≤ c) :
    ∫ w, ‖w‖ ^ 2 * Real.exp (-(c * ‖w‖ ^ 2)) ∂standardCN = ((1 + c) ^ 2)⁻¹ := by
  have h := cmom 2 c (by norm_num) hc
  simp only [Real.rpow_two] at h
  rw [h, show (-((2:ℝ) + 2) / 2) = -2 by norm_num, show ((2:ℝ) + 2) / 2 = 2 by norm_num,
    Real.Gamma_two, Real.rpow_neg (by linarith), Real.rpow_two, mul_one,
    show 2 * Real.pi / 2 = Real.pi by ring, ← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', one_mul]

lemma I1 : Integrable (fun w : ℂ => ‖w‖ ^ 2) standardCN := by
  have h := M1 0 le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero, one_pow, inv_one] at h
  exact Integrable.of_integral_ne_zero (by rw [h]; exact one_ne_zero)

lemma zero_mom (c : ℝ) :
    ∫ w, w * ((Real.exp (-(c * ‖w‖ ^ 2)) : ℝ) : ℂ) ∂standardCN = 0 := by
  rw [integral_sCN]
  have h1 := integral_neg_eq_self (fun w : ℂ => (Real.exp (-‖w‖ ^ 2) / Real.pi) •
    (w * ((Real.exp (-(c * ‖w‖ ^ 2)) : ℝ) : ℂ))) (volume : Measure ℂ)
  simp only [norm_neg, neg_mul, smul_neg, integral_neg] at h1
  linear_combination (-1/2 : ℂ) * h1

/-! ## Product structure -/

section prod

variable {n : ℕ}

noncomputable def gfac (c : Fin n → ℝ) (i j k : Fin n) (w : ℂ) : ℂ :=
  (if k = i then w else 1) * (if k = j then star w else 1) *
    ((Real.exp (-(c k * ‖w‖ ^ 2)) : ℝ) : ℂ)

lemma prod_gfac (c : Fin n → ℝ) (i j : Fin n) (z : Fin n → ℂ) :
    ∏ k, gfac c i j k (z k) = z i * star (z j) * ((Real.exp (-∑ k, c k * ‖z k‖ ^ 2) : ℝ) : ℂ) := by
  unfold gfac
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), ← Complex.ofReal_prod,
    ← Real.exp_sum, Finset.sum_neg_distrib]

lemma int_gfac_ii (c : Fin n → ℝ) (hc : ∀ k, 0 ≤ c k) (i k : Fin n) :
    ∫ w, gfac c i i k w ∂standardCN
      = (((if k = i then ((1 + c k) ^ 2)⁻¹ else (1 + c k)⁻¹) : ℝ) : ℂ) := by
  unfold gfac
  by_cases hk : k = i
  · simp only [if_pos hk]
    have e : ∀ w : ℂ, w * star w * ((Real.exp (-(c k * ‖w‖ ^ 2)) : ℝ) : ℂ)
        = ((‖w‖ ^ 2 * Real.exp (-(c k * ‖w‖ ^ 2)) : ℝ) : ℂ) := by
      intro w
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    simp only [e]
    rw [integral_complex_ofReal, M1 (c k) (hc k)]
  · simp only [if_neg hk, one_mul]
    rw [integral_complex_ofReal, M0 (c k) (hc k)]

lemma int_gfac_ij (c : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    ∫ w, gfac c i j i w ∂standardCN = 0 := by
  unfold gfac
  simp only [if_neg hij, mul_one]
  exact zero_mom (c i)

lemma prodInt_diag' (c : Fin n → ℝ) (hc : ∀ k, 0 ≤ c k) (i : Fin n) :
    ∫ z, z i * star (z i) * ((Real.exp (-∑ k, c k * ‖z k‖ ^ 2) : ℝ) : ℂ) ∂vectorCN n
      = (((1 + c i)⁻¹ * ∏ k, (1 + c k)⁻¹ : ℝ) : ℂ) := by
  have hf : (fun z : Fin n → ℂ => z i * star (z i) * ((Real.exp (-∑ k, c k * ‖z k‖ ^ 2) : ℝ) : ℂ))
      = fun z => ∏ k, gfac c i i k (z k) := by
    funext z
    rw [prod_gfac]
  rw [hf]
  unfold vectorCN
  rw [integral_fintype_prod_eq_prod (gfac c i i)]
  simp only [int_gfac_ii c hc i]
  rw [← Complex.ofReal_prod]
  congr 1
  have h : ∀ k, (if k = i then ((1 + c k) ^ 2)⁻¹ else (1 + c k)⁻¹)
      = (if k = i then (1 + c k)⁻¹ else 1) * (1 + c k)⁻¹ := by
    intro k
    split_ifs
    · rw [sq, mul_inv]
    · rw [one_mul]
  rw [Finset.prod_congr rfl (fun k _ => h k), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _)]

lemma prodInt_off' (c : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    ∫ z, z i * star (z j) * ((Real.exp (-∑ k, c k * ‖z k‖ ^ 2) : ℝ) : ℂ) ∂vectorCN n = 0 := by
  have hf : (fun z : Fin n → ℂ => z i * star (z j) * ((Real.exp (-∑ k, c k * ‖z k‖ ^ 2) : ℝ) : ℂ))
      = fun z => ∏ k, gfac c i j k (z k) := by
    funext z
    rw [prod_gfac]
  rw [hf]
  unfold vectorCN
  rw [integral_fintype_prod_eq_prod (gfac c i j)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (int_gfac_ij c i j hij)

lemma prodInt_diag (t : ℝ) (ht : 0 ≤ t) (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (i : Fin n) :
    ∫ z, z i * star (z i) * ((Real.exp (-∑ k, t * lam k * ‖z k‖ ^ 2) : ℝ) : ℂ) ∂vectorCN n
      = (((1 + t * lam i)⁻¹ * ∏ k, (1 + t * lam k)⁻¹ : ℝ) : ℂ) :=
  prodInt_diag' (fun k => t * lam k) (fun k => mul_nonneg ht (hlam k)) i

lemma prodInt_off (t : ℝ) (lam : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    ∫ z, z i * star (z j) * ((Real.exp (-∑ k, t * lam k * ‖z k‖ ^ 2) : ℝ) : ℂ) ∂vectorCN n = 0 :=
  prodInt_off' (fun k => t * lam k) i j hij

/-! ## The denominator -/

noncomputable def Dn (lam : Fin n → ℝ) (z : Fin n → ℂ) : ℝ := 1 + ∑ k, lam k * ‖z k‖ ^ 2

lemma Dn_ge_one (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (z : Fin n → ℂ) : 1 ≤ Dn lam z := by
  unfold Dn
  have : 0 ≤ ∑ k, lam k * ‖z k‖ ^ 2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hlam k) (sq_nonneg _))
  linarith

lemma Dn_cont (lam : Fin n → ℝ) : Continuous (fun z : Fin n → ℂ => Dn lam z) := by
  unfold Dn
  exact continuous_const.add (continuous_finsetSum _
    (fun k _ => continuous_const.mul ((continuous_apply k).norm.pow 2)))

lemma denom_eq (lam : Fin n → ℝ) (z : Fin n → ℂ) :
    1 + ∑ k, star (z k) * ∑ l, Matrix.diagonal (fun k => (lam k : ℂ)) k l * z l
      = ((Dn lam z : ℝ) : ℂ) := by
  have h : ∀ k, star (z k) * ∑ l, Matrix.diagonal (fun k => (lam k : ℂ)) k l * z l
      = ((lam k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [Finset.sum_eq_single k]
    · rw [Matrix.diagonal_apply_eq, Complex.star_def, mul_left_comm, Complex.conj_mul',
        Complex.ofReal_mul, Complex.ofReal_pow]
    · intro b _ hb
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  unfold Dn
  rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]

lemma inv_as_int (d : ℝ) (hd : 0 < d) : ∫ t in Ioi (0:ℝ), Real.exp (-(t * d)) = d⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -d) (by linarith) 0
  have e : ∀ t : ℝ, Real.exp (-(t * d)) = Real.exp (-d * t) := fun t => by
    congr 1
    ring
  simp only [e]
  rw [h, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

lemma ent_int (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n) (z : Fin n → ℂ) :
    z i * star (z j) / ((Dn lam z : ℝ) : ℂ)
      = ∫ t in Ioi (0:ℝ), z i * star (z j) * ((Real.exp (-(t * Dn lam z)) : ℝ) : ℂ) := by
  rw [integral_const_mul, integral_complex_ofReal,
    inv_as_int _ (lt_of_lt_of_le one_pos (Dn_ge_one lam hlam z)), div_eq_mul_inv,
    Complex.ofReal_inv]

lemma entry_pt (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n) (z : Fin n → ℂ) :
    entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j z
      = ∫ t in Ioi (0:ℝ), z i * star (z j) * ((Real.exp (-(t * Dn lam z)) : ℝ) : ℂ) := by
  unfold entry
  rw [denom_eq]
  exact ent_int lam hlam i j z

lemma norm_bound (a b : ℂ) (t d : ℝ) (ht : 0 ≤ t) (hd : 1 ≤ d) :
    ‖a * star b * ((Real.exp (-(t * d)) : ℝ) : ℂ)‖ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * Real.exp (-t) := by
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : Real.exp (-(t * d)) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (by linarith : (0:ℝ) ≤ d - 1)])
  have h2 : ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    nlinarith [norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]
  exact mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)

lemma ent_bound (a b : ℂ) (d : ℝ) (hd : 1 ≤ d) :
    ‖a * star b / ((d : ℝ) : ℂ)‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h2 : ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    nlinarith [norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]
  calc ‖a‖ * ‖b‖ / d ≤ ‖a‖ * ‖b‖ := div_le_self (by positivity) hd
    _ ≤ _ := h2

lemma intB (i j : Fin n) :
    Integrable (fun z : Fin n → ℂ => ‖z i‖ ^ 2 + ‖z j‖ ^ 2) (vectorCN n) := by
  unfold vectorCN
  exact (integrable_comp_eval (μ := fun _ : Fin n => standardCN) (i := i) I1).add
    (integrable_comp_eval (μ := fun _ : Fin n => standardCN) (i := j) I1)

lemma ent_integrable (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n) :
    Integrable (fun z : Fin n → ℂ => z i * star (z j) / ((Dn lam z : ℝ) : ℂ)) (vectorCN n) := by
  refine (intB i j).mono' ?_ (Filter.Eventually.of_forall
    (fun z => ent_bound (z i) (z j) (Dn lam z) (Dn_ge_one lam hlam z)))
  exact (Continuous.div₀ ((continuous_apply i).mul (continuous_apply j).star)
    (Complex.continuous_ofReal.comp (Dn_cont lam))
    (fun z => Complex.ofReal_ne_zero.mpr
      (lt_of_lt_of_le one_pos (Dn_ge_one lam hlam z)).ne')).aestronglyMeasurable

lemma cont_F (lam : Fin n → ℝ) (i j : Fin n) :
    Continuous (Function.uncurry fun (z : Fin n → ℂ) (t : ℝ) =>
      z i * star (z j) * ((Real.exp (-(t * Dn lam z)) : ℝ) : ℂ)) := by
  have hD := Dn_cont lam
  show Continuous (fun p : (Fin n → ℂ) × ℝ =>
    p.1 i * star (p.1 j) * ((Real.exp (-(p.2 * Dn lam p.1)) : ℝ) : ℂ))
  refine Continuous.mul (Continuous.mul ?_ ?_) ?_
  · exact (continuous_apply i).comp continuous_fst
  · exact ((continuous_apply j).comp continuous_fst).star
  · exact Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_snd.mul (hD.comp continuous_fst)).neg))

lemma fubini_int (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n) :
    Integrable (Function.uncurry fun (z : Fin n → ℂ) (t : ℝ) =>
      z i * star (z j) * ((Real.exp (-(t * Dn lam z)) : ℝ) : ℂ))
      ((vectorCN n).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hG := (intB (n := n) i j).mul_prod (integrableOn_exp_neg_Ioi 0)
  refine hG.mono' (cont_F lam i j).aestronglyMeasurable ?_
  have hpos : ∀ᵐ p ∂((vectorCN n).prod (volume.restrict (Ioi (0:ℝ)))), p.2 ∈ Ioi (0:ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with p hp
  exact norm_bound (p.1 i) (p.1 j) p.2 (Dn lam p.1) (le_of_lt (Set.mem_Ioi.mp hp))
    (Dn_ge_one lam hlam p.1)

lemma exp_split (lam : Fin n → ℝ) (t : ℝ) (z : Fin n → ℂ) :
    Real.exp (-(t * Dn lam z)) = Real.exp (-t) * Real.exp (-∑ k, t * lam k * ‖z k‖ ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  unfold Dn
  have : ∑ k, t * lam k * ‖z k‖ ^ 2 = t * ∑ k, lam k * ‖z k‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [this]
  ring

lemma inner_diag (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (i : Fin n) (t : ℝ)
    (ht : t ∈ Ioi (0:ℝ)) :
    ∫ z, z i * star (z i) * ((Real.exp (-(t * Dn lam z)) : ℝ) : ℂ) ∂vectorCN n
      = ((Real.exp (-t) * ((1 + t * lam i)⁻¹ * ∏ k, (1 + t * lam k)⁻¹) : ℝ) : ℂ) := by
  have hFt : ∀ z : Fin n → ℂ, z i * star (z i) * ((Real.exp (-(t * Dn lam z)) : ℝ) : ℂ)
      = ((Real.exp (-t) : ℝ) : ℂ) *
        (z i * star (z i) * ((Real.exp (-∑ k, t * lam k * ‖z k‖ ^ 2) : ℝ) : ℂ)) := by
    intro z
    rw [exp_split, Complex.ofReal_mul]
    ring
  simp only [hFt]
  rw [integral_const_mul, prodInt_diag t (le_of_lt (Set.mem_Ioi.mp ht)) lam hlam i,
    ← Complex.ofReal_mul]

lemma inner_off (lam : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    ∫ z, z i * star (z j) * ((Real.exp (-(t * Dn lam z)) : ℝ) : ℂ) ∂vectorCN n = 0 := by
  have hFt : ∀ z : Fin n → ℂ, z i * star (z j) * ((Real.exp (-(t * Dn lam z)) : ℝ) : ℂ)
      = ((Real.exp (-t) : ℝ) : ℂ) *
        (z i * star (z j) * ((Real.exp (-∑ k, t * lam k * ‖z k‖ ^ 2) : ℝ) : ℂ)) := by
    intro z
    rw [exp_split, Complex.ofReal_mul]
    ring
  simp only [hFt]
  rw [integral_const_mul, prodInt_off t lam i j hij, mul_zero]

lemma part2 (n : ℕ) (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n) :
    Integrable (entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j) (vectorCN n) ∧
    (∫ z, entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j z ∂vectorCN n) = if i = j then
      ((∫ t in Ioi 0, Real.exp (-t) * ((1+t*lam i)⁻¹ * ∏ k, (1+t*lam k)⁻¹) : ℝ) : ℂ)
      else 0 := by
  have hent : entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j
      = fun z => z i * star (z j) / ((Dn lam z : ℝ) : ℂ) := by
    funext z
    unfold entry
    rw [denom_eq]
  constructor
  · rw [hent]
    exact ent_integrable lam hlam i j
  · simp only [entry_pt lam hlam i j]
    rw [integral_integral_swap (fubini_int lam hlam i j)]
    by_cases hij : i = j
    · rw [if_pos hij, ← hij, ← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => inner_diag lam hlam i t ht)
    · rw [if_neg hij]
      calc _ = ∫ t in Ioi (0:ℝ), (0:ℂ) :=
            setIntegral_congr_fun measurableSet_Ioi (fun t _ => inner_off lam i j hij t)
        _ = 0 := by simp

end prod

/-! ## Part 1: a non-integrable instance -/

noncomputable def Hrad (r : ℝ) : ℝ := Real.exp (-r ^ 2) / Real.pi * |r ^ 2 / (1 - r ^ 2)|

lemma key1 (w : ℂ) :
    w * star w / (1 + star w * (-1 * w)) = ((‖w‖ ^ 2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.star_def]
  have h2 : (starRingEnd ℂ) w * (-1 * w) = -((‖w‖ : ℂ) ^ 2) := by
    rw [← Complex.conj_mul']
    ring
  rw [h2, Complex.mul_conj']
  ring

lemma part1_bound (y : ℝ) (hy : y ∈ Ioc (1/2 : ℝ) 1) :
    ‖(y - 1)⁻¹‖ ≤ ‖16 * Real.pi * Real.exp 1 * (y * Hrad y)‖ := by
  rcases hy with ⟨hy1, hy2⟩
  rcases eq_or_lt_of_le hy2 with h | h
  · rw [h, sub_self, inv_zero, norm_zero]
    exact norm_nonneg _
  · have hpos : 0 < 1 - y := by linarith
    have hy0 : 0 < y := by linarith
    have hsq : 0 < 1 - y ^ 2 := by nlinarith
    have hE : 1 ≤ Real.exp 1 * Real.exp (-y ^ 2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hq : (0:ℝ) < y ^ 2 + y / 2 + 1 / 4 := by nlinarith
    have hy3 : (1/8 : ℝ) < y ^ 3 := by
      nlinarith [mul_pos (sub_pos.mpr hy1) hq]
    have hH : 16 * Real.pi * Real.exp 1 * (y * Hrad y)
        = 16 * (Real.exp 1 * Real.exp (-y ^ 2)) * y ^ 3 / (1 - y ^ 2) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      unfold Hrad
      rw [abs_of_nonneg (div_nonneg (sq_nonneg y) hsq.le)]
      calc 16 * Real.pi * Real.exp 1 * (y * (Real.exp (-y ^ 2) / Real.pi * (y ^ 2 / (1 - y ^ 2))))
          = 16 * (Real.exp 1 * Real.exp (-y ^ 2)) * y ^ 3 / (1 - y ^ 2) *
            (Real.pi * Real.pi⁻¹) := by ring
        _ = 16 * (Real.exp 1 * Real.exp (-y ^ 2)) * y ^ 3 / (1 - y ^ 2) := by
          rw [mul_inv_cancel₀ hpi, mul_one]
    have h16 : 1 + y ≤ 16 * (Real.exp 1 * Real.exp (-y ^ 2)) * y ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hE (le_of_lt (lt_trans (by norm_num) hy3) :
        (0:ℝ) ≤ y ^ 3)]
    have hkey : (1 - y)⁻¹ ≤ 16 * Real.pi * Real.exp 1 * (y * Hrad y) := by
      rw [hH, inv_eq_one_div, div_le_div_iff₀ hpos hsq]
      nlinarith [mul_le_mul_of_nonneg_left h16 hpos.le]
    calc ‖(y - 1)⁻¹‖ = (1 - y)⁻¹ := by
          rw [Real.norm_eq_abs, abs_inv, abs_of_neg (by linarith : y - 1 < 0), neg_sub]
      _ ≤ 16 * Real.pi * Real.exp 1 * (y * Hrad y) := hkey
      _ ≤ ‖16 * Real.pi * Real.exp 1 * (y * Hrad y)‖ := Real.le_norm_self _

lemma part1 : ¬ ∀ (n : ℕ) (_ : 0 < n) (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
    Integrable (entry Q i j) (vectorCN n) := by
  intro h
  have h1 := h 1 one_pos (Matrix.of fun _ _ => (-1 : ℂ)) 0 0
  have h2 : Integrable (fun w : ℂ => ((‖w‖ ^ 2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ)) standardCN := by
    have hmp := measurePreserving_funUnique standardCN (Fin 1)
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine h1.congr (Filter.Eventually.of_forall (fun z => ?_))
    have hz : (MeasurableEquiv.funUnique (Fin 1) ℂ) z = z 0 := rfl
    simp only [Function.comp_apply, hz, entry, Fin.sum_univ_one, Matrix.of_apply]
    exact key1 (z 0)
  have h3 : Integrable (fun w : ℂ => Hrad ‖w‖) volume := by
    rw [integrable_sCN] at h2
    refine h2.norm.congr (Filter.Eventually.of_forall (fun w => ?_))
    simp only [Hrad, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.exp (-‖w‖ ^ 2) / Real.pi)]
  have h5 : IntegrableOn (fun y : ℝ => y * Hrad y) (Ioi 0) := by
    have h4 := (integrable_fun_norm_addHaar (volume : Measure ℂ) (f := Hrad)).mp h3
    rw [Complex.finrank_real_complex] at h4
    simpa using h4
  have h6 : IntervalIntegrable (fun y : ℝ => y * Hrad y) volume (1/2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact h5.mono_set (fun y hy => by
      simp only [mem_Ioc, mem_Ioi] at hy ⊢
      linarith [hy.1])
  have h7 : IntervalIntegrable (fun y : ℝ => (y - 1)⁻¹) volume (1/2) 1 := by
    refine (h6.const_mul (16 * Real.pi * Real.exp 1)).mono_fun ?_ ?_
    · exact ((measurable_id.sub_const 1).inv).aestronglyMeasurable
    · rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
      exact ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => part1_bound y hy)
  rcases intervalIntegrable_sub_inv_iff.mp h7 with h8 | h8
  · norm_num at h8
  · exact h8 Set.right_mem_uIcc

end OMAPf

theorem OMA.solution : type_of% @OMA.S_mo_332393.main := by
  refine ⟨OMAPf.part1, ?_⟩
  intro n lam hlam i j
  exact OMAPf.part2 n lam hlam i j
