import OMAStatements.S_mo_392513

/- Crux. Define T k t = ∑' n : ℤ, (n : ℝ) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * t)
   for all k : ℕ and t : ℝ. Define H t = (T 0 t * T 4 t - 3 * T 2 t ^ 2) / 2.
   The weight-five transformation law is
   ∀ t : ℝ, 0 < t → H (1 / t) = t ^ 5 * H t.

   Differentiating the Gaussian summation formula twice gives the transformations
   of T 2 and T 4. Their lower moments cancel in H. The Mellin transform at s + 2
   then reflects about s = 1 / 2. -/

noncomputable section
open Filter Set Asymptotics MeasureTheory Real
open scoped Topology ComplexConjugate
open OMA.S_mo_392513

namespace GaussianProof

def term (k : ℕ) (t : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) ^ k * Real.exp (-π * n ^ 2 * t)

def T (k : ℕ) (t : ℝ) := ∑' n : ℤ, term k t n

def H (t : ℝ) := (T 0 t * T 4 t - 3 * T 2 t ^ 2) / 2

lemma summable_term (k : ℕ) {t : ℝ} (ht : 0 < t) : Summable (term k t) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 ht k).of_norm_bounded fun n => ?_
  simp only [term, norm_mul, norm_pow, Real.norm_eq_abs, Real.abs_exp, Int.cast_abs, mul_zero,
    zero_mul, sub_zero]
  apply le_of_eq
  congr 2
  ring

lemma hasDerivAt_T (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (T k) (-π * T (k + 2) t) t := by
  have ht' : t ∈ Ioi (t / 2) := by simp; linarith
  unfold T
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n x => term k x n)
    (g' := fun n x => -π * term (k + 2) x n)
    (((summable_term (k + 2) (half_pos ht)).mul_left (-π)).norm) isOpen_Ioi
    (isPreconnected_Ioi) ?_ ?_ ht' (summable_term k ht) ht'
  · intro n y _
    unfold term
    convert! (((hasDerivAt_id' y).const_mul (-π * (n : ℝ) ^ 2)).exp.const_mul
      ((n : ℝ) ^ k)) using 1
    ring
  · intro n y hy
    simp only [term, norm_mul, Real.norm_eq_abs, Real.abs_exp]
    change t / 2 < y at hy
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hy.le (by
      rw [neg_mul]
      exact neg_nonpos.mpr (by positivity))

lemma T0_inv {t : ℝ} (ht : 0 < t) : T 0 (1 / t) = √t * T 0 t := by
  have h := Real.tsum_exp_neg_mul_int_sq ht
  rw [← Real.sqrt_eq_rpow, one_div, ← div_eq_inv_mul] at h
  have h' := (eq_div_iff (Real.sqrt_pos.mpr ht).ne').mp h
  rw [mul_comm]
  unfold T term
  simp only [pow_zero, one_mul]
  convert! h'.symm using 2
  · funext n
    congr 1
    ring
  · apply tsum_congr
    intro n
    congr 1
    ring

lemma hasDerivAt_one_div (t : ℝ) (ht : 0 < t) : HasDerivAt (fun x : ℝ => 1 / x) (-1 / t ^ 2) t := by
  simpa only [zero_mul, one_mul, zero_sub] using!
    (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) ht.ne'

lemma T2_inv {t : ℝ} (ht : 0 < t) :
    T 2 (1 / t) = √t * (t / (2 * π) * T 0 t - t ^ 2 * T 2 t) := by
  have h := ((hasDerivAt_T 0 (one_div_pos.mpr ht)).comp t (hasDerivAt_one_div t ht)).unique
    (((Real.hasDerivAt_sqrt ht.ne').mul (hasDerivAt_T 0 ht)).congr_of_eventuallyEq
      (show T 0 ∘ (fun x : ℝ => 1 / x) =ᶠ[𝓝 t] _ from
        (eventually_gt_nhds ht).mono fun _ hx => T0_inv hx))
  norm_num only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat,
    Nat.reduceAdd, Nat.reduceSub, pow_one, mul_one] at h
  have hp := Real.pi_pos
  have hq := Real.sqrt_pos.mpr ht
  rw [show 1 / (2 * √t) = √t / (2 * t) by
    field_simp
    nlinarith [Real.sq_sqrt ht.le]] at h
  field_simp at h ⊢
  linear_combination h

lemma T4_inv {t : ℝ} (ht : 0 < t) :
    T 4 (1 / t) = √t * (3 * t ^ 2 / (4 * π ^ 2) * T 0 t - 3 * t ^ 3 / π * T 2 t + t ^ 4 * T 4 t) := by
  have hd := (Real.hasDerivAt_sqrt ht.ne').mul
    ((((hasDerivAt_id' t).div_const (2 * π)).mul (hasDerivAt_T 0 ht)).sub
      (((hasDerivAt_id' t).pow 2).mul (hasDerivAt_T 2 ht)))
  have h := ((hasDerivAt_T 2 (one_div_pos.mpr ht)).comp t (hasDerivAt_one_div t ht)).unique
    (hd.congr_of_eventuallyEq (show T 2 ∘ (fun x : ℝ => 1 / x) =ᶠ[𝓝 t] _ from
        (eventually_gt_nhds ht).mono fun _ hx => T2_inv hx))
  norm_num only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat,
    Nat.reduceAdd, Nat.reduceSub, pow_one, mul_one] at h
  have hp := Real.pi_pos
  have hq := Real.sqrt_pos.mpr ht
  rw [show 1 / (2 * √t) = √t / (2 * t) by
    field_simp
    nlinarith [Real.sq_sqrt ht.le]] at h
  field_simp at h ⊢
  linear_combination h

lemma H_inv {t : ℝ} (ht : 0 < t) : H (1 / t) = t ^ 5 * H t := by
  unfold H
  rw [T0_inv ht, T2_inv ht, T4_inv ht]
  have hp := Real.pi_pos
  field_simp
  ring_nf
  rw [Real.sq_sqrt ht.le]
  ring

lemma one_le_int_sq {n : ℤ} (h : n ≠ 0) : 1 ≤ (n : ℝ) ^ 2 := by
  exact_mod_cast (show (1 : ℤ) ≤ n ^ 2 from by have := sq_pos_of_ne_zero h; omega)

lemma term_nonneg (k : ℕ) (t : ℝ) (n : ℤ) : 0 ≤ term (2 * k) t n := by
  unfold term
  rw [pow_mul]
  positivity

lemma T_antitone (k : ℕ) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    T (2 * k) y ≤ T (2 * k) x := by
  apply (summable_term _ (hx.trans_le h)).tsum_le_tsum _ (summable_term _ hx)
  intro n
  unfold term
  rw [pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left h (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))

lemma one_le_T0 {t : ℝ} (ht : 0 < t) : 1 ≤ T 0 t := by
  simpa [term, T] using (summable_term 0 ht).le_tsum 0 (fun n _ => term_nonneg 0 t n)

-- At the fixed point, T 0 1 = 4π T 2 1. The zero term contributes one to T 0 1
-- and the remaining terms are bounded by T 2 1.
lemma T2_small : T 2 1 < 1 / 3 := by
  have hb : T 0 1 ≤ 1 + T 2 1 := by
    have hi : HasSum (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) 1 :=
      hasSum_ite_eq (0 : ℤ) (1 : ℝ)
    refine hasSum_le ?_ (summable_term 0 zero_lt_one).hasSum (hi.add (summable_term 2 zero_lt_one).hasSum)
    intro n
    by_cases hn : n = 0
    · simp [hn, term]
    simp only [term, if_neg hn, zero_add, pow_zero, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_int_sq hn)
  have h := T2_inv zero_lt_one
  rw [div_one, Real.sqrt_one, one_mul, one_pow, one_mul] at h
  have hp := Real.pi_pos
  field_simp at h
  by_contra! h'
  nlinarith [Real.pi_gt_three]

lemma H_pos_of_one_le {t : ℝ} (ht : 1 ≤ t) : 0 < H t := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h2 : 0 < T 2 t := (summable_term 2 ht').tsum_pos (term_nonneg 1 t) 1 (by
    simp [term, Real.exp_pos])
  have h24 : T 2 t ≤ T 4 t := by
    apply (summable_term 2 ht').tsum_le_tsum _ (summable_term 4 ht')
    intro n
    by_cases hn : n = 0
    · simp [term, hn]
    unfold term
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [one_le_int_sq hn]) (Real.exp_pos _).le
  have hb : T 2 t < 1 / 3 := lt_of_le_of_lt (T_antitone 1 zero_lt_one ht) T2_small
  unfold H
  nlinarith [mul_le_mul_of_nonneg_right (one_le_T0 ht') (h2.le.trans h24)]

lemma H_pos {t : ℝ} (ht : 0 < t) : 0 < H t := by
  rcases le_total 1 t with h | h
  · exact H_pos_of_one_le h
  have h' := H_pos_of_one_le ((le_div_iff₀ ht).mpr (by simpa using h) : 1 ≤ 1 / t)
  rw [H_inv ht] at h'
  exact pos_of_mul_pos_right h' (by positivity)

def K (t : ℝ) : ℂ := H t

lemma K_int : LocallyIntegrableOn K (Ioi 0) := by
  refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
  intro t ht
  have hc (j : ℕ) := (hasDerivAt_T j (show 0 < t from ht)).continuousAt
  unfold K H
  exact (Complex.continuous_ofReal.continuousAt.comp
    (((hc 0).mul (hc 4) |>.sub (continuousAt_const.mul ((hc 2).pow 2))).div_const 2)).continuousWithinAt

-- For t ≥ 1 each nonzero index contributes a factor at most exp (π - πt)
-- relative to its value at one. Positivity lets us discard the subtracted square.
lemma K_bound (r : ℝ) : (fun t => K t - 0) =O[atTop] (fun t : ℝ => t ^ r) := by
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO
  refine IsBigO.of_bound (T 0 1 * T 4 1 * Real.exp π) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h4 : T 4 t ≤ T 4 1 * Real.exp (π + -π * t) := by
    unfold T
    rw [← tsum_mul_right]
    apply (summable_term 4 ht').tsum_le_tsum _ ((summable_term 4 zero_lt_one).mul_right _)
    intro n
    by_cases hn : n = 0
    · simp [term, hn]
    unfold term
    rw [mul_assoc _ (Real.exp _) _, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    linarith only [mul_nonneg Real.pi_pos.le
      (mul_nonneg (sub_nonneg.mpr (one_le_int_sq hn)) (sub_nonneg.mpr ht))]
  rw [Real.exp_add] at h4
  have ha : T 0 t ≤ T 0 1 := T_antitone 0 zero_lt_one ht
  have hc : 0 ≤ T 4 t := tsum_nonneg (term_nonneg 2 t)
  have hh := mul_le_mul ha h4 hc (zero_le_one.trans (one_le_T0 zero_lt_one))
  rw [sub_zero, K, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (H_pos ht'),
    Real.norm_eq_abs, Real.abs_exp]
  unfold H
  nlinarith [mul_nonneg (zero_le_one.trans (one_le_T0 ht')) hc, sq_nonneg (T 2 t)]

-- The constant terms vanish at both ends of the functional equation.
def pair : WeakFEPair ℂ where
  f := K
  g := K
  k := 5
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := K_int
  hg_int := K_int
  hk := by norm_num
  hε := one_ne_zero
  h_feq := by
    intro t ht
    unfold K
    rw [H_inv (show 0 < t from ht)]
    simp [smul_eq_mul, Real.rpow_ofNat]
  hf_top := K_bound
  hg_top := K_bound

lemma strong : IsStrongFEPair pair := ⟨rfl, rfl⟩

def M (s : ℂ) := mellin K (s + 2)

lemma differentiable_M : Differentiable ℂ M := by
  have h := strong.differentiable_Λ
  rw [strong.Λ_eq] at h
  exact h.comp (differentiable_id.add_const (2 : ℂ))

lemma M_one_sub (s : ℂ) : M (1 - s) = M s := by
  have h := pair.functional_equation (s + 2)
  rw [strong.Λ_eq, strong.symm_Λ_eq] at h
  change mellin K (((5 : ℝ) : ℂ) - (s + 2)) = (1 : ℂ) • mellin K (s + 2) at h
  rw [one_smul, show ((5 : ℝ) : ℂ) - (s + 2) = 1 - s + 2 by push_cast; ring] at h
  exact h

lemma M_conj (s : ℂ) : M (conj s) = conj (M s) := by
  unfold M mellin
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ha : (t : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt (show 0 < t from ht))]
    exact Real.pi_pos.ne
  simp only [smul_eq_mul, K, map_mul, Complex.conj_ofReal]
  rw [show conj s + 2 - 1 = conj (s + 2 - 1) by simp [map_ofNat], Complex.cpow_conj _ _ ha,
    Complex.conj_ofReal]

-- At s = 2 the integrand is real and strictly positive on the whole positive ray.
lemma M_nonzero : M 2 ≠ 0 := by
  let f := fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) + 2 - 1) • K t
  have hi : Integrable f (volume.restrict (Ioi 0)) := (strong.hasMellin (2 + 2)).1
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 < (f t).re := by
    intro t ht
    change 0 < t at ht
    simp only [f, K, smul_eq_mul, show (2 : ℂ) + 2 - 1 = ((3 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (by positivity) (H_pos ht)
  suffices 0 < (M 2).re from fun h => by simp [h] at this
  change 0 < RCLike.re (∫ t in Ioi (0 : ℝ), f t)
  rw [← integral_re hi]
  refine (integral_pos_iff_support_of_nonneg_ae ?_ hi.re).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hp t ht).le
  · change 0 < (volume.restrict (Ioi (0 : ℝ))) (Function.support fun t => (f t).re)
    rw [Measure.restrict_apply' measurableSet_Ioi, inter_eq_right.mpr
      (show Ioi (0 : ℝ) ⊆ Function.support (fun t => (f t).re) from
        fun t ht => (hp t ht).ne'), Real.volume_Ioi]
    exact ENNReal.zero_lt_top

-- The lattice point z has squared length N z and quartic weight W z.
def N (z : ℤ × ℤ) := (z.1 ^ 2 + z.2 ^ 2).toNat
def W (z : ℤ × ℤ) : ℂ := ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4 / 4

lemma N_intCast (z : ℤ × ℤ) : (N z : ℤ) = z.1 ^ 2 + z.2 ^ 2 :=
  Int.toNat_of_nonneg (by positivity)

lemma N_realCast (z : ℤ × ℤ) : (N z : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
  exact_mod_cast N_intCast z

lemma W_of_N_zero {z : ℤ × ℤ} (hz : N z = 0) : W z = 0 := by
  have h := N_intCast z
  rw [hz, Nat.cast_zero] at h
  have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.2]
  have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1]
  simp [W, h1, h2]

lemma hasSum_monomial (j k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun z : ℤ × ℤ => (term j t z.1 : ℂ) * (term k t z.2 : ℂ))
      ((T j t : ℂ) * (T k t : ℂ)) := by
  have hp : HasSum (fun z : ℤ × ℤ => term j t z.1 * term k t z.2)
      (T j t * T k t) := (summable_term j ht).hasSum.mul (summable_term k ht).hasSum
        (summable_mul_of_summable_norm (f := term j t) (g := term k t)
          (summable_term j ht).norm (summable_term k ht).norm)
  simpa only [Complex.ofReal_mul] using (Complex.hasSum_ofReal.mpr hp)

lemma quartic (x y : ℂ) :
    (x + y * Complex.I) ^ 4 = x ^ 4 + y ^ 4 - 6 * x ^ 2 * y ^ 2 +
      4 * Complex.I * (x ^ 3 * y - x * y ^ 3) := by
  linear_combination (6 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 * Complex.I + y ^ 4 * (Complex.I ^ 2 - 1)) *
    Complex.I_sq

-- Separating the two coordinates makes the imaginary terms cancel as
-- T 3 t * T 1 t - T 1 t * T 3 t.
lemma K_sum (t : ℝ) (ht : 0 < t) :
    HasSum (fun z => W z * (Real.exp (-π * (N z : ℝ) * t) : ℂ)) (K t) := by
  have h := ((((hasSum_monomial 4 0 ht).add (hasSum_monomial 0 4 ht)).sub
    ((hasSum_monomial 2 2 ht).mul_left 6)).add
      (((hasSum_monomial 3 1 ht).sub (hasSum_monomial 1 3 ht)).mul_left
        (4 * Complex.I))).div_const 4
  convert! h using 1
  · funext z
    rw [N_realCast, show -π * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) * t =
        -π * (z.1 : ℝ) ^ 2 * t + -π * (z.2 : ℝ) ^ 2 * t by ring, Real.exp_add]
    simp only [W, quartic, term, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast]
    ring
  · unfold K H
    push_cast
    ring

-- Replacing the height of zero by one includes both axes in a product of two
-- convergent one-dimensional series for every real exponent greater than one.
def height (a : ℤ) : ℝ := if a = 0 then 1 else |(a : ℝ)|

lemma height_pos (a : ℤ) : 0 < height a := by
  by_cases h : a = 0
  · simp [height, h]
  simp [height, h]

lemma height_sum {r : ℝ} (hr : 1 < r) :
    Summable (fun a : ℤ => height a ^ (-r)) := by
  have hr' : -r ≠ 0 := by linarith
  refine ((Real.summable_abs_int_rpow hr).add
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable).congr fun a => ?_
  by_cases h : a = 0
  · simp [height, h, Real.zero_rpow hr']
  simp [height, h]

lemma height_le {z : ℤ × ℤ} (hz : N z ≠ 0) :
    height z.1 * height z.2 ≤ (N z : ℝ) := by
  have hn : 1 ≤ (N z : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  rw [N_realCast] at hn ⊢
  unfold height
  split_ifs with h1 h2 h2
  · simpa using hn
  · rw [h1, Int.cast_zero, one_mul]
    nlinarith [one_le_int_sq h2, sq_abs (z.2 : ℝ), sq_nonneg (|(z.2 : ℝ)| - 1)]
  · rw [h2, Int.cast_zero, mul_one]
    nlinarith [one_le_int_sq h1, sq_abs (z.1 : ℝ), sq_nonneg (|(z.1 : ℝ)| - 1)]
  · nlinarith [sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ), sq_nonneg (|(z.1 : ℝ)| - |(z.2 : ℝ)|)]

lemma W_norm (z : ℤ × ℤ) : ‖W z‖ = (N z : ℝ) ^ 2 / 4 := by
  rw [W, norm_div, norm_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.sq_norm]
  have h : Complex.normSq ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) = (N z : ℝ) := by
    rw [N_realCast, Complex.normSq_apply]
    simp [sq]
  rw [h]
  norm_num

lemma W_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z => ‖W z‖ / (N z : ℝ) ^ (s + 2).re) := by
  have hh := height_sum hs
  refine (summable_mul_of_summable_norm hh.norm hh.norm).of_nonneg_of_le
    (fun z => by positivity) ?_
  intro z
  by_cases hz : N z = 0
  · rw [W_of_N_zero hz, norm_zero, zero_div]
    have h1 := height_pos z.1
    have h2 := height_pos z.2
    positivity
  have hn : 0 < (N z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  rw [← Real.mul_rpow (height_pos _).le (height_pos _).le]
  apply le_trans _ (Real.rpow_le_rpow_of_nonpos (mul_pos (height_pos _) (height_pos _))
    (height_le hz) (by linarith : -s.re ≤ 0))
  rw [W_norm, Complex.add_re, Complex.re_ofNat, Real.rpow_add hn, Real.rpow_two,
    Real.rpow_neg hn.le]
  have := Real.rpow_pos_of_pos hn s.re
  field_simp
  norm_num

-- Group the lattice series by its squared length. Each fiber is exactly the
-- finite set used in gaussianCoeff, including the fiber over zero.
def shell (n : ℕ) : Finset (ℤ × ℤ) :=
  let coords := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (coords ×ˢ coords).filter (fun z => z.1 ^ 2 + z.2 ^ 2 = (n : ℤ))

lemma in_shell (n : ℕ) (z : ℤ × ℤ) : z ∈ shell n ↔ N z = n := by
  simp only [shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro h
    exact_mod_cast (N_intCast z).trans h.2
  · intro h
    have he : z.1 ^ 2 + z.2 ^ 2 = (n : ℤ) := (N_intCast z).symm.trans (congrArg Nat.cast h)
    refine ⟨?_, he⟩
    have hi (x : ℤ) : x ≤ x ^ 2 ∧ -x ≤ x ^ 2 := by
      rcases lt_trichotomy x 0 with hx | hx | hx
      · have : x ≤ -1 := by omega
        constructor <;> nlinarith
      · simp [hx]
      · have : 1 ≤ x := by omega
        constructor <;> nlinarith
    constructor <;> constructor <;> nlinarith [hi z.1, hi z.2]

lemma coeff_eq (n : ℕ) : gaussianCoeff n = (∑ z ∈ shell n, W z) / (n : ℂ) ^ 2 := by
  unfold gaussianCoeff shell W
  rw [← Finset.sum_div, div_div]

def D (s : ℂ) (z : ℤ × ℤ) := W z / (N z : ℂ) ^ (s + 2)

lemma D_sum {s : ℂ} (hs : 1 < s.re) : Summable (D s) := by
  refine (W_summable hs).of_norm_bounded fun z => le_of_eq ?_
  rw [D, norm_div]
  by_cases hz : N z = 0
  · simp [W_of_N_zero hz]
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hz)]

lemma D_fiber (s : ℂ) (n : ℕ) :
    (∑' z : N ⁻¹' {n}, D s z.val) = LSeries.term gaussianCoeff s n := by
  have he : N ⁻¹' {n} = (shell n : Set (ℤ × ℤ)) := by
    ext z
    simp [in_shell]
  rw [he, Finset.tsum_subtype' (shell n) (D s)]
  by_cases hn : n = 0
  · subst n
    rw [LSeries.term_zero]
    exact Finset.sum_eq_zero fun z hz => by simp [D, W_of_N_zero ((in_shell 0 z).mp hz)]
  rw [LSeries.term_of_ne_zero hn, coeff_eq, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [D, (in_shell n z).mp hz, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
    Complex.cpow_two, div_div, mul_comm _ ((n : ℂ) ^ 2)]

lemma D_hecke {s : ℂ} (hs : 1 < s.re) :
    HasSum (D s) (heckeSeries s) ∧ LSeriesHasSum gaussianCoeff s (heckeSeries s) := by
  have hd := (D_sum hs).hasSum
  have hg : HasSum (LSeries.term gaussianCoeff s) (∑' z, D s z) :=
    (hd.tsum_fiberwise N).congr_fun fun n => (D_fiber s n).symm
  have hp := (hasSum_nat_add_iff' 1).mpr hg
  simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero,
    LSeries.term_of_ne_zero (Nat.succ_ne_zero _)] at hp
  have he : heckeSeries s = ∑' z, D s z := hp.tsum_eq
  rw [he]
  exact ⟨hd, hg⟩

lemma M_series (s : ℂ) (hs : 1 < s.re) :
    M s = (π : ℂ) ^ (-(s + 2)) * Complex.Gamma (s + 2) * heckeSeries s := by
  have hp (z : ℤ × ℤ) : W z = 0 ∨ 0 < (N z : ℝ) := by
    rcases eq_or_ne (N z) 0 with h | h
    · exact Or.inl (W_of_N_zero h)
    · exact Or.inr (by exact_mod_cast Nat.pos_of_ne_zero h)
  have h := hasSum_mellin_pi_mul (q := fun z => (N z : ℝ)) (F := K) hp
    (show 0 < (s + 2).re by simp; linarith) (fun t ht => K_sum t ht) (W_summable hs)
  refine h.unique (((D_hecke hs).1.mul_left _).congr_fun ?_)
  intro z
  simp only [Complex.ofReal_natCast, D, mul_div_assoc]

-- Convolution with the constant sequence one gives the sum over divisors.
lemma product_sum (s : ℂ) (hs : 1 < s.re) :
    HasSum (productTerm s) (riemannZeta s * heckeSeries s) := by
  have h : HasSum (LSeries.term (LSeries.convolution gaussianCoeff 1) s)
      (heckeSeries s * riemannZeta s) := (D_hecke hs).2.convolution (LSeriesHasSum_one hs)
  have h' := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one, LSeries.term_zero, sub_zero, mul_comm] at h'
  refine h'.congr_fun fun n => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.convolution_def]
  simp only [Pi.one_apply, mul_one, productTerm]
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => gaussianCoeff a)]

-- On the right half-plane the real gamma factor is nonzero. Reflection
-- then gives conjugation symmetry everywhere, including zero and one.
lemma completed_eq_of_pos {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
  have hn : s ≠ 0 := fun h => by simp [h] at hs
  rw [riemannZeta_def_of_ne_zero hn, div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hs)]

lemma completed_conj_of_pos {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have ha : (π : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  rw [completed_eq_of_pos (by simpa using hs : 0 < (conj s).re), completed_eq_of_pos hs,
    riemannZeta_conj, Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, map_mul,
    show -conj s / 2 = conj (-s / 2) by simp [map_ofNat],
    Complex.cpow_conj _ _ ha, Complex.conj_ofReal,
    show conj s / 2 = conj (s / 2) by simp [map_ofNat], Complex.Gamma_conj]

lemma completed_conj (s : ℂ) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  by_cases h : 0 < s.re
  · exact completed_conj_of_pos h
  have h' : 0 < (1 - s).re := by simp; linarith
  simpa only [map_sub, map_one, completedRiemannZeta_one_sub] using completed_conj_of_pos h'

lemma meromorphicAt_completed (x : ℂ) : MeromorphicAt completedRiemannZeta x := by
  have h := (differentiable_completedZeta₀.analyticAt x).meromorphicAt
  have hi := MeromorphicAt.id x
  have ho := MeromorphicAt.const (1 : ℂ) x
  rw [show completedRiemannZeta = _ from funext completedRiemannZeta_eq]
  exact (h.sub (ho.div hi)).sub (ho.div (ho.sub hi))

def F (s : ℂ) := 2 * (π : ℂ) ^ 2 * completedRiemannZeta s * M s / ((s - 2) * (s + 1))

lemma F_mer : Meromorphic F := by
  intro x
  have hi := MeromorphicAt.id x
  have hm := (differentiable_M.analyticAt x).meromorphicAt
  exact (((MeromorphicAt.const (2 * (π : ℂ) ^ 2) x).mul (meromorphicAt_completed x)).mul hm).div
    ((hi.sub (MeromorphicAt.const 2 x)).mul (hi.add (MeromorphicAt.const 1 x)))

lemma F_symm (s : ℂ) : F s = star (F (star (1 - s))) := by
  change F s = conj (F (conj (1 - s)))
  unfold F
  rw [completed_conj, M_conj, completedRiemannZeta_one_sub, M_one_sub]
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply,
    map_add, map_sub, map_one, map_ofNat]
  ring

lemma pi_powers (s : ℂ) :
    (π : ℂ) ^ 2 * (π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-(s + 2)) =
      ((Real.rpow π (-(3 : ℝ) / 2) : ℝ) : ℂ) ^ s := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change _ = ((π ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) ^ s
  rw [← Complex.cpow_two, ← Complex.cpow_add _ _ hp, ← Complex.cpow_add _ _ hp,
    ← Complex.cpow_mul_ofReal_nonneg Real.pi_pos.le]
  congr 1
  push_cast
  ring

lemma F_eval (s : ℂ) (hs : 1 < s.re) (hs2 : s ≠ 2) :
    F s = gammaFactor s * ∑' n : ℕ, productTerm s n := by
  have h1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2 : s / 2 - 1 ≠ 0 := by
    intro h
    apply hs2
    linear_combination 2 * h
  have ha : Complex.Gamma (s / 2) = (s / 2 - 1) * Complex.Gamma (s / 2 - 1) := by
    simpa only [sub_add_cancel] using Complex.Gamma_add_one (s / 2 - 1) h2
  have hb : Complex.Gamma (s + 2) = (s + 1) * Complex.Gamma (s + 1) := by
    rw [show s + 2 = s + 1 + 1 by ring, Complex.Gamma_add_one _ h1]
  rw [F, (product_sum s hs).tsum_eq, completed_eq_of_pos (zero_lt_one.trans hs), Complex.Gammaℝ_def,
    M_series s hs, ha, hb, gammaFactor, ← pi_powers]
  apply (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr hs2) h1)).mpr
  ring

-- After cancelling the linear factor off the pole, G extends continuously to two.
lemma F_residue : ∃ r : ℂ, r ≠ 0 ∧
    Tendsto (fun s : ℂ => (s - 2) * F s) (𝓝[≠] (2 : ℂ)) (𝓝 r) := by
  let G (s : ℂ) := 2 * (π : ℂ) ^ 2 * completedRiemannZeta s * M s / (s + 1)
  have hz : completedRiemannZeta 2 ≠ 0 := by
    rw [completed_eq_of_pos (by norm_num : 0 < (2 : ℂ).re)]
    exact mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
      (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
  have hG : ContinuousAt G 2 := by
    have hc : ContinuousAt completedRiemannZeta 2 :=
      (differentiableAt_completedZeta (by norm_num) (by norm_num)).continuousAt
    exact ((continuousAt_const.mul hc).mul (differentiable_M.continuous.continuousAt)).div
      (continuousAt_id.add continuousAt_const) (by norm_num)
  refine ⟨G 2, ?_, (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  · have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (pow_ne_zero 2 hp)) hz) M_nonzero) (by norm_num)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h : s - 2 ≠ 0 := sub_ne_zero.mpr hs
    unfold G F
    rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ h]

end GaussianProof

end

open GaussianProof

theorem OMA.solution : type_of% @OMA.S_mo_392513.main := by
  exact ⟨M, differentiable_M, M_nonzero, M_series, F_mer, F_symm,
    fun s hs => (product_sum s hs).summable.norm, F_eval, F_residue⟩
