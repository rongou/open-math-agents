import OMAStatements.S_mo_380801
/- References:
Walter Rudin, Some theorems on Fourier coefficients (1959), https://doi.org/10.1090/S0002-9939-1959-0116184-5
Harold S. Shapiro, Extremal problems for polynomials and power series (1951), https://dspace.mit.edu/handle/1721.1/12198
MCS, The Cauchy Transform and convergence of Fourier-Stieltjes transforms (2021), https://mathoverflow.net/questions/380801
-/

-- Problem: mo-380801 (statement written in this run, statements/mo-380801.lean)
-- Credit: @julianibarz

open MeasureTheory Filter Topology
open scoped BigOperators

namespace OMA.MO380801

open OMA.S_mo_380801

private lemma charContinuous (n : ℤ) : Continuous (char n) := by
  unfold char
  fun_prop

private lemma charNorm (n : ℤ) (t : ℝ) : ‖char n t‖ = 1 := by
  simp [char, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private noncomputable def rsCoeff : ℕ → ℕ → Bool → ℂ
  | 0, _, _ => 1
  | k + 1, n, second =>
      if n < 2 ^ k then rsCoeff k n false
      else if second then -rsCoeff k (n - 2 ^ k) true else rsCoeff k (n - 2 ^ k) true

private lemma rsCoeffSq (k n : ℕ) (second : Bool) : rsCoeff k n second ^ 2 = 1 := by
  induction k generalizing n second with
  | zero => simp [rsCoeff]
  | succ k ih =>
      simp only [rsCoeff]
      split_ifs <;> simp [ih]

private lemma rsCoeffNorm (k n : ℕ) (second : Bool) : ‖rsCoeff k n second‖ = 1 := by
  induction k generalizing n second with
  | zero => simp [rsCoeff]
  | succ k ih =>
      simp only [rsCoeff]
      split_ifs <;> simp [ih]

private lemma rsCoeffStable {k l n : ℕ} (hkl : k ≤ l) (hn : n < 2 ^ k) :
    rsCoeff l n false = rsCoeff k n false := by
  induction hkl with
  | refl => rfl
  | @step l hkl ih =>
      have hpow : (2 : ℕ) ^ k ≤ 2 ^ l := pow_le_pow_right₀ (by decide) hkl
      simpa only [rsCoeff, if_pos (hn.trans_le hpow)] using ih

private lemma rsPrefix {k n : ℕ} (hn : n < 2 ^ k) :
    rsCoeff n n false = rsCoeff k n false := by
  rcases le_total k n with h | h
  · exact rsCoeffStable h hn
  · exact (rsCoeffStable h (Nat.lt_two_pow_self (n := n))).symm

private noncomputable def rsPoly (k : ℕ) (second : Bool) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (2 ^ k), rsCoeff k n second * z ^ n

private lemma rsStep (k : ℕ) (second : Bool) (z : ℂ) :
    rsPoly (k + 1) second z =
      rsPoly k false z + (if second then -(z ^ (2 ^ k) * rsPoly k true z)
        else z ^ (2 ^ k) * rsPoly k true z) := by
  unfold rsPoly
  rw [pow_succ, mul_two, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    rw [rsCoeff, if_pos (Finset.mem_range.mp hn)]
  · have hshift (n : ℕ) : rsCoeff (k + 1) (2 ^ k + n) second * z ^ (2 ^ k + n) =
          if second then -(z ^ (2 ^ k) * (rsCoeff k n true * z ^ n))
            else z ^ (2 ^ k) * (rsCoeff k n true * z ^ n) := by
      rw [rsCoeff, if_neg (by omega : ¬2 ^ k + n < 2 ^ k), pow_add]
      rw [show 2 ^ k + n - 2 ^ k = n by omega]
      cases second <;> simp <;> ring
    simp_rw [hshift]
    cases second <;> simp [Finset.mul_sum, Finset.sum_neg_distrib]

private lemma rsEnergy (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖rsPoly k false z‖ ^ 2 + ‖rsPoly k true z‖ ^ 2 = 2 * (2 : ℝ) ^ k := by
  induction k with
  | zero => simp [rsPoly, rsCoeff]; norm_num
  | succ k ih =>
      rw [rsStep, rsStep]
      simp only [Bool.false_eq_true, if_false, if_true, ← sub_eq_add_neg]
      rw [parallelogram_law_with_norm ℂ, norm_mul, norm_pow, hz, one_pow, one_mul, ih]
      rw [pow_succ]
      ring

private noncomputable def weight (n : ℕ) : ℝ :=
  (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹

private lemma weightPos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private lemma weightLeOne (n : ℕ) : weight n ≤ 1 := by
  have h : 1 ≤ Real.sqrt (Real.sqrt ((n : ℝ) + 1)) := by
    have h' : (1 : ℝ) ≤ n + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h')
  simpa [weight] using (inv_le_inv₀
    (by positivity : 0 < Real.sqrt (Real.sqrt ((n : ℝ) + 1)))
    (by positivity : (0 : ℝ) < 1)).2 h

private lemma weightEventually {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ n ≥ M, weight n ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (ε⁻¹ ^ 4)
  refine ⟨M, fun n hn => ?_⟩
  have hs : ε⁻¹ ≤ Real.sqrt (Real.sqrt ((n : ℝ) + 1)) := by
    apply (Real.le_sqrt (by positivity) (Real.sqrt_nonneg _)).2
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    rw [← pow_mul]
    have hcast : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h := (inv_le_inv₀
    (by positivity : 0 < Real.sqrt (Real.sqrt ((n : ℝ) + 1)))
    (by positivity : 0 < ε⁻¹)).2 hs
  simpa [weight] using h

private noncomputable def a (n : ℕ) : ℂ := rsCoeff n n false * (weight n : ℂ)

private lemma normA (n : ℕ) : ‖a n‖ = weight n := by
  simp [a, rsCoeffNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weightPos n)]

private lemma rsWeightedSum (k : ℕ) :
    ∑ n ∈ Finset.range (2 ^ k), rsCoeff k n false * a n =
      ((∑ n ∈ Finset.range (2 ^ k), weight n : ℝ) : ℂ) := by
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  rw [a, rsPrefix (Finset.mem_range.mp hn), ← mul_assoc, ← pow_two, rsCoeffSq, one_mul]

private lemma rsMomentBound {ν : Measure ℝ} {h : ℝ → ℂ} (hh : Integrable h ν)
    (hrep : ∀ n : ℕ, a n = ∫ t, char (n : ℤ) t * h t ∂ν)
    (k : ℕ) {B : ℝ} (hB : ∀ t : ℝ, ‖rsPoly k false (char 1 t)‖ ≤ B)
    (hchar : ∀ (n : ℕ) t, char (n : ℤ) t = char 1 t ^ n) :
    (∑ n ∈ Finset.range (2 ^ k), weight n) ≤ B * ∫ t, ‖h t‖ ∂ν := by
  have hint (n : ℕ) : Integrable (fun t => char (n : ℤ) t * h t) ν :=
    hh.norm.mono' ((charContinuous _).aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (ae_of_all _ fun t => by rw [norm_mul, charNorm, one_mul])
  have heq : (∫ t, rsPoly k false (char 1 t) * h t ∂ν) =
      ∑ n ∈ Finset.range (2 ^ k), rsCoeff k n false * a n := by
    simp only [rsPoly, ← hchar, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun n _ => (hint n).const_mul _)]
    exact Finset.sum_congr rfl fun n _ => by rw [integral_const_mul, ← hrep]
  have hc : Continuous (fun t => rsPoly k false (char 1 t)) := by
    unfold rsPoly
    exact continuous_finsetSum _ fun n _ =>
      continuous_const.mul ((charContinuous 1).pow n)
  have hb (t : ℝ) : ‖rsPoly k false (char 1 t) * h t‖ ≤ B * ‖h t‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB t) (norm_nonneg _)
  have hi : Integrable (fun t => rsPoly k false (char 1 t) * h t) ν :=
    (hh.norm.const_mul B).mono' (hc.aestronglyMeasurable.mul hh.aestronglyMeasurable) (ae_of_all _ hb)
  calc
    _ = ‖(∫ t, rsPoly k false (char 1 t) * h t ∂ν)‖ := by
      rw [heq, rsWeightedSum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact Finset.sum_nonneg fun n _ => (weightPos n).le
    _ ≤ ∫ t, ‖rsPoly k false (char 1 t) * h t‖ ∂ν :=
      norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [← integral_const_mul]
      exact integral_mono hi.norm (hh.norm.const_mul B) hb

private lemma noMoments {ν : Measure ℝ} {h : ℝ → ℂ} (hh : Integrable h ν)
    (hrep : ∀ n : ℕ, a n = ∫ t, char (n : ℤ) t * h t ∂ν)
    (hchar : ∀ (n : ℕ) t, char (n : ℤ) t = char 1 t ^ n) : False := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * ∫ t, ‖h t‖ ∂ν) (by norm_num : (1 : ℝ) < 2)
  let k := 4 * j
  let b := (2 : ℝ) ^ j
  have hb : 0 < b := by dsimp [b]; positivity
  have hk : ((2 ^ k : ℕ) : ℝ) = b ^ 4 := by
    simp only [k, b, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm, pow_mul]
  have hP (t : ℝ) : ‖rsPoly k false (char 1 t)‖ ≤ 2 * b ^ 2 := by
    have he := rsEnergy k (charNorm 1 t)
    have hp : (2 : ℝ) ^ k = b ^ 4 := by exact_mod_cast hk
    rw [hp] at he
    apply le_of_not_gt
    intro hgt
    have hs := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ 2 * b ^ 2) (by decide : 2 ≠ 0)
    nlinarith [sq_nonneg ‖rsPoly k true (char 1 t)‖, show 0 ≤ b ^ 4 by positivity]
  have hw (n : ℕ) (hn : n ∈ Finset.range (2 ^ k)) : b⁻¹ ≤ weight n := by
    have hn' : (n : ℝ) + 1 ≤ b ^ 4 := by
      rw [← hk]
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn)
    have hs := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hn')
    have hsq : Real.sqrt (Real.sqrt (b ^ 4)) = b := by
      rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq hb.le]
    rw [hsq] at hs
    exact (inv_le_inv₀ hb (by positivity)).2 hs
  have hlower : b ^ 3 ≤ ∑ n ∈ Finset.range (2 ^ k), weight n := by
    calc
      b ^ 3 = (∑ _n ∈ Finset.range (2 ^ k), b⁻¹) := by
        simp [hk]
        field_simp
      _ ≤ _ := Finset.sum_le_sum hw
  have hle := hlower.trans (rsMomentBound hh hrep k hP hchar)
  change 2 * (∫ t, ‖h t‖ ∂ν) < b at hj
  have hstrict := mul_lt_mul_of_pos_right hj (show 0 < b ^ 2 by positivity)
  nlinarith only [hle, hstrict]

private lemma charFormula (n : ℤ) (t : ℝ) :
    char n t = Complex.exp (((n : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I))) * (t : ℂ)) := by
  unfold char
  congr 1
  ring

private lemma charZero (t : ℝ) : char 0 t = 1 := by
  simp [charFormula]

private lemma charMul (n m : ℤ) (t : ℝ) : char n t * char m t = char (n + m) t := by
  simp only [charFormula, ← Complex.exp_add, Int.cast_add]
  congr 1
  ring

private lemma charNatMul (d : ℤ) (k : ℕ) (t : ℝ) :
    char (d * (k : ℤ)) t = char d t ^ k := by
  simp only [charFormula, Int.cast_mul, Int.cast_natCast, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma charIntegral (n : ℤ) :
    (∫ t in (0 : ℝ)..1, char n t) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst n
    simp [charZero]
  · have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hA : (n : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I)) ≠ 0 := by
      exact mul_ne_zero (Int.cast_ne_zero.mpr hn)
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero))
    simp_rw [charFormula]
    rw [integral_exp_mul_complex hA]
    have hexp : Complex.exp ((n : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I))) = 1 := by
      simpa only [Int.cast_neg, neg_mul, mul_neg] using Complex.exp_int_mul_two_pi_mul_I (-n)
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero,
      hexp, sub_self, zero_div]

private noncomputable def unitMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance unitMeasureFinite : IsFiniteMeasure unitMeasure := by
  constructor
  simp [unitMeasure, Real.volume_Ioc]

private lemma unitMeasureMass : unitMeasure Set.univ = 1 := by
  simp [unitMeasure, Real.volume_Ioc]

private lemma charIntUnit (n : ℤ) :
    (∫ t, char n t ∂unitMeasure) = if n = 0 then 1 else 0 := by
  change (∫ t in Set.Ioc (0 : ℝ) 1, char n t) = _
  rw [← intervalIntegral.integral_of_le (f := char n) (by norm_num : (0 : ℝ) ≤ 1)]
  exact charIntegral n

private lemma geomIntegral (l d : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ t in (0 : ℝ)..1, char l t / (1 - char d t * z)) =
      ∑' k : ℕ, if l + d * (k : ℤ) = 0 then z ^ k else 0 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ t, char l t / (1 - char d t * z) ∂unitMeasure) = _
  let F (k : ℕ) (t : ℝ) := char l t * ((char d t * z) ^ k)
  have hn (k : ℕ) (t : ℝ) : ‖F k t‖ = ‖z‖ ^ k := by
    simp [F, norm_pow, charNorm]
  have hcont (k : ℕ) : Continuous (F k) :=
    (charContinuous l).mul (((charContinuous d).mul continuous_const).pow k)
  have hF (k : ℕ) : Integrable (F k) unitMeasure :=
    (integrable_const (‖z‖ ^ k)).mono' (hcont k).aestronglyMeasurable
      (ae_of_all _ fun t => (hn k t).le)
  have hsum : Summable fun k => ∫ t, ‖F k t‖ ∂unitMeasure := by
    simp_rw [hn, integral_const]
    simpa only [Measure.real_def, unitMeasureMass, ENNReal.toReal_one, one_smul] using
      summable_geometric_of_lt_one (norm_nonneg z) hz
  have heq (t : ℝ) : char l t / (1 - char d t * z) = ∑' k : ℕ, F k t := by
    rw [div_eq_mul_inv]
    have hlt : ‖char d t * z‖ < 1 := by simpa [norm_mul, charNorm] using hz
    exact ((hasSum_geometric_of_norm_lt_one hlt).mul_left (char l t)).tsum_eq.symm
  simp_rw [heq]
  rw [← integral_tsum_of_summable_integral_norm hF hsum]
  apply tsum_congr
  intro k
  have hterm (t : ℝ) : F k t = char (l + d * (k : ℤ)) t * z ^ k := by
    change char l t * ((char d t * z) ^ k) = _
    rw [mul_pow, ← mul_assoc, ← charNatMul, charMul]
  simp_rw [hterm, integral_mul_const, charIntUnit]
  split_ifs <;> simp

private lemma noPole (d : ℤ) {z : ℂ} (hz : ‖z‖ ≠ 1) (t : ℝ) :
    1 - char d t * z ≠ 0 := by
  intro he
  have he' := congrArg norm (sub_eq_zero.mp he)
  simp [charNorm] at he'
  exact hz he'.symm

private lemma kernelContinuous (l d : ℤ) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    Continuous (fun t => char l t / (1 - char d t * z)) :=
  (charContinuous l).div (continuous_const.sub ((charContinuous d).mul continuous_const))
    (noPole d hz)

private lemma monomialInterior (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ t in (0 : ℝ)..1, char (-(n : ℤ)) t / (1 - char 1 t * z)) = z ^ n := by
  rw [geomIntegral (-(n : ℤ)) 1 hz, tsum_eq_single n]
  · simp
  · intro k hkn
    rw [if_neg]
    rw [one_mul]
    omega

private lemma monomialExterior (n : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    (∫ t in (0 : ℝ)..1, char (-(n : ℤ)) t / (1 - char 1 t * z)) = 0 := by
  have hzinv : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hz0 : z ≠ 0 := by
    intro he
    norm_num [he] at hz
  have heq (t : ℝ) : char (-(n : ℤ)) t / (1 - char 1 t * z) =
      char (-(n : ℤ)) t - char (-(n : ℤ)) t / (1 - char (-1) t * z⁻¹) := by
    have hprod : char 1 t * char (-1) t = 1 := by
      rw [charMul, show (1 : ℤ) + (-1) = 0 by norm_num, charZero]
    have ha : char 1 t ≠ 0 := by
      intro he
      simp [he] at hprod
    have hb : char (-1) t = (char 1 t)⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hi : (char 1 t)⁻¹ * z⁻¹ = (char 1 t * z)⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    rw [hb, hi]
    set A := char 1 t * z
    have hA : A ≠ 0 := mul_ne_zero ha hz0
    have hA1 : 1 - A ≠ 0 := noPole 1 hz.ne' t
    have hA1' : A - 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hA1))
    have hfrac : 1 - A⁻¹ = (A - 1) / A := by field_simp
    rw [hfrac, div_div_eq_mul_div]
    field_simp [hA1, hA1']
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_sub ((charContinuous _).intervalIntegrable _ _)
    ((kernelContinuous _ _ hzinv.ne).intervalIntegrable _ _),
    charIntegral, geomIntegral _ _ hzinv, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [if_neg]
    have : 0 < (k : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    omega

private noncomputable def density (b : ℕ → ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, b j * char (-(j : ℤ)) t

private lemma densityMemLp (b : ℕ → ℂ) (m : ℕ) (p : ENNReal) :
    MemLp (density b m) p unitMeasure := by
  have hc : Continuous (density b m) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (charContinuous _)
  apply MemLp.of_bound hc.aestronglyMeasurable (∑ j ∈ Finset.range m, ‖b j‖)
  filter_upwards [] with t
  exact (norm_sum_le _ _).trans (by simp [charNorm])

private lemma densityCoeff (b : ℕ → ℂ) (m : ℕ) (n : ℤ) :
    coeff (density b m) n = if n ∈ (Finset.range m).image (fun k : ℕ => (k : ℤ))
      then b n.toNat else 0 := by
  unfold coeff density
  have hterm (j : ℕ) (t : ℝ) :
      char n t * (b j * char (-(j : ℤ)) t) = b j * char (n + -(j : ℤ)) t := by
    rw [← charMul]
    ring
  simp_rw [Finset.mul_sum, hterm]
  rw [intervalIntegral.integral_finsetSum (f := fun j t => b j * char (n + -(j : ℤ)) t)
    (fun j _ => (continuous_const.mul (charContinuous _)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, charIntegral]
  classical
  by_cases hn : ∃ k : ℕ, k ∈ Finset.range m ∧ (k : ℤ) = n
  · obtain ⟨k, hk, rfl⟩ := hn
    rw [if_pos (Finset.mem_image.mpr ⟨k, hk, rfl⟩), Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      rw [if_neg (by omega), mul_zero]
    · exact fun h => (h hk).elim
  · rw [if_neg (fun h => hn (Finset.mem_image.mp h))]
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (fun h => hn ⟨j, hj, by omega⟩), mul_zero]

private lemma densityCauchy (b : ℕ → ℂ) (m : ℕ) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    cauchyT 1 (density b m) z =
      ∑ j ∈ Finset.range m, b j * ∫ t in (0 : ℝ)..1, char (-(j : ℤ)) t / (1 - char 1 t * z) := by
  unfold cauchyT density
  simp only [Complex.ofReal_one, Complex.cpow_one]
  simp_rw [Finset.sum_div, mul_div_assoc]
  rw [intervalIntegral.integral_finsetSum
    (f := fun j t => b j * (char (-(j : ℤ)) t / (1 - char 1 t * z)))
    (fun j _ => (continuous_const.mul (kernelContinuous _ 1 hz)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]

private lemma densityInterior (b : ℕ → ℂ) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    cauchyT 1 (density b m) z = ∑ j ∈ Finset.range m, b j * z ^ j := by
  rw [densityCauchy _ _ _ hz.ne]
  simp_rw [monomialInterior _ hz]

private lemma densityExterior (b : ℕ → ℂ) (m : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    cauchyT 1 (density b m) z = 0 := by
  rw [densityCauchy _ _ _ hz.ne']
  simp_rw [monomialExterior _ hz, mul_zero, Finset.sum_const_zero]


private noncomputable def limitCoeff (n : ℤ) : ℂ :=
  if 0 ≤ n then a n.toNat else 0

private lemma uniformCoeffs (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖limitCoeff n - coeff (density a m) n‖ ≤ ε := by
  obtain ⟨M, hM⟩ := weightEventually hε
  refine ⟨M, fun m hm n => ?_⟩
  rw [densityCoeff]
  split_ifs with hmem
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
    simpa [limitCoeff] using hε.le
  · by_cases hn : 0 ≤ n
    · have hnm : m ≤ n.toNat := by
        apply le_of_not_gt
        intro hlt
        exact hmem (Finset.mem_image.mpr ⟨n.toNat, Finset.mem_range.mpr hlt, Int.toNat_of_nonneg hn⟩)
      rw [limitCoeff, if_pos hn, sub_zero, normA]
      exact hM n.toNat (hm.trans hnm)
    · simpa [limitCoeff, hn] using hε.le

private lemma uniformInterior (K : Set ℂ) (hK : IsCompact K)
    (hsubset : K ⊆ Metric.ball 0 1) :
    TendstoUniformlyOn (fun m z => cauchyT 1 (density a m) z)
      (fun z => ∑' n : ℕ, a n * z ^ n) atTop K := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne (continuous_norm.continuousOn)
    have hz (z : ℂ) (h : z ∈ K) : ‖z‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hsubset h
    have hsum : TendstoUniformlyOn (fun m z => ∑ n ∈ Finset.range m, a n * z ^ n)
        (fun z => ∑' n : ℕ, a n * z ^ n) atTop K := by
      apply tendstoUniformlyOn_tsum_nat (summable_geometric_of_lt_one (norm_nonneg _) (hz z₀ hz₀))
      intro n z hzK
      rw [norm_mul, norm_pow, normA]
      calc
        _ ≤ ‖z‖ ^ n := mul_le_of_le_one_left (by positivity) (weightLeOne n)
        _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (isMaxOn_iff.mp hmax z hzK) n
    exact hsum.congr (Eventually.of_forall fun m z hzK => (densityInterior a m (hz z hzK)).symm)
  · exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun m z hz => (hne ⟨z, hz⟩).elim

private lemma uniformExterior (K : Set ℂ) (hsubset : K ⊆ {z : ℂ | 1 < ‖z‖}) :
    TendstoUniformlyOn (fun m z => cauchyT 1 (density a m) z) (fun _ => 0) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    Eventually.of_forall fun m z hz => ?_
  simpa [densityExterior a m (hsubset hz)] using hε

end OMA.MO380801

open OMA.MO380801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380801.main) := by
  intro h
  obtain ⟨ν, hν, _, hint, hrep⟩ := h 1 2 (density a) limitCoeff
    (fun z => ∑' n : ℕ, a n * z ^ n) (fun _ => 0) (by norm_num) (by norm_num)
    (fun m => densityMemLp a m _) uniformInterior (fun K _ => uniformExterior K) uniformCoeffs
  exact noMoments hint (fun n => by simpa [limitCoeff] using hrep (n : ℤ))
    (fun n t => by simpa using charNatMul 1 n t)

