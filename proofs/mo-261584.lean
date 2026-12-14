import OMAStatements.S_mo_261584
import Mathlib

open OMA.S_mo_261584
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace Lattice261584

noncomputable def avg {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card X

lemma count_pos (X : Type) [Fintype X] [Nonempty X] : 0 < (Fintype.card X : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma avg_const {X : Type} [Fintype X] [Nonempty X] (z : ℝ) :
    avg (fun _ : X => z) = z := by
  simp [avg, nsmul_eq_mul, (count_pos X).ne']

lemma avg_add {X : Type} [Fintype X] (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

lemma avg_sub {X : Type} [Fintype X] (f g : X → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, sum_sub_distrib, sub_div]

lemma avg_mul {X : Type} [Fintype X] (z : ℝ) (f : X → ℝ) :
    avg (fun x => z * f x) = z * avg f := by
  rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_neg {X : Type} [Fintype X] (f : X → ℝ) :
    avg (fun x => -f x) = -avg f := by
  simp [avg, neg_div]

lemma avg_equiv {X : Type} [Fintype X] (e : X ≃ X) (f : X → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [e.sum_comp]

lemma avg_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℝ) (g : Y → ℝ) :
    avg (fun p : X × Y => f p.1 * g p.2) = avg f * avg g := by
  simp [avg, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, div_mul_div_comm]

noncomputable def dot {k : ℕ} (z : Fin k → ℤ) (t : Fin k → ℝ) : ℝ :=
  ∑ j, (z j : ℝ) * t j

noncomputable def phi {X : Type} [Fintype X] {k : ℕ}
    (Z : X → Fin k → ℤ) (t : Fin k → ℝ) : ℝ :=
  avg (fun x => Real.cos (dot (Z x) t))

noncomputable def box (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi (fun _ => Icc (-Real.pi) Real.pi)

lemma box_compact (k : ℕ) : IsCompact (box k) := by
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

lemma dot_scale {k : ℕ} (z : Fin k → ℤ) (r : ℝ) (t : Fin k → ℝ) :
    dot z (r • t) = r * dot z t := by
  simp only [dot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma phi_cont {X : Type} [Fintype X] {k : ℕ} (Z : X → Fin k → ℤ) :
    Continuous (phi Z) := by
  unfold phi avg dot
  fun_prop

lemma cos_limit (y : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.cos (y / Real.sqrt n) - 1))
      atTop (𝓝 (-y^2 / 2)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hn
  have hb : ∀ᶠ n : ℕ in atTop, |y| + 1 ≤ Real.sqrt n := hr.eventually_ge_atTop _
  have he : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ) * (Real.cos (y / Real.sqrt n) - 1) - (-y^2 / 2)‖ ≤
        |y|^4 * (5 / 96) / (n : ℝ) := by
    filter_upwards [hb] with n hn'
    have hs : 0 < Real.sqrt (n : ℝ) := by linarith [abs_nonneg y]
    have hsq : Real.sqrt (n : ℝ)^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hnp : 0 < (n : ℝ) := hsq ▸ pow_pos hs 2
    have hsmall : |y / Real.sqrt n| ≤ 1 := by
      rw [abs_div, abs_of_pos hs, div_le_one hs]
      linarith
    have h := mul_le_mul_of_nonneg_left (Real.cos_bound hsmall) hnp.le
    have hy : (y / Real.sqrt n)^2 * (n : ℝ) = y^2 := by
      rw [div_pow, hsq]
      field_simp
    have hy' : (n : ℝ) * (|y / Real.sqrt n|^4 * (5 / 96)) =
        |y|^4 * (5 / 96) / (n : ℝ) := by
      rw [abs_div, abs_of_pos hs, div_pow, show Real.sqrt (n : ℝ)^4 = (n : ℝ)^2 by
        rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hsq]]
      field_simp
    rw [hy'] at h
    rw [Real.norm_eq_abs, show (n : ℝ) * (Real.cos (y / Real.sqrt n) - 1) - (-y^2 / 2) =
      (n : ℝ) * (Real.cos (y / Real.sqrt n) - (1 - (y / Real.sqrt n)^2 / 2)) by nlinarith only [hy],
      abs_mul, abs_of_pos hnp]
    exact h
  have hz : Tendsto (fun n : ℕ => |y|^4 * (5 / 96) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hn).const_mul (|y|^4 * (5 / 96))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) he hz

lemma varying_power (f : ℕ → ℝ) (z : ℝ)
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (f n - 1)) atTop (𝓝 z)) :
    Tendsto (fun n => f n ^ n) atTop (𝓝 (Real.exp z)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have cmp (a b : ℝ) (ha : a < z) (hb : z < b) :
      ∀ᶠ n : ℕ in atTop, (1 + a / (n : ℝ))^n ≤ f n ^ n ∧ f n ^ n ≤ (1 + b / (n : ℝ))^n := by
    filter_upwards [(tendsto_order.1 h).1 _ ha, (tendsto_order.1 h).2 _ hb,
      hn.eventually_ge_atTop (|a| + 1)] with n hl hu hn'
    have hp : 0 < (n : ℝ) := by linarith [abs_nonneg a]
    have hlow : 0 ≤ 1 + a / (n : ℝ) := by
      have hh : -(n : ℝ) ≤ a := by linarith [neg_abs_le a]
      have := (le_div_iff₀ hp).2 (show -1 * (n : ℝ) ≤ a by linarith)
      linarith
    have hlf : 1 + a / (n : ℝ) ≤ f n := by
      have := (div_le_iff₀ hp).2 (show a ≤ (f n - 1) * (n : ℝ) by linarith only [hl])
      linarith
    have huf : f n ≤ 1 + b / (n : ℝ) := by
      have := (le_div_iff₀ hp).2 (show (f n - 1) * (n : ℝ) ≤ b by linarith only [hu])
      linarith
    exact ⟨pow_le_pow_left₀ hlow hlf _, pow_le_pow_left₀ (hlow.trans hlf) huf _⟩
  apply tendsto_order.2
  constructor
  · intro l hl
    let a := Real.log ((max l 0 + Real.exp z) / 2)
    have hpos : 0 < (max l 0 + Real.exp z) / 2 := by positivity
    have ha' : Real.exp a = (max l 0 + Real.exp z) / 2 := Real.exp_log hpos
    have hm : max l 0 < Real.exp z := max_lt hl (Real.exp_pos _)
    have ha : a < z := Real.exp_lt_exp.mp (by rw [ha']; linarith)
    have he : l < Real.exp a := by rw [ha']; linarith [le_max_left l 0]
    filter_upwards [(Real.tendsto_one_add_div_pow_exp a) |> (fun ht => (tendsto_order.1 ht).1 _ he),
      cmp a (z+1) ha (by linarith)] with n h1 h2
    exact h1.trans_le h2.1
  · intro l hl
    let b := Real.log ((l + Real.exp z) / 2)
    have hpos : 0 < (l + Real.exp z) / 2 := by linarith [Real.exp_pos z]
    have hb' : Real.exp b = (l + Real.exp z) / 2 := Real.exp_log hpos
    have hb : z < b := Real.exp_lt_exp.mp (by rw [hb']; linarith)
    have he : Real.exp b < l := by rw [hb']; linarith
    filter_upwards [(Real.tendsto_one_add_div_pow_exp b) |> (fun ht => (tendsto_order.1 ht).2 _ he),
      cmp (z-1) b (by linarith) hb] with n h1 h2
    exact h2.2.trans_lt h1

lemma phi_limit {X : Type} [Fintype X] [Nonempty X] {k : ℕ}
    (Z : X → Fin k → ℤ) (s : Fin k → ℝ)
    (hm : ∀ t, avg (fun x => dot (Z x) t ^ 2) = ∑ j, s j * (t j)^2)
    (t : Fin k → ℝ) :
    Tendsto (fun n : ℕ => phi Z ((Real.sqrt n)⁻¹ • t) ^ n)
      atTop (𝓝 (Real.exp (-(∑ j, s j * (t j)^2) / 2))) := by
  apply varying_power
  have hh := (tendsto_finsetSum (Finset.univ : Finset X)
    (fun x _ => cos_limit (dot (Z x) t))).div_const (Fintype.card X : ℝ)
  have he (n : ℕ) :
      (n : ℝ) * (phi Z ((Real.sqrt n)⁻¹ • t) - 1) =
        avg (fun x => (n : ℝ) * (Real.cos (dot (Z x) t / Real.sqrt n) - 1)) := by
    rw [avg_mul, avg_sub, avg_const]
    simp only [phi, dot_scale, div_eq_mul_inv, mul_comm ((Real.sqrt (n : ℝ))⁻¹)]
  simp_rw [he]
  have htarget : avg (fun x => -dot (Z x) t ^ 2 / 2) =
      -(∑ j, s j * (t j)^2) / 2 := by
    simp_rw [show ∀ y : ℝ, -y ^ 2 / 2 = (-1/2) * y ^ 2 by intro y; ring]
    rw [avg_mul, hm]
    ring
  rw [← htarget]
  exact hh

lemma phi_bound {X : Type} [Fintype X] [Nonempty X] {k : ℕ} (hk : 0 < k)
    (Z : X → Fin k → ℤ) (hzero : ∃ x, Z x = 0)
    (haxis : ∀ j, ∃ x, ∀ i, Z x i = if i = j then 1 else 0)
    (t : Fin k → ℝ) (ht : t ∈ box k) :
    |phi Z t| ≤ Real.exp (-(2 / Real.pi^2 / (Fintype.card X : ℝ) / (k : ℝ)) *
      ∑ j, (t j)^2) := by
  classical
  let c : ℝ := Fintype.card X
  have hc : 0 < c := count_pos X
  let f : X → ℝ := fun x => Real.cos (dot (Z x) t)
  let S : ℝ := ∑ x, f x
  have hphi : phi Z t = S / c := rfl
  obtain ⟨o, ho⟩ := hzero
  have hfo : f o = 1 := by simp [f, ho, dot]
  have hplus : 2 ≤ c + S := by
    have hh := Finset.single_le_sum (f := fun x : X => 1 + f x)
      (s := Finset.univ) (fun x _ => by linarith [Real.neg_one_le_cos (dot (Z x) t)])
      (Finset.mem_univ o)
    simpa [sum_add_distrib, hfo, c, S, one_add_one_eq_two] using hh
  have huv (j : Fin k) : 2 / Real.pi^2 / c * (t j)^2 ≤ 1 - |phi Z t| := by
    obtain ⟨x, hx⟩ := haxis j
    have hd : dot (Z x) t = t j := by
      unfold dot
      rw [Finset.sum_eq_single j]
      · simp [hx]
      · intro i _ hij
        simp [hx, hij]
      · simp
    have hminus : 1 - Real.cos (t j) ≤ c - S := by
      have hh := Finset.single_le_sum (f := fun x : X => 1 - f x)
        (s := Finset.univ) (fun x _ => sub_nonneg.mpr (Real.cos_le_one _))
        (Finset.mem_univ x)
      simpa [sum_sub_distrib, f, hd, c, S] using hh
    have hj : t j ∈ Icc (-Real.pi) Real.pi := ht j (Set.mem_univ j)
    have hcos := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr hj)
    have hh : (2 / Real.pi^2) * (t j)^2 ≤ c - S := by linarith
    have hh' : (2 / Real.pi^2) * (t j)^2 ≤ c + S := by
      linarith [Real.neg_one_le_cos (t j)]
    have h1 := (div_le_div_iff_of_pos_right hc).2 hh
    have h2 := (div_le_div_iff_of_pos_right hc).2 hh'
    rw [sub_div, div_self hc.ne'] at h1
    rw [add_div, div_self hc.ne'] at h2
    have hrew : (2 / Real.pi^2 * (t j)^2) / c = 2 / Real.pi^2 / c * (t j)^2 := by ring
    rw [hrew] at h1 h2
    rw [hphi]
    have hb : |S / c| ≤ 1 - 2 / Real.pi^2 / c * (t j)^2 :=
      abs_le.2 ⟨by linarith only [h2], by linarith only [h1]⟩
    linarith only [hb]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => huv j)
  rw [← Finset.mul_sum] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [mul_comm (k : ℝ)] at hsum
  have hh := (div_le_iff₀ hk').2 hsum
  have hcoeff : (2 / Real.pi^2 / c * ∑ j : Fin k, (t j)^2) / (k : ℝ) =
      (2 / Real.pi^2 / c / (k : ℝ)) * ∑ j : Fin k, (t j)^2 := by ring
  rw [hcoeff] at hh
  have ha := Real.add_one_le_exp (-(2 / Real.pi^2 / c / (k : ℝ)) * ∑ j : Fin k, (t j)^2)
  change |phi Z t| ≤ _
  dsimp [c] at hh ha
  linarith

noncomputable def gauss {k : ℕ} (s : Fin k → ℝ) (t : Fin k → ℝ) : ℝ :=
  Real.exp (∑ j, -s j * (t j)^2)

lemma gauss_int {k : ℕ} (s : Fin k → ℝ) :
    (∫ t, gauss s t) = ∏ j, Real.sqrt (Real.pi / s j) := by
  simp only [gauss, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (fun j (x : ℝ) => Real.exp (-s j * x^2))]
  simp_rw [integral_gaussian]

lemma gauss_integrable {k : ℕ} (s : Fin k → ℝ) (hs : ∀ j, 0 < s j) :
    Integrable (gauss s) volume := by
  unfold gauss
  simp only [Real.exp_sum, volume_pi]
  exact Integrable.fintype_prod (fun j => integrable_exp_neg_mul_sq (hs j))

noncomputable def wave {k : ℕ} (z : Fin k → ℤ) (t : Fin k → ℝ) : ℂ :=
  Complex.exp ((dot z t : ℂ) * Complex.I)

lemma wave_cont {k : ℕ} (z : Fin k → ℤ) : Continuous (wave z) := by
  unfold wave dot
  fun_prop

lemma integral_exp_int (m : ℤ) :
    (∫ x : ℝ in Icc (-Real.pi) Real.pi,
      Complex.exp ((m : ℂ) * Complex.I * (x : ℂ))) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else (0 : ℂ) := by
  by_cases hm : m = 0
  · subst m
    simp [integral_const, Measure.real, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by positivity)]
    push_cast
    ring
  · rw [if_neg hm, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]),
      integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero)]
    have he : (m : ℂ) * Complex.I * (Real.pi : ℂ) =
        (m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) +
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

lemma wave_integral {k : ℕ} (z : Fin k → ℤ) :
    (∫ t in box k, wave z t) =
       if ∀ j, z j = 0 then ((2 * Real.pi : ℝ) : ℂ)^k else 0 := by
  classical
  have he (t : Fin k → ℝ) : wave z t =
      ∏ j, Complex.exp ((z j : ℂ) * Complex.I * (t j : ℂ)) := by
    rw [wave, ← Complex.exp_sum]
    congr 1
    unfold dot
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun j (x : ℝ) => Complex.exp ((z j : ℂ) * Complex.I * (x : ℂ)))]
  simp_rw [integral_exp_int]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma phi_complex {X : Type} [Fintype X] {k : ℕ}
    (Z : X → Fin k → ℤ) (e : X ≃ X) (he : ∀ x, Z (e x) = -Z x)
    (t : Fin k → ℝ) :
    (phi Z t : ℂ) = (∑ x, wave (Z x) t) / (Fintype.card X : ℂ) := by
  have hd (x : X) : dot (Z (e x)) t = -dot (Z x) t := by
    simp [dot, he, Finset.sum_neg_distrib]
  have hsin : (∑ x, Real.sin (dot (Z x) t)) = 0 := by
    have hh := e.sum_comp (fun x => Real.sin (dot (Z x) t))
    simp only [hd, Real.sin_neg, Finset.sum_neg_distrib] at hh
    linarith
  have hsum : ((∑ x, Real.cos (dot (Z x) t) : ℝ) : ℂ) = ∑ x, wave (Z x) t := by
    apply Complex.ext <;> simp [wave, Complex.exp_mul_I, ← Complex.ofReal_sin, hsin]
  simp only [phi, avg, Complex.ofReal_div, Complex.ofReal_natCast, hsum]

lemma powers_complex {X : Type} [Fintype X] {k : ℕ}
    (Z : X → Fin k → ℤ) (e : X ≃ X) (he : ∀ x, Z (e x) = -Z x)
    (n : ℕ) (t : Fin k → ℝ) :
    (phi Z t : ℂ)^n =
      (∑ x : Fin n → X, wave (fun j => ∑ i, Z (x i) j) t) / (Fintype.card X : ℂ)^n := by
  classical
  rw [phi_complex Z e he, div_pow]
  congr 1
  calc
    (∑ x, wave (Z x) t)^n = ∏ _i : Fin n, ∑ x, wave (Z x) t := by simp
    _ = ∑ x : Fin n → X, ∏ i, wave (Z (x i)) t := Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [wave, ← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_mul]
      congr 1
      simp only [dot, Int.cast_sum, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_intCast, Finset.sum_mul]
      exact Finset.sum_comm

noncomputable def zeroProb {X : Type} [Fintype X] {k : ℕ}
    (Z : X → Fin k → ℤ) (n : ℕ) : ℝ := by
  classical
  exact avg (fun x : Fin n → X => if ∀ j, ∑ i, Z (x i) j = 0 then 1 else 0)

lemma inversion {X : Type} [Fintype X] {k : ℕ}
    (Z : X → Fin k → ℤ) (e : X ≃ X) (he : ∀ x, Z (e x) = -Z x) (n : ℕ) :
    (∫ t in box k, phi Z t ^ n) = (2 * Real.pi)^k * zeroProb Z n := by
  classical
  apply Complex.ofReal_injective
  have hi : IntegrableOn (fun t => phi Z t ^ n) (box k) :=
    ContinuousOn.integrableOn_compact (box_compact k) ((phi_cont Z).pow n).continuousOn
  have hh := Complex.ofRealCLM.integral_comp_comm hi
  change (∫ t in box k, ((phi Z t ^ n : ℝ) : ℂ)) =
    ((∫ t in box k, phi Z t ^ n : ℝ) : ℂ) at hh
  rw [← hh]
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp_rw [powers_complex Z e he]
  rw [integral_div, integral_finsetSum]
  · simp_rw [wave_integral]
    unfold zeroProb avg
    push_cast
    rw [Fintype.card_pi]
    simp only [prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  · intro x _
    exact ContinuousOn.integrableOn_compact (box_compact k) (wave_cont _).continuousOn

set_option maxHeartbeats 600000 in
lemma local_limit {X : Type} [Fintype X] [Nonempty X] {k : ℕ} (hk : 0 < k)
    (Z : X → Fin k → ℤ) (e : X ≃ X) (he : ∀ x, Z (e x) = -Z x)
    (hzero : ∃ x, Z x = 0)
    (haxis : ∀ j, ∃ x, ∀ i, Z x i = if i = j then 1 else 0)
    (s : Fin k → ℝ)
    (hm : ∀ t, avg (fun x => dot (Z x) t ^ 2) = ∑ j, s j * (t j)^2) :
    Tendsto (fun n : ℕ => Real.sqrt n ^ k * zeroProb Z n) atTop
      (𝓝 ((∏ j, Real.sqrt (Real.pi / (s j / 2))) / (2 * Real.pi)^k)) := by
  let A : ℝ := 2 / Real.pi^2 / (Fintype.card X : ℝ) / (k : ℝ)
  have hc := count_pos X
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hA : 0 < A := by dsimp [A]; positivity
  let F : ℕ → (Fin k → ℝ) → ℝ := fun n t =>
    (box k).indicator (fun z => phi Z z ^ n) ((Real.sqrt n)⁻¹ • t)
  have hbox := (box_compact k).measurableSet
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp hn
  have hres : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hr
  have hdom : Tendsto (fun n => ∫ t, F n t) atTop
      (𝓝 (∫ t, gauss (fun j => s j / 2) t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (gauss (fun _ => A))
    · apply Eventually.of_forall
      intro n
      apply Measurable.aestronglyMeasurable
      exact (((phi_cont Z).pow n).measurable.indicator hbox).comp
        (show Measurable (fun t : Fin k → ℝ => (Real.sqrt (n : ℝ))⁻¹ • t) by fun_prop)
    · filter_upwards [hn.eventually_ge_atTop (1 : ℝ)] with n hn'
      apply Eventually.of_forall
      intro t
      by_cases ht : (Real.sqrt (n : ℝ))⁻¹ • t ∈ box k
      · dsimp only [F]
        rw [indicator_of_mem ht, Real.norm_eq_abs, abs_pow]
        have hb := phi_bound hk Z hzero haxis _ ht
        refine (pow_le_pow_left₀ (abs_nonneg _) hb n).trans_eq ?_
        rw [← Real.exp_nat_mul]
        unfold gauss
        congr 1
        have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
        have hne : (n : ℝ) ≠ 0 := by linarith
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hsq]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        dsimp only [A]
        field_simp
      · dsimp only [F]
        rw [indicator_of_notMem ht, norm_zero]
        exact (Real.exp_pos _).le
    · exact gauss_integrable _ (fun _ => hA)
    · apply Eventually.of_forall
      intro t
      have hh (j : Fin k) : ∀ᶠ n : ℕ in atTop,
          (Real.sqrt n)⁻¹ * t j ∈ Icc (-Real.pi) Real.pi := by
        have hlim : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * t j) atTop (𝓝 0) := by
          simpa using hres.mul_const (t j)
        have hp := Real.pi_pos
        exact hlim.eventually (Icc_mem_nhds (by linarith) hp)
      have ht : ∀ᶠ n : ℕ in atTop, (Real.sqrt n)⁻¹ • t ∈ box k := by
        filter_upwards [eventually_all.2 hh] with n hn'
        intro j _
        exact hn' j
      have heq : (fun n => F n t) =ᶠ[atTop] (fun n : ℕ => phi Z ((Real.sqrt n)⁻¹ • t)^n) := by
        filter_upwards [ht] with n hn'
        exact indicator_of_mem hn' _
      have hga : gauss (fun j => s j / 2) t =
          Real.exp (-(∑ j, s j * (t j)^2) / 2) := by
        unfold gauss
        congr 1
        rw [show -(∑ j, s j * (t j)^2) / 2 =
          (-1/2) * ∑ j, s j * (t j)^2 by ring, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hga]
      exact (phi_limit Z s hm t).congr' heq.symm
  rw [gauss_int] at hdom
  have hfin := hdom.div_const ((2 * Real.pi)^k)
  apply hfin.congr'
  filter_upwards with n
  dsimp only [F]
  rw [Measure.integral_comp_smul volume, Module.finrank_pi, Fintype.card_fin,
    integral_indicator hbox, inversion Z e he, inv_pow, inv_inv,
    abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), smul_eq_mul]
  have hpi : (2 * Real.pi)^k ≠ 0 := by positivity
  field_simp

lemma centered_rev (m : ℕ) (i : Fin (2*m+1)) :
    centered m i.rev = -centered m i := by
  simp only [centered, Fin.val_rev]
  omega

noncomputable def coord (m : ℕ) (i : Fin (2*m+1)) : ℝ := centered m i

lemma range_squares (x : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ)-x)^2) =
      (N : ℝ)*((N : ℝ)-1)*(2*(N : ℝ)-1)/6 -
        x*(N : ℝ)*((N : ℝ)-1) + (N : ℝ)*x^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

@[simp] lemma avg_coord_zero (m : ℕ) : avg (fun i => coord m i ^ 0) = 1 := by
  simp [avg_const]

@[simp] lemma avg_coord_one (m : ℕ) : avg (coord m) = 0 := by
  have hh := avg_equiv Fin.revPerm (coord m)
  simp only [coord, Fin.revPerm_apply, centered_rev, Int.cast_neg, avg_neg] at hh
  change -avg (coord m) = avg (coord m) at hh
  linarith

@[simp] lemma avg_coord_two (m : ℕ) : avg (fun i => coord m i ^ 2) = variance m := by
  simp only [avg, coord, centered, Int.cast_sub, Int.cast_natCast, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) - (m : ℝ))^2), range_squares]
  unfold variance
  push_cast
  have hh : (2*(m : ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

noncomputable def mon {a b c d : ℕ} (p q r s : ℕ) (x : Sample a b c d) : ℝ :=
  coord a x.1 ^ p * (coord b x.2.1 ^ q * (coord c x.2.2.1 ^ r * coord d x.2.2.2 ^ s))

lemma avg_mon {a b c d : ℕ} (p q r s : ℕ) :
    avg (mon (a := a) (b := b) (c := c) (d := d) p q r s) =
      avg (fun i => coord a i ^ p) *
        (avg (fun i => coord b i ^ q) *
          (avg (fun i => coord c i ^ r) * avg (fun i => coord d i ^ s))) := by
  unfold mon
  rw [avg_prod (fun i => coord a i ^ p)
      (fun y : Fin (2*b+1) × Fin (2*c+1) × Fin (2*d+1) =>
        coord b y.1 ^ q * (coord c y.2.1 ^ r * coord d y.2.2 ^ s)),
    avg_prod (fun i => coord b i ^ q)
      (fun y : Fin (2*c+1) × Fin (2*d+1) => coord c y.1 ^ r * coord d y.2 ^ s),
    avg_prod (fun i => coord c i ^ r) (fun i => coord d i ^ s)]

noncomputable def uval (a b c d : ℕ) : ℝ :=
  variance a * variance c + variance b * variance d

noncomputable def vval (a b c d : ℕ) : ℝ :=
  variance a * variance d + variance b * variance c

set_option maxHeartbeats 600000 in
lemma moments (a b c d : ℕ) (p q : ℝ) :
    avg (fun x => (p * (reTerm a b c d x : ℝ) + q * (imTerm a b c d x : ℝ))^2) =
      uval a b c d * p^2 + vval a b c d * q^2 := by
  have hh (x : Sample a b c d) :
      (p * (reTerm a b c d x : ℝ) + q * (imTerm a b c d x : ℝ))^2 =
        p^2 * mon 2 0 2 0 x + p^2 * mon 0 2 0 2 x +
        q^2 * mon 2 0 0 2 x + q^2 * mon 0 2 2 0 x +
        (2*p^2) * mon 1 1 1 1 x + (2*p*q) * mon 2 0 1 1 x +
        (-2*p*q) * mon 1 1 2 0 x + (2*p*q) * mon 1 1 0 2 x +
        (-2*p*q) * mon 0 2 1 1 x + (-2*q^2) * mon 1 1 1 1 x := by
    simp only [reTerm, imTerm, Int.cast_add, Int.cast_sub, Int.cast_mul, mon, coord]
    ring
  simp_rw [hh, avg_add, avg_mul, avg_mon]
  simp [uval, vval, avg_const]
  ring

def flip (a b c d : ℕ) : Sample a b c d ≃ Sample a b c d :=
  Equiv.prodCongr Fin.revPerm (Equiv.prodCongr Fin.revPerm (Equiv.refl _))

lemma re_flip {a b c d : ℕ} (x : Sample a b c d) :
    reTerm a b c d (flip a b c d x) = -reTerm a b c d x := by
  simp [flip, reTerm, centered_rev]
  ring

lemma im_flip {a b c d : ℕ} (x : Sample a b c d) :
    imTerm a b c d (flip a b c d x) = -imTerm a b c d x := by
  simp [flip, imTerm, centered_rev]
  ring

def idx0 (m : ℕ) : Fin (2*m+1) := ⟨m, by omega⟩
def idx1 (m : ℕ) (h : 0 < m) : Fin (2*m+1) := ⟨m+1, by omega⟩
def idxN (m : ℕ) (h : 0 < m) : Fin (2*m+1) := Fin.revPerm (idx1 m h)

@[simp] lemma centered_idx0 (m : ℕ) : centered m (idx0 m) = 0 := by
  simp [centered, idx0]

@[simp] lemma centered_idx1 (m : ℕ) (h : 0 < m) : centered m (idx1 m h) = 1 := by
  simp [centered, idx1]

@[simp] lemma centered_idxN (m : ℕ) (h : 0 < m) : centered m (idxN m h) = -1 := by
  simp [idxN, centered_rev]

lemma var_nonneg (m : ℕ) : 0 ≤ variance m := by unfold variance; positivity

lemma var_pos {m : ℕ} (h : 0 < m) : 0 < variance m := by
  unfold variance
  have : (0 : ℝ) < m := by exact_mod_cast h
  positivity

lemma pos_of_var_product {m n : ℕ} (h : 0 < variance m * variance n) :
    0 < m ∧ 0 < n := by
  constructor
  · by_contra! hn
    have : m = 0 := by omega
    subst m
    simp [variance] at h
  · by_contra! hn
    have : n = 0 := by omega
    subst n
    simp [variance] at h

lemma real_axis {a b c d : ℕ} (h : 0 < uval a b c d) :
    ∃ x : Sample a b c d, reTerm a b c d x = 1 ∧ imTerm a b c d x = 0 := by
  by_cases hh : 0 < variance a * variance c
  · obtain ⟨ha, hc⟩ := pos_of_var_product hh
    exact ⟨(idx1 a ha, idx0 b, idx1 c hc, idx0 d), by simp [reTerm, imTerm]⟩
  · have hh' : 0 < variance b * variance d := by unfold uval at h; linarith
    obtain ⟨hb, hd⟩ := pos_of_var_product hh'
    exact ⟨(idx0 a, idx1 b hb, idx0 c, idx1 d hd), by simp [reTerm, imTerm]⟩

lemma imag_axis {a b c d : ℕ} (h : 0 < vval a b c d) :
    ∃ x : Sample a b c d, reTerm a b c d x = 0 ∧ imTerm a b c d x = 1 := by
  by_cases hh : 0 < variance a * variance d
  · obtain ⟨ha, hd⟩ := pos_of_var_product hh
    exact ⟨(idx1 a ha, idx0 b, idx0 c, idx1 d hd), by simp [reTerm, imTerm]⟩
  · have hh' : 0 < variance b * variance c := by unfold vval at h; linarith
    obtain ⟨hb, hc⟩ := pos_of_var_product hh'
    exact ⟨(idx0 a, idxN b hb, idx1 c hc, idx0 d), by simp [reTerm, imTerm]⟩

lemma centered_mul_zero {m n : ℕ} (h : variance m * variance n = 0)
    (i : Fin (2*m+1)) (j : Fin (2*n+1)) : centered m i * centered n j = 0 := by
  have hh (k : ℕ) (hk : variance k = 0) (t : Fin (2*k+1)) : centered k t = 0 := by
    have : k = 0 := by
      by_contra hn
      have := var_pos (Nat.pos_of_ne_zero hn)
      linarith
    unfold centered
    have := t.isLt
    omega
  rcases mul_eq_zero.mp h with hm | hn
  · rw [hh m hm i, zero_mul]
  · rw [hh n hn j, mul_zero]

lemma real_zero {a b c d : ℕ} (h : uval a b c d = 0) (x : Sample a b c d) :
    reTerm a b c d x = 0 := by
  have h₁ := mul_nonneg (var_nonneg a) (var_nonneg c)
  have h₂ := mul_nonneg (var_nonneg b) (var_nonneg d)
  unfold uval at h
  rw [reTerm, centered_mul_zero (show variance a * variance c = 0 by linarith),
    centered_mul_zero (show variance b * variance d = 0 by linarith), add_zero]

lemma imag_zero {a b c d : ℕ} (h : vval a b c d = 0) (x : Sample a b c d) :
    imTerm a b c d x = 0 := by
  have h₁ := mul_nonneg (var_nonneg a) (var_nonneg d)
  have h₂ := mul_nonneg (var_nonneg b) (var_nonneg c)
  unfold vval at h
  rw [imTerm, centered_mul_zero (show variance a * variance d = 0 by linarith),
    centered_mul_zero (show variance b * variance c = 0 by linarith), sub_zero]

lemma probability_eq {a b c d k : ℕ} (Z : Sample a b c d → Fin k → ℤ) (n : ℕ)
    (h : ∀ x : Fin n → Sample a b c d,
      (∀ j, ∑ i, Z (x i) j = 0) ↔
      (∑ i, reTerm a b c d (x i)) = 0 ∧ (∑ i, imTerm a b c d (x i)) = 0) :
    zeroProb Z n = probZero a b c d n := by
  classical
  unfold zeroProb avg probZero
  congr 1
  simp_rw [h, ← Finset.sum_filter]
  simp [nsmul_eq_mul]

lemma normalize_one (u : ℝ) (hu : 0 < u) :
    Real.sqrt (Real.pi / (u/2)) / (2 * Real.pi) = 1 / Real.sqrt (2*Real.pi*u) := by
  have hp := Real.pi_pos
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [← Real.sqrt_mul (by positivity), one_mul]
  have he : Real.pi / (u/2) * (2*Real.pi*u) = (2*Real.pi)^2 := by
    field_simp
  rw [he, Real.sqrt_sq (by positivity)]

lemma normalize_two (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Real.sqrt (Real.pi / (u/2)) * Real.sqrt (Real.pi / (v/2)) / (2*Real.pi)^2 =
      1 / (2*Real.pi*Real.sqrt (u*v)) := by
  have hp := Real.pi_pos
  rw [pow_two, ← div_mul_div_comm, normalize_one u hu, normalize_one v hv,
    div_mul_div_comm, one_mul, ← Real.sqrt_mul (by positivity)]
  have he : (2*Real.pi*u) * (2*Real.pi*v) = (2*Real.pi)^2 * (u*v) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

def vecTwo (a b c d : ℕ) (x : Sample a b c d) : Fin 2 → ℤ :=
  ![reTerm a b c d x, imTerm a b c d x]

lemma limit_two (a b c d : ℕ) (hu : 0 < uval a b c d) (hv : 0 < vval a b c d) :
    Tendsto (fun n : ℕ => (n : ℝ) * probZero a b c d n) atTop
      (𝓝 (1 / (2*Real.pi*Real.sqrt (uval a b c d * vval a b c d)))) := by
  let Z := vecTwo a b c d
  let s : Fin 2 → ℝ := ![uval a b c d, vval a b c d]
  have he (x : Sample a b c d) : Z (flip a b c d x) = -Z x := by
    funext j
    fin_cases j <;> simp [Z, vecTwo, re_flip, im_flip]
  have ho : ∃ x, Z x = 0 := by
    refine ⟨(idx0 a, idx0 b, idx0 c, idx0 d), ?_⟩
    funext j
    fin_cases j <;> simp [Z, vecTwo, reTerm, imTerm]
  have hx (j : Fin 2) : ∃ x, ∀ i, Z x i = if i = j then 1 else 0 := by
    fin_cases j
    · obtain ⟨x, h₁, h₂⟩ := real_axis hu
      refine ⟨x, ?_⟩
      intro i
      fin_cases i <;> simp [Z, vecTwo, h₁, h₂]
    · obtain ⟨x, h₁, h₂⟩ := imag_axis hv
      refine ⟨x, ?_⟩
      intro i
      fin_cases i <;> simp [Z, vecTwo, h₁, h₂]
  have hm (t : Fin 2 → ℝ) : avg (fun x => dot (Z x) t ^ 2) = ∑ j, s j * (t j)^2 := by
    simp only [dot, Fin.sum_univ_two, Z, vecTwo, s, Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa only [mul_comm (t 0), mul_comm (t 1)] using moments a b c d (t 0) (t 1)
  have hp (n : ℕ) : zeroProb Z n = probZero a b c d n := by
    apply probability_eq
    intro x
    simp [Fin.forall_fin_two, Z, vecTwo]
  have h := local_limit (by decide : 0 < 2) Z (flip a b c d) he ho hx s hm
  simp only [hp, Real.sq_sqrt (Nat.cast_nonneg _), Fin.prod_univ_two, s,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rwa [normalize_two _ _ hu hv] at h

lemma limit_one (a b c d : ℕ) (hu : 0 < uval a b c d) (hv : vval a b c d = 0) :
    Tendsto (fun n : ℕ => Real.sqrt n * probZero a b c d n) atTop
      (𝓝 (1 / Real.sqrt (2*Real.pi*uval a b c d))) := by
  let Z : Sample a b c d → Fin 1 → ℤ := fun x _ => reTerm a b c d x
  let s : Fin 1 → ℝ := fun _ => uval a b c d
  have he (x : Sample a b c d) : Z (flip a b c d x) = -Z x := by
    funext j
    exact re_flip x
  have ho : ∃ x, Z x = 0 := by
    refine ⟨(idx0 a, idx0 b, idx0 c, idx0 d), ?_⟩
    funext j
    simp [Z, reTerm]
  have hx (j : Fin 1) : ∃ x, ∀ i, Z x i = if i = j then 1 else 0 := by
    obtain ⟨x, h₁, _⟩ := real_axis hu
    exact ⟨x, fun i => by simp [Z, h₁, Subsingleton.elim i j]⟩
  have hm (t : Fin 1 → ℝ) : avg (fun x => dot (Z x) t ^ 2) = ∑ j, s j * (t j)^2 := by
    simp only [dot, Fin.sum_univ_one, Z, s]
    simpa only [zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      mul_comm (t 0)] using moments a b c d (t 0) 0
  have hp (n : ℕ) : zeroProb Z n = probZero a b c d n := by
    apply probability_eq
    intro x
    simp [Z, imag_zero hv]
  have h := local_limit (by decide : 0 < 1) Z (flip a b c d) he ho hx s hm
  simp only [hp, pow_one, Fin.prod_univ_one, s] at h
  rwa [normalize_one _ hu] at h

lemma uval_zero_forces_vval_zero {a b c d : ℕ} (ha : c ≤ a) (hb : d ≤ b)
    (hu : uval a b c d = 0) : vval a b c d = 0 := by
  have h₁ := mul_nonneg (var_nonneg a) (var_nonneg c)
  have h₂ := mul_nonneg (var_nonneg b) (var_nonneg d)
  have hc : c = 0 := by
    by_contra hn
    have hh := Nat.pos_of_ne_zero hn
    have := mul_pos (var_pos (hh.trans_le ha)) (var_pos hh)
    unfold uval at hu
    linarith
  have hd : d = 0 := by
    by_contra hn
    have hh := Nat.pos_of_ne_zero hn
    have := mul_pos (var_pos (hh.trans_le hb)) (var_pos hh)
    unfold uval at hu
    linarith
  simp [vval, hc, hd, variance]

lemma probability_one {a b c d : ℕ} (hu : uval a b c d = 0) (hv : vval a b c d = 0)
    (n : ℕ) : probZero a b c d n = 1 := by
  classical
  simp [probZero, real_zero hu, imag_zero hv]
  rintro (h | h | h | h) <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b,
    Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) d]

end Lattice261584

open Lattice261584

theorem OMA.solution : type_of% @OMA.S_mo_261584.main := by
  intro a b c d ha hb
  change (0 < uval a b c d → 0 < vval a b c d → _) ∧
    (0 < uval a b c d → vval a b c d = 0 → _) ∧
    (uval a b c d = 0 → 0 < vval a b c d → _) ∧
    (uval a b c d = 0 → vval a b c d = 0 → _)
  refine ⟨limit_two a b c d, limit_one a b c d, ?_, probability_one⟩
  intro hu hv
  rw [uval_zero_forces_vval_zero ha hb hu] at hv
  exact (lt_irrefl _ hv).elim
