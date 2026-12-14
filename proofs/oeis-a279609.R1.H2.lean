import OMAReductions.R_oeis_a279609_R1

-- Credit: @yxchen-leo
-- The prime-layer estimate follows the approach of Caveney, Nicolas and Sondow,
-- On SA, CA, and GA numbers, Lemma 3. The cutoffs below are explicit.

namespace CA279609
open Real OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

noncomputable def height (n : ℕ) : ℝ := log (sigma 1 n) - log n
noncomputable def score (e : ℝ) (n : ℕ) : ℝ := height n - e * log n

def Supports (e : ℝ) (n : ℕ) : Prop := ∀ k : ℕ, 1 < k → score e k ≤ score e n

theorem ca_iff (n : ℕ) : IsCA n ↔ 1 < n ∧ ∃ e > 0, Supports e n := by
  have hlog (e : ℝ) {k : ℕ} (hk : 1 < k) :
      log ((sigma 1 k : ℝ) / (k : ℝ) ^ (1+e)) = score e k := by
    have h : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [log_div (by positivity) (by positivity), log_rpow h]
    unfold score height
    ring
  unfold IsCA Supports
  constructor <;> rintro ⟨hn, e, he, h⟩ <;> refine ⟨hn, e, he, fun k hk => ?_⟩
  · rw [← hlog e hk, ← hlog e hn]
    have hk0 : 0 < k := by omega
    exact log_le_log (by positivity) (h k hk)
  · have hk' : 0 < k := by omega
    have hn' : 0 < n := by omega
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [hlog e hk, hlog e hn]
    exact h k hk

/-- Two adjacent maximizers share the slope of their chord, including ties. -/
theorem common_support {m n : ℕ} (hm : IsCA m) (hn : IsCA n) (hmn : m < n)
    (hadj : ∀ k, m < k → k < n → ¬ IsCA k) :
    ∃ e > 0, Supports e m ∧ Supports e n ∧ score e m = score e n := by
  obtain ⟨hm1, a, ha, ham⟩ := (ca_iff _).mp hm
  obtain ⟨hn1, b, hb, hbn⟩ := (ca_iff _).mp hn
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog : log m < log n := log_lt_log hmp (by exact_mod_cast hmn)
  let e := (height n - height m) / (log n - log m)
  have hba : b ≤ e := (le_div_iff₀ (sub_pos.mpr hlog)).2 (by
    have h := hbn m hm1; unfold score at h; linarith)
  have hea : e ≤ a := (div_le_iff₀ (sub_pos.mpr hlog)).2 (by
    have h := ham n hn1; unfold score at h; linarith)
  have heq : score e m = score e n := by
    have he : e * (log n - log m) = height n - height m := div_mul_cancel₀ _ (sub_ne_zero.mpr hlog.ne')
    unfold score
    linarith
  have left {k : ℕ} (hk : 1 < k) (hkm : k ≤ m) : score e k ≤ score e m := by
    have h := ham k hk
    have hl := log_le_log (by exact_mod_cast (by omega : 0 < k)) (show (k : ℝ) ≤ m by exact_mod_cast hkm)
    unfold score at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hea) (sub_nonneg.mpr hl)]
  have right {k : ℕ} (hnk : n ≤ k) : score e k ≤ score e n := by
    have h := hbn k (by omega)
    have hl := log_le_log (by exact_mod_cast (by omega : 0 < n)) (show (n : ℝ) ≤ k by exact_mod_cast hnk)
    unfold score at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hl)]
  have hp : 0 < e := hb.trans_le hba
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Icc m n) (score e)
    ⟨m, Finset.mem_Icc.mpr ⟨le_rfl, hmn.le⟩⟩
  obtain ⟨hmj, hjn⟩ := Finset.mem_Icc.mp hj
  have hjmax : Supports e j := by
    intro k hk
    by_cases hkm : k ≤ m
    · exact (left hk hkm).trans (hmax m (Finset.mem_Icc.mpr ⟨le_rfl,hmn.le⟩))
    by_cases hnk : n ≤ k
    · exact (right hnk).trans (hmax n (Finset.mem_Icc.mpr ⟨hmn.le,le_rfl⟩))
    exact hmax k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hend : score e j = score e m := by
    by_cases h : j = m
    · rw [h]
    by_cases h' : j = n
    · rw [h', heq]
    exact False.elim (hadj j (by omega) (by omega) ((ca_iff j).mpr ⟨by omega,e,hp,hjmax⟩))
  exact ⟨e,hp,fun k hk => (hjmax k hk).trans_eq hend,
    fun k hk => (hjmax k hk).trans_eq (hend.trans heq),heq⟩

end CA279609


namespace CA279609
open Real Finset
open ArithmeticFunction (sigma isMultiplicative_sigma sigma_one_apply_prime_pow)

theorem height_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : Nat.Coprime u v) :
    height (u*v) = height u + height v := by
  unfold height
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  ring

theorem height_step {p : ℕ} (hp : p.Prime) (a : ℕ) :
    height (p^(a+1)) - height (p^a) =
      log (1 + 1/((p : ℝ)*sigma 1 (p^a))) := by
  have hrec : sigma 1 (p^(a+1)) = p*sigma 1 (p^a)+1 := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, geom_sum_succ]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hS : 0 < (sigma 1 (p^a) : ℝ) := by have := hp.pos; positivity
  have hq : 1 + 1/((p : ℝ)*sigma 1 (p^a)) = (p*sigma 1 (p^a)+1)/((p : ℝ)*sigma 1 (p^a)) := by
    field_simp
  unfold height
  rw [hrec, hq, log_div (by positivity) (by positivity), log_mul hp0.ne' hS.ne']
  push_cast
  simp only [log_pow, Nat.cast_add, Nat.cast_one]
  ring

theorem height_prime {p : ℕ} (hp : p.Prime) : height p = log (1 + 1/(p:ℝ)) := by
  simpa [show height 1 = 0 by simp [height]] using height_step hp 0

theorem not_prime_of_support {e : ℝ} {n : ℕ} (he : 0 < e) (hn : 2 < n) (h : Supports e n) :
    ¬n.Prime := by
  intro hp
  have hn' : (2:ℝ) < n := by exact_mod_cast hn
  have hl := log_lt_log (by norm_num : (0:ℝ)<2) hn'
  have hi : 1/(n:ℝ) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) hn'
  have hh := log_lt_log (by positivity : (0:ℝ) < 1+1/n) (show 1+1/(n:ℝ) < 1+1/2 by linarith)
  have H := h 2 (by decide)
  simp only [score,height_prime hp,height_prime Nat.prime_two,Nat.cast_ofNat] at H
  nlinarith [mul_pos he (sub_pos.mpr hl)]

/-- Removing the last copy of a prime yields e * log p * p^a ≤ 1. -/
theorem prime_weight {e : ℝ} {n p : ℕ} (hn : 2 < n) (he : 0 < e) (h : Supports e n)
    (hpn : p ∈ n.primeFactors) :
    e * ((p:ℝ) ^ (n.factorization p) * log p) ≤ 1 := by
  obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp hpn
  have hp0 := hp.pos
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp0
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (hp.factorization_pos_of_dvd hn0 hd).ne'
  let u := ordCompl[p] n
  have hu : 0 < u := Nat.ordCompl_pos _ hn0
  have hc : Nat.Coprime p u := Nat.coprime_ordCompl hp hn0
  have hprod : p^(a+1)*u = n := by
    have H : p^(n.factorization p)*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    rw [ha] at H
    exact H
  have hred : 1 < p^a*u := by
    by_contra! hr
    have hone : p^a*u = 1 := by have hpos := Nat.mul_pos (pow_pos hp0 a) hu; omega
    have hnp : n = p := by rw [← hprod, pow_succ', mul_assoc, hone, mul_one]
    exact not_prime_of_support he hn h (hnp ▸ hp)
  have H := h (p^a*u) hred
  rw [← hprod] at H
  simp only [score, height_mul (pow_pos hp0 _) hu (hc.pow_left _), Nat.cast_mul, Nat.cast_pow,
    log_mul (pow_ne_zero a hpR.ne') (show (u:ℝ) ≠ 0 by exact_mod_cast hu.ne'),
    log_mul (pow_ne_zero (a+1) hpR.ne') (show (u:ℝ) ≠ 0 by exact_mod_cast hu.ne'),
    log_pow, Nat.cast_add_one] at H
  have hg := height_step hp a
  have hS : 0 < (sigma 1 (p^a) : ℝ) := by positivity
  have hlog := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+1/(p*sigma 1 (p^a):ℝ))
  have hpow : p^a ≤ sigma 1 (p^a) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]; omega
  have hlarge : (p:ℝ)^(a+1) ≤ p*sigma 1 (p^a) := by
    rw [pow_succ']; gcongr; exact_mod_cast hpow
  have hstep : e * log p ≤ 1/(p:ℝ)^(a+1) := by
    apply le_trans _ (one_div_le_one_div_of_le (pow_pos hpR _) hlarge)
    linarith
  rw [ha]
  have he' := (le_div_iff₀ (pow_pos hpR (a+1))).mp hstep
  change e*((p:ℝ)^(a+1)*log p) ≤ 1
  simpa only [mul_assoc,mul_comm,mul_left_comm] using he'

theorem missing_prime {e : ℝ} {m p : ℕ} (hm : 1 < m) (h : Supports e m)
    (hp : p.Prime) (hmiss : ¬p ∣ m) : 1 / ((p:ℝ)+1) ≤ e * log p := by
  have hm0 : 0 < m := by omega
  have hp0 := hp.pos
  have hpm : 1 < p*m := by nlinarith [hp.one_lt, Nat.mul_le_mul_right m hp.one_le]
  have hm' := h (p*m) hpm
  rw [score, score, height_mul hp0 hm0 (hp.coprime_iff_not_dvd.mpr hmiss),height_prime hp,
    Nat.cast_mul, log_mul (by positivity) (by positivity)] at hm'
  have hlog := one_sub_inv_le_log_of_pos (by positivity : (0:ℝ) < 1+1/(p:ℝ))
  have heq : 1 - (1+1/(p:ℝ))⁻¹ = 1/((p:ℝ)+1) := by field_simp; ring
  linarith

end CA279609


namespace CA279609
open Real Finset

/-- The numerical bounds on log L used in the uniform estimate. -/
theorem tail_logs {L : ℝ} (hL : 65536 ≤ L) :
    256 ≤ √L ∧ 10 < log L ∧ log L ≤ 3/64 * √L := by
  have h0 : 0 ≤ L := by linarith
  have hY := Real.sq_sqrt h0
  have h256 : 256 ≤ √L := (Real.le_sqrt (by norm_num) h0).2 (by norm_num; linarith)
  have hc : log 256 = 8 * log 2 := by rw [show (256:ℝ) = 2^8 by norm_num, log_pow]; norm_num
  have hl := log_le_log (by norm_num : (0:ℝ)<256) h256
  have hs : log L = 2 * log (√L) := by conv_lhs => rw [← hY, log_pow]; norm_num
  have hr := log_le_sub_one_of_pos (show 0 < √L / 256 by linarith)
  rw [log_div (by linarith) (by norm_num), hc] at hr
  rw [hc] at hl
  exact ⟨h256, by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩

/-- Under the contrary slope assumption, group the multiplicities into the
first prime layer, second prime layer and all remaining copies of small primes. -/
theorem prime_cutoffs {L P : ℝ} {a : ℕ} (hL : 65536 ≤ L) (hP : 2 ≤ P)
    (ha : 1 ≤ a) (hweight : P^a * log P ≤ (2/3) * L * log L) :
    P ≤ 7/10 * L ∧ (2 ≤ a → P ≤ 6/5 * √L) ∧ (3 ≤ a → P ≤ √L/5) ∧
      a * log P ≤ 2 * log L := by
  obtain ⟨hY, hlog, hu⟩ := tail_logs hL
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < L := by linarith
  have hSq := Real.sq_sqrt hL0.le
  have hlogP : 1/2 ≤ log P := by linarith [log_le_log (by norm_num : (0:ℝ)<2) hP, log_two_gt_d9]
  have hw {j : ℕ} (hj : j ≤ a) : P^j * log P ≤ (2/3) * L * log L :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj) (by linarith)).trans hweight
  constructor
  · by_contra! h
    have h1 := hw ha
    rw [pow_one] at h1
    have hr := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 7/10)
    norm_num at hr
    have hl := log_le_log (by positivity : 0 < 7/10*L) h.le
    rw [log_mul (by norm_num) hL0.ne'] at hl
    have hm := mul_le_mul h.le (show log L - 3/7 ≤ log P by linarith) (by linarith)
      (show 0 ≤ P by linarith)
    nlinarith [mul_pos hL0 (show 0 < log L - 9 by linarith)]
  constructor
  · intro ha2
    by_contra! h
    have hs : (4/3)*L < P^2 := by
      have h2 := mul_self_lt_mul_self (by positivity : 0 ≤ 6/5*√L) h
      nlinarith
    have hl := log_le_log hL0 (show L ≤ P^2 by linarith)
    rw [log_pow] at hl
    norm_num at hl
    have hm := mul_lt_mul_of_pos_right hs (show 0 < log P by linarith)
    nlinarith [hw ha2, mul_nonneg hL0.le (sub_nonneg.mpr hl)]
  constructor
  · intro ha3
    by_contra! h
    have hgt : (√L/5)^3 < P^3 := pow_lt_pow_left₀ h (by positivity) (by decide)
    have hs : 2*L < P^3 := by
      have hc := mul_nonneg (show 0 ≤ √L-250 by linarith) (sq_nonneg (√L))
      nlinarith
    have hl := log_le_log hL0 (show L ≤ P^3 by linarith)
    rw [log_pow] at hl
    norm_num at hl
    nlinarith [hw ha3, mul_lt_mul_of_pos_right hs (show 0 < log P by linarith),
      mul_nonneg hL0.le (sub_nonneg.mpr hl)]
  · have hyL : √L ≤ L := by nlinarith [mul_nonneg (show 0 ≤ √L-1 by linarith) (Real.sqrt_nonneg L)]
    have hl : log L ≤ L/2 := by linarith
    have hpow : P^a ≤ L^2 := by
      nlinarith [mul_nonneg (pow_nonneg hP0.le a) (sub_nonneg.mpr hlogP),
        mul_nonneg hL0.le (sub_nonneg.mpr hl)]
    have h := log_le_log (pow_pos hP0 a) hpow
    simpa [log_pow] using h

end CA279609

namespace CA279609
open Real Finset

private theorem prime_log_sum_le {S : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ x) :
    ∑ p ∈ S, log (p:ℝ) ≤ log 4 * x := by
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x hx)
  rw [Chebyshev.theta_eq_sum_primesLE]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (h p hp).2,(h p hp).1⟩
  · intro p hp _
    exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)

/-- Summing the three layer bounds contradicts the identity log n = L. -/
theorem large_prime_power {n : ℕ} (hL : 65536 ≤ log n) :
    ∃ p ∈ n.primeFactors, (2/3)*log n*log (log n) <
      (p:ℝ)^(n.factorization p) * log p := by
  by_contra! h
  let L := log n
  let Y := √L
  let S := n.primeFactors
  let T := S.filter (fun p => 2 ≤ n.factorization p)
  let U := S.filter (fun p => 3 ≤ n.factorization p)
  obtain ⟨hY, hlo, hhi⟩ := tail_logs hL
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hSq : Y^2 = L := Real.sq_sqrt hL0.le
  have cut (p : ℕ) (hp : p ∈ S) := prime_cutoffs hL
    (show 2 ≤ (p:ℝ) by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
      (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)) (h p hp)
  have hS : ∑ p ∈ S, log (p:ℝ) ≤ log 4 * (7/10 * L) :=
    prime_log_sum_le (by positivity) fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, (cut p hp).1⟩
  have hT : ∑ p ∈ T, log (p:ℝ) ≤ log 4 * (6/5 * Y) := by
    apply prime_log_sum_le (by positivity)
    intro p hp
    obtain ⟨hmem,ha⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem, (cut p hmem).2.1 ha⟩
  have hU : (U.card : ℝ) ≤ Y/5 := by
    have hsub : U ⊆ Finset.Icc 1 ⌊Y/5⌋₊ := by
      intro p hp
      obtain ⟨hmem,ha⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hmem).one_le,
        Nat.le_floor ((cut p hmem).2.2.1 ha)⟩
    have hc : U.card ≤ ⌊Y/5⌋₊ := by simpa using Finset.card_le_card hsub
    exact (show (U.card:ℝ) ≤ (⌊Y/5⌋₊:ℕ) by exact_mod_cast hc).trans (Nat.floor_le (by positivity))
  have hdecomp : L ≤ (∑ p ∈ S, log (p:ℝ)) + (∑ p ∈ T, log (p:ℝ)) + U.card * (2*log L) := by
    have he : L = ∑ p ∈ S, (n.factorization p : ℝ) * log p := log_nat_eq_sum_factorization n
    nth_rw 1 [he]
    rw [← nsmul_eq_mul, ← sum_const]
    unfold T U
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hp0 : 0 ≤ log p := log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    by_cases h3 : 3 ≤ n.factorization p
    · simp only [if_pos h3, if_pos (show 2 ≤ n.factorization p by omega)]
      linarith [(cut p hp).2.2.2]
    · have ha : 0 < n.factorization p := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
          (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
      have : n.factorization p = 1 ∨ n.factorization p = 2 := by omega
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2, two_mul]
  have h4 : log 4 ≤ 139/100 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; linarith [log_two_lt_d9]
  have hY' : 256 ≤ Y := hY
  have hYL : 256*Y ≤ L := by nlinarith [mul_nonneg hY0 (sub_nonneg.mpr hY')]
  have hlog : log L ≤ 3/64*Y := hhi
  have hlog0 : 0 ≤ log L := by change 0 ≤ log (log n); linarith
  have hU' := mul_le_mul hU (show 2*log L ≤ 2*(3/64*Y) by linarith) (by positivity)
    (show 0 ≤ Y/5 by positivity)
  have hS' := hS.trans (mul_le_mul_of_nonneg_right h4 (show 0 ≤ 7/10*L by positivity))
  have hT' := hT.trans (mul_le_mul_of_nonneg_right h4 (show 0 ≤ 6/5*Y by positivity))
  nlinarith only [hdecomp,hSq,hYL,hS',hT',hU',hL0]

end CA279609


namespace CA279609
open Real Set Finset OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

/-- The same bound applies to every supporting exponent at the upper endpoint. -/
theorem exponent_cap {e : ℝ} {n : ℕ} (hn : 2 < n) (he : 0 < e) (H : Supports e n)
    (hL : 65536 ≤ log n) : e * log n * log (log n) ≤ 3/2 := by
  obtain ⟨p,hp,hw⟩ := large_prime_power hL
  have h := mul_lt_mul_of_pos_left hw he
  have hp' := prime_weight hn he H hp
  linarith

theorem theta_1024 : 100 ≤ Chebyshev.theta 1024 := by
  have h := Chebyshev.theta_ge 1024
  norm_num at h
  have h10 : log 1024 = 10 * log 2 := by rw [show (1024:ℝ)=2^10 by norm_num,log_pow]; norm_num
  have h11 : log 1025 ≤ 11 * log 2 := by
    calc
      _ ≤ log ((2:ℝ)^11) := log_le_log (by norm_num) (by norm_num)
      _ = _ := by rw [log_pow]; norm_num
  linarith [log_two_gt_d9,log_two_lt_d9]

/-- Every prime up to 1024 divides any maximizer with this small an exponent. -/
theorem lower_endpoint {e : ℝ} {m : ℕ} {L : ℝ} (hm : 1 < m) (he : 0 < e)
    (H : Supports e m) (hL : 65536 ≤ L) (hcap : e*L*log L ≤ 3/2) :
    5040 < m ∧ 100 ≤ log m := by
  have hL0 : 0 < L := by linarith
  have hsmall : e*log L < 1/1025 := by
    have h1 : e*log L ≤ (3/2)/L := (le_div_iff₀ hL0).mpr (by linarith)
    apply lt_of_le_of_lt h1
    apply (div_lt_iff₀ hL0).2
    linarith
  have hsub : Nat.primesLE 1024 ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp1,hprime⟩ := Nat.mem_primesLE.mp hp
    apply hprime.mem_primeFactors _ (by omega)
    by_contra hd
    have hpR : (p:ℝ) ≤ 1024 := by exact_mod_cast hp1
    have hlog := log_le_log (show (0:ℝ)<p by exact_mod_cast hprime.pos) (show (p:ℝ) ≤ L by linarith)
    have hlow : 1/(1025:ℝ) ≤ 1/((p:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [missing_prime hm H hprime hd, mul_le_mul_of_nonneg_left hlog he.le]
  have hdvd : primorial 1024 ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m)
  have ht : Chebyshev.theta 1024 ≤ log m := by
    rw [Chebyshev.theta_eq_log_primorial]
    norm_num only [Nat.floor_ofNat]
    apply log_le_log (by exact_mod_cast primorial_pos 1024)
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < m) hdvd
  have hl := theta_1024.trans ht
  refine ⟨?_,hl⟩
  by_contra! h
  have h2 := log_le_log (show (0:ℝ) < m by exact_mod_cast (by omega : 0 < m))
    (show (m:ℝ) ≤ (2:ℝ)^13 by norm_num; exact_mod_cast (by omega : m ≤ 8192))
  rw [log_pow] at h2
  norm_num at h2
  linarith [log_two_lt_d9]

theorem h2 : OMA.R_oeis_a279609_R1.H2 := by
  intro m n hm hn hmn hadj hcut
  obtain ⟨e,he,hm',hn',heq⟩ := common_support hm hn hmn hadj
  have hn2 : 2 < n := by
    have h := log_le_sub_one_of_pos (show (0:ℝ)<n by exact_mod_cast (by have := hn.1; omega : 0<n))
    by_contra! hle
    linarith [show (n:ℝ) ≤ 2 by exact_mod_cast hle]
  have hc := exponent_cap hn2 he hn' (by linarith)
  obtain ⟨h5040,h100⟩ := lower_endpoint hm.1 he hm' (by linarith : 65536 ≤ log n) hc
  have H {k : ℕ} (hk : 0 < k) :
      exp (score e k) * exp (e*log k) = (sigma 1 k : ℝ) / k := by
    rw [← exp_add]; simp [score,height,exp_sub,exp_log,show (0:ℝ)<k by exact_mod_cast hk,
      show 0 < (sigma 1 k : ℝ) by positivity]
  refine ⟨h5040,h100,e,exp (score e m),he,exp_pos _,H (by omega),heq ▸ H (by omega),?_⟩
  intro s hs
  have hs1 : 1 ≤ s := by linarith [hs.1]
  have hnpos : 0 ≤ e * log n := by have := hs.2; nlinarith [mul_nonneg he.le (by linarith : 0 ≤ log n)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs.2 he.le)
    (log_le_log (by linarith) hs.2) (log_nonneg hs1) hnpos).trans hc
end CA279609

theorem OMA.solution : OMA.R_oeis_a279609_R1.H2 := CA279609.h2


