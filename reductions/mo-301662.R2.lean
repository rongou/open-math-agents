import OMAStatements.S_mo_301662
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Complex.ExponentialBounds

-- Uses note #526349
-- The coprime-cofactor argument is adapted from the first reduction.
-- H1 is the large-x part of Panaitopol's Theorem 2, Acta Arith. 94 (2000), 373–381.
-- H2 is finite for fixed d. The prime-counting and size bounds are unconditional.

open Real
namespace OMA.R_mo_301662_R2

theorem primeCounting_lt {x : ℕ} (hx : 2 ≤ x) : Nat.primeCounting x < x := by
  have hsubset : x.primesLE ⊆ Finset.Icc 2 x := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hprime.two_le, hle⟩
  have hcard := Finset.card_le_card hsubset
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at hcard
  omega

theorem primeCounting_square_pos {n : ℕ} (hn : 1 < n) :
    0 < Nat.primeCounting (n ^ 2) := by
  apply Nat.pos_of_ne_zero
  intro h
  have hsmall := Nat.primeCounting_eq_zero_iff.mp h
  have hs : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem collision_data {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n)
    (heq : (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) = 
      (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ)) :
    ∃ d u v k : ℕ, d = m.gcd n ∧ d * u = m ∧ d * v = n ∧ 2 ≤ d ∧ 0 < u ∧ u < v ∧ u.Coprime v ∧ 0 < k ∧ k < d ^ 2 ∧
      Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 ∧
      Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 := by
  have hgt : 1 < m := by
    by_contra! hle
    have hm1 : m = 1 := by omega
    have hnpos : 0 < Nat.primeCounting (n ^ 2) := primeCounting_square_pos (by omega)
    have hrpos : 0 < (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) := by
      have hn : 0 < n := by omega
      exact div_pos (by exact_mod_cast hnpos) (by positivity)
    rw [hm1] at heq
    have hzero : (0 : ℚ) = (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) := by
      simpa using heq
    exact hrpos.ne' hzero.symm
  let d := Nat.gcd m n
  let u := m / d
  let v := n / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n (by omega)
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hd
  have hmu : d * u = m := by
    simpa only [Nat.mul_comm d u] using Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hnv : d * v = n := by
    simpa only [Nat.mul_comm d v] using Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hu0
    simp [hu0] at hmu
    omega
  have huv : u < v :=
    Nat.lt_of_mul_lt_mul_left (a := d) (by simpa only [hmu, hnv] using hmn)
  have hmul : Nat.primeCounting (m ^ 2) * n ^ 2 = 
      Nat.primeCounting (n ^ 2) * m ^ 2 := by
    have hmRat : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have hnRat : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    have heqQ := (div_eq_div_iff (pow_ne_zero 2 hmRat.ne') (pow_ne_zero 2 hnRat.ne')).mp heq
    exact_mod_cast heqQ
  let A := Nat.primeCounting ((d * u) ^ 2)
  let B := Nat.primeCounting ((d * v) ^ 2)
  have hcross : A * v ^ 2 = B * u ^ 2 := by
    have hs : A * (d * v) ^ 2 = B * (d * u) ^ 2 := by
      simpa only [A, B, hmu, hnv] using hmul
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
    calc
      d ^ 2 * (A * v ^ 2) = A * (d * v) ^ 2 := by ring
      _ = B * (d * u) ^ 2 := hs
      _ = d ^ 2 * (B * u ^ 2) := by ring
  have hdiv : u ^ 2 ∣ A := ((hcop.pow_left 2).pow_right 2).dvd_of_dvd_mul_right (by
    rw [hcross]
    exact dvd_mul_of_dvd_right dvd_rfl B)
  obtain ⟨k, hk⟩ := hdiv
  have hkb : B = k * v ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hu 2)
    calc
      B * u ^ 2 = A * v ^ 2 := hcross.symm
      _ = (k * v ^ 2) * u ^ 2 := by rw [hk]; ring
  have hpos : 0 < A := by
    simpa only [A, hmu] using primeCounting_square_pos hgt
  have hkp : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hk0
    simp [hk0] at hk
    omega
  have hab : A < (d * u) ^ 2 := by
    have hs : 2 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    simpa only [A, hmu] using (primeCounting_lt (x := m ^ 2) (by omega))
  have hkl : k < d ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := u ^ 2)
    calc
      u ^ 2 * k = A := hk.symm
      _ < (d * u) ^ 2 := hab
      _ = u ^ 2 * d ^ 2 := by ring
  have hd2 : 2 ≤ d := by
    by_contra! h
    have hd1 : d = 1 := by omega
    rw [hd1] at hkl
    norm_num at hkl
    omega
  exact ⟨d, u, v, k, rfl, hmu, hnv, hd2, hu, huv, hcop, hkp, hkl,
    by simpa only [A, Nat.mul_comm k (u ^ 2)] using hk, hkb⟩

lemma square_chebyshev (n : ℕ) (hn : 2 ≤ n) :
    (Nat.primeCounting (n ^ 2) : ℝ) * log n ≤ log 4 * (n : ℝ) ^ 2 + (n : ℝ) * log n := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hnpos : 0 < (n : ℝ) := by linarith
  have h := Chebyshev.pi_le_log4_mul_div (x:=(n : ℝ) ^ 2) (by nlinarith)
  have hf : ⌊(n : ℝ) ^ 2⌋₊ = n ^ 2 := by rw [← Nat.cast_pow, Nat.floor_natCast]
  rw [hf, Real.sqrt_sq hnpos.le] at h
  have hl := Real.log_pos hn1
  calc
    _ ≤ (log 4 * (n : ℝ) ^ 2/log n + n) * log n := mul_le_mul_of_nonneg_right h hl.le
    _ = _ := by field_simp


theorem effective_density_bound {n B : ℕ} (hn : 2 ≤ n) (hmass : n ^ 2 ≤ B * Nat.primeCounting (n ^ 2)) :
    n ≤ 4 ^ B + 3 * B ^ 2 := by
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have lv := Real.log_nonneg hi
  have H := square_chebyshev n hn
  have hmass' : (n : ℝ) ^ 2 ≤ (B : ℝ) * (Nat.primeCounting (n ^ 2) : ℝ) := by exact_mod_cast hmass
  have productBound := mul_le_mul_of_nonneg_right hmass' lv
  have upper := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg B)
  have first : (n : ℝ) * log n ≤ (B : ℝ) * ((n : ℝ) * log 4 + log n) := by
    apply (mul_le_mul_iff_right₀ np).mp
    linarith only [productBound, upper]
  have lfour : log 4 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have e : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith only [h, e]
  have haux : (n : ℝ) * log 4 + log n ≤ 3 * (n : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left lfour np.le, Real.log_le_sub_one_of_pos np]
  have hlog : log n ≤ 3 * (B : ℝ) := by
    apply (mul_le_mul_iff_right₀ np).mp
    linarith only [first.trans (mul_le_mul_of_nonneg_left haux (Nat.cast_nonneg B))]
  let A : ℝ := 4 ^ B
  have hA : 0 < A := by dsimp [A]; positivity
  have eql : log A = (B : ℝ) * log 4 := by simp [A, Real.log_pow]
  have lelog := Real.log_le_sub_one_of_pos (div_pos hA np)
  rw [Real.log_div hA.ne' np.ne', eql] at lelog
  have lower := mul_le_mul_of_nonneg_left lelog np.le
  rw [show (n : ℝ) * (A/(n : ℝ)-1) = A-n by field_simp] at lower
  have realResult : (n : ℝ) ≤ A + 3 * (B : ℝ) ^ 2 := by
    linarith only [lower, first, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg B)]
  dsimp [A] at realResult
  exact_mod_cast realResult

theorem scaled_index_bound {d v k : ℕ} (hn : 2 ≤ d * v) (hk : 0 < k)
    (ec : Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2) :
    d * v ≤ 4 ^ ((d ^ 2 + k-1)/k) + 3 * ((d ^ 2 + k-1)/k) ^ 2 := by
  apply effective_density_bound hn
  rw [ec, mul_pow]
  have hb : d ^ 2 ≤ k * ((d ^ 2 + k-1)/k) := by
    rw [← Nat.ceilDiv_eq_add_pred_div]
    exact (ceilDiv_le_iff_le_mul hk).mp le_rfl
  calc
    d ^ 2 * v ^ 2 ≤ (k * ((d ^ 2 + k-1)/k)) * v ^ 2 := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

theorem prime_count_trial_division (n : ℕ) :
    Nat.primeCounting n = (List.range (n + 1)).countP (fun a : ℕ =>
      decide (2 ≤ a) && (List.range (a.sqrt + 1)).all
        (fun t : ℕ => decide (2 ≤ t → ¬ t ∣ a))) := by
  change (List.range (n + 1)).countP (fun a => decide a.Prime) = _
  apply congrArg (fun f : ℕ → Bool => (List.range (n + 1)).countP f)
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun t ht ht2 => h t ht2 ht⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun t ht2 ht => h t ht ht2⟩

set_option maxRecDepth 7500 in
theorem trial_count_700 : Nat.primeCounting 700 = 125 := by
  rw [prime_count_trial_division]
  decide +kernel

set_option maxRecDepth 7000 in
theorem prime_count_anchor (x : ℕ) (hx : 700 ≤ x) : 4 * Nat.primeCounting x < x := by
  have ht : Nat.totient 210 = 48 := by decide +kernel
  have h := Nat.primeCounting_add_le (a:=210) (k:=700) (by decide) (by decide) (x-700)
  rw [show 700 + (x-700) = x by omega, trial_count_700, ht] at h
  omega

theorem square_interval {l n u : ℕ} (hl : l ≤ n) (hu : n ≤ u)
    (hc : 4 * Nat.primeCounting (u ^ 2) < l ^ 2) :
    4 * Nat.primeCounting (n ^ 2) < n ^ 2 := by
  have hl2 := Nat.pow_le_pow_left hl 2
  have hu2 := Nat.monotone_primeCounting (Nat.pow_le_pow_left hu 2)
  omega

set_option maxRecDepth 7000 in
theorem quarter_square (n : ℕ) (hn : 11 ≤ n) : 4 * Nat.primeCounting (n ^ 2) < n ^ 2 := by
  by_cases big : 27 ≤ n
  · exact prime_count_anchor _ (le_trans (by decide : 700 ≤ 27 ^ 2) (Nat.pow_le_pow_left big 2))
  by_cases h11 : n ≤ 11
  · apply square_interval (l:=11) (u:=11) (by omega) h11
    rw [prime_count_trial_division]
    decide +kernel
  by_cases h12 : n ≤ 12
  · apply square_interval (l:=12) (u:=12) (by omega) h12
    rw [prime_count_trial_division]
    decide +kernel
  by_cases h13 : n ≤ 13
  · apply square_interval (l:=13) (u:=13) (by omega) h13
    rw [prime_count_trial_division]
    decide +kernel
  by_cases h15 : n ≤ 15
  · apply square_interval (l:=14) (u:=15) (by omega) h15
    rw [prime_count_trial_division]
    decide +kernel
  by_cases h17 : n ≤ 17
  · apply square_interval (l:=16) (u:=17) (by omega) h17
    rw [prime_count_trial_division]
    decide +kernel
  by_cases h20 : n ≤ 20
  · apply square_interval (l:=18) (u:=20) (by omega) h20
    rw [prime_count_trial_division]
    decide +kernel
  by_cases h24 : n ≤ 24
  · apply square_interval (l:=21) (u:=24) (by omega) h24
    rw [prime_count_trial_division]
    decide +kernel
  by_cases h26 : n ≤ 26
  · apply square_interval (l:=25) (u:=26) (by omega) h26
    rw [prime_count_trial_division]
    decide +kernel
  omega

set_option maxRecDepth 7000 in
theorem small_count (i : Fin 11) :
    Nat.primeCounting (i.val ^ 2) = ([0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25] : List ℕ).getD i.val 0 := by
  fin_cases i <;> rw [prime_count_trial_division] <;> decide +kernel

theorem small_index_excluded {m n : ℕ} (hm : 1 ≤ m) (hm10 : m ≤ 10) (hlt : m < n)
    (e : (Nat.primeCounting (m ^ 2) : ℚ)/(m ^ 2 : ℚ) = (Nat.primeCounting (n ^ 2) : ℚ)/(n ^ 2 : ℚ)) : False := by
  have hmQ : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have q := (div_eq_div_iff (pow_ne_zero 2 hmQ.ne') (pow_ne_zero 2 hnQ.ne')).mp e
  have hpair : Nat.primeCounting (m ^ 2) * n ^ 2 = Nat.primeCounting (n ^ 2) * m ^ 2 := by exact_mod_cast q
  let i : Fin 11 := ⟨m, by omega⟩
  have hmcount := small_count i
  change Nat.primeCounting (m ^ 2) = _ at hmcount
  by_cases hnsmall : n ≤ 10
  · let j : Fin 11 := ⟨n, by omega⟩
    have hj := small_count j
    change Nat.primeCounting (n ^ 2) = _ at hj
    rw [hmcount, hj] at hpair
    have table : ∀ a b : Fin 11, 1 ≤ a.val → a.val < b.val →
        ([0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25] : List ℕ).getD a.val 0 * b.val ^ 2 ≠
        ([0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25] : List ℕ).getD b.val 0 * a.val ^ 2 := by decide +kernel
    exact table i j hm hlt hpair
  have hnlarge := quarter_square n (by omega)
  by_cases hm1 : m = 1
  · subst m
    have hp := primeCounting_square_pos (n:=n) (by omega)
    simp at hpair
    omega
  have tbl : ∀ a : Fin 11, 2 ≤ a.val → a.val ^ 2 ≤
      4 * ([0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25] : List ℕ).getD a.val 0 := by decide +kernel
  have hbase := tbl i (by change 2 ≤ m; omega)
  rw [← hmcount] at hbase
  change m ^ 2 ≤ 4 * Nat.primeCounting (m ^ 2) at hbase
  have hhigh := Nat.mul_lt_mul_of_pos_right hnlarge (pow_pos (by omega : 0 < m) 2)
  have hlow := Nat.mul_le_mul_right (n ^ 2) hbase
  nlinarith only [hhigh, hlow, hpair]

theorem gcd_two_bound {m n : ℕ} (hm : 1 ≤ m) (hlt : m < n)
    (e : (Nat.primeCounting (m ^ 2) : ℚ)/(m ^ 2 : ℚ) = (Nat.primeCounting (n ^ 2) : ℚ)/(n ^ 2 : ℚ)) :
    3 ≤ m.gcd n := by
  by_contra! h
  obtain ⟨d, u, v, k, ed, em, en, hd, hu, huv, _, hk, _, _, ec⟩ := collision_data hm hlt e
  have ed2 : d = 2 := by omega
  rw [ed2] at en ec
  by_cases hsmall : m ≤ 10
  · exact small_index_excluded hm hsmall hlt e
  have hq := quarter_square n (by omega)
  rw [←en, ec] at hq
  have hl := Nat.mul_le_mul_right (v ^ 2) (show 1 ≤ k by omega)
  nlinarith only [hl, hq]

/-- Panaitopol, Acta Arith. 94 (2000), Theorem 2, restricted to the range
where both estimates in its proof apply. -/
def H1 : Prop :=
  ∀ x a : ℝ, 59 ≤ x → 1 < a → 4 < log x * (log a) ^ 2 →
    (Nat.primeCounting ⌊a * x⌋₊ : ℝ) < a * (Nat.primeCounting ⌊x⌋₊ : ℝ)

theorem close_indices (hp : H1) {m n : ℕ} (hm : 8 ≤ m) (hlt : m < n)
    (eqr : (Nat.primeCounting (m ^ 2) : ℚ)/(m ^ 2 : ℚ) = (Nat.primeCounting (n ^ 2) : ℚ)/(n ^ 2 : ℚ)) :
    2 * log m * (log ((n : ℝ)/m)) ^ 2 ≤ 1 := by
  by_contra! hlong
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : (m : ℝ) < n := by exact_mod_cast hlt
  have hmpos : 0 < (m : ℝ) := by linarith
  have ha : (1 : ℝ) < (n : ℝ)/m := (one_lt_div hmpos).2 hr
  have h := hp ((m : ℝ) ^ 2) (((n : ℝ)/m) ^ 2) (by nlinarith) (by nlinarith) (by
    rw [Real.log_pow, Real.log_pow]
    norm_num
    nlinarith only [hlong])
  rw [show ((n : ℝ)/m) ^ 2 * (m : ℝ) ^ 2 = (n : ℝ) ^ 2 by field_simp,
    ← Nat.cast_pow, Nat.floor_natCast, ← Nat.cast_pow, Nat.floor_natCast] at h
  have hmQ : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have q := (div_eq_div_iff (pow_ne_zero 2 hmQ.ne') (pow_ne_zero 2 hnQ.ne')).mp eqr
  have eqreal : (Nat.primeCounting (m ^ 2) : ℝ) * (n : ℝ) ^ 2
 = (Nat.primeCounting (n ^ 2) : ℝ) * (m : ℝ) ^ 2 := by exact_mod_cast q
  rw [div_pow, div_mul_eq_mul_div] at h
  have qlt := (lt_div_iff₀ (sq_pos_of_pos hmpos)).mp h
  linarith only [qlt, eqreal]

theorem less_than_double {m n : ℕ} (hm : 8 ≤ m)
    (h : 2 * log m * (log ((n : ℝ)/m)) ^ 2 ≤ 1) : n < 2 * m := by
  by_contra! hfar
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 2 * (m : ℝ) ≤ n := by exact_mod_cast hfar
  have hmr := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hm'
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlm : (2 : ℝ) ≤ log m := by linarith only [hmr, h8, Real.log_two_gt_d9]
  have htwo : (2 : ℝ) ≤ (n : ℝ)/m := (le_div_iff₀ (by linarith : 0 < (m : ℝ))).2 hr
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) htwo
  have ha : (2 : ℝ)/3 ≤ log ((n : ℝ)/m) := by linarith only [hlog, Real.log_two_gt_d9]
  have H : (1 : ℝ) < 2 * log m * (log ((n : ℝ)/m)) ^ 2 := calc
    _ < 2 * 2 * ((2 : ℝ)/3) ^ 2 := by norm_num
    _ ≤ _ := by gcongr
  linarith

theorem cofactor_growth {m u v : ℕ} (hm : 1 ≤ m) (hu : 0 < u) (huv : u < v)
    (h : 2 * log m * (log ((v : ℝ)/u)) ^ 2 ≤ 1) : 2 * log m ≤ ((u : ℝ) + 1) ^ 2 := by
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have huv' : (u : ℝ) + 1 ≤ v := by exact_mod_cast huv
  have hpos : 0 < (u : ℝ) + 1 := by linarith
  have hr : ((u : ℝ) + 1)/u ≤ (v : ℝ)/u := div_le_div_of_nonneg_right huv' hu'.le
  have hlow := Real.one_sub_inv_le_log_of_pos (div_pos hpos hu')
  have he : 1-(((u : ℝ) + 1)/u)⁻¹ = 1/((u : ℝ) + 1) := by
    rw [inv_div]; field_simp; ring
  rw [he] at hlow
  have hq := hlow.trans (Real.log_le_log (div_pos hpos hu') hr)
  have hz : 0 ≤ 2 * log m := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm)
    linarith
  have H := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) hz).trans h
  rw [div_pow, one_pow, mul_one_div] at H
  simpa using (div_le_iff₀ (sq_pos_of_pos hpos)).mp H


/-- Eliminate simultaneous prime-counting square multiples in this bounded range. -/
def H2 : Prop :=
  ∀ d u v k : ℕ, 3 ≤ d → 2 ≤ u → u < v → v < 2 * u → u.Coprime v →
    0 < k → 4 * k < d ^ 2 → 11 ≤ d * u → d * v ≤ 4 ^ ((d ^ 2 + k-1)/k) + 3 * ((d ^ 2 + k-1)/k) ^ 2 →
    2 * log (d * u : ℕ) * (log ((v : ℝ)/u)) ^ 2 ≤ 1 →
    2 * log (d * u : ℕ) ≤ ((u : ℝ) + 1) ^ 2 →
    Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 →
    Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 → False

theorem ordered_result (hp : H1) (h2 : H2) {m n : ℕ} (hm : 1 ≤ m) (hlt : m < n)
    (eqr : (Nat.primeCounting (m ^ 2) : ℚ)/(m ^ 2 : ℚ) = (Nat.primeCounting (n ^ 2) : ℚ)/(n ^ 2 : ℚ)) : False := by
  obtain ⟨d, u, v, k, ed, em, en, hd, hu, huv, hcop, hk, _, ea, eb⟩ := collision_data hm hlt eqr
  have hm11 : 11 ≤ m := by
    by_contra! h
    exact small_index_excluded hm (by omega) hlt eqr
  have gd := gcd_two_bound hm hlt eqr
  have eff := scaled_index_bound (d:=d) (v:=v) (by omega) hk eb
  rw [←ed] at gd
  have hclose := close_indices hp (by omega) hlt eqr
  have nd := less_than_double (by omega) hclose
  have hv2 : v < 2 * u := Nat.lt_of_mul_lt_mul_left (a:=d) (calc
    d * v = n := en
    _ < 2 * m := nd
    _ = d * (2 * u) := by rw [←em]; ring)
  have he : (n : ℝ)/m = (v : ℝ)/u := by
    rw [←em, ←en]
    push_cast
    have dpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have upos : 0 < (u : ℝ) := by exact_mod_cast hu
    field_simp
  rw [he] at hclose
  have hg := cofactor_growth hm hu huv hclose
  have hq := quarter_square m hm11
  rw [←em, ea, mul_pow] at hq
  have hk4 : 4 * k < d ^ 2 := Nat.lt_of_mul_lt_mul_right
    (show (4 * k) * u ^ 2 < d ^ 2 * u ^ 2 by nlinarith only [hq])
  rw [←em] at hclose hg hm11
  exact h2 d u v k gd (by omega) huv hv2 hcop hk hk4 hm11 eff hclose hg ea eb

theorem main : H1 → H2 → type_of% @OMA.S_mo_301662.main := by
  intro hp h2 m n hm hn eqr
  rcases lt_trichotomy m n with h|h|h
  · exact (ordered_result hp h2 hm h eqr).elim
  · exact h
  · exact (ordered_result hp h2 hn h eqr.symm).elim

end OMA.R_mo_301662_R2
