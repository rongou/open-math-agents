import OMAReductions.R_oeis_a211200_R1

-- Reduction oeis-a211200.R1.H2.R1 of step oeis-a211200.R1.H2
-- Credit: @Eloitor

namespace OMA.R_oeis_a211200_R1_H2_R1

open OMA.S_oeis_a211200 Real

private lemma harmonic_bounds {n : ℕ} (hn : 0 < n) :
    log n + eulerMascheroniConstant ≤ H n ∧
    H n ≤ log ((n : ℝ) + 1) + eulerMascheroniConstant := by
  have heq : H n = (harmonic n : ℝ) := by
    simp only [H, harmonic_eq_sum_Icc, one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [heq]
  have hl := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hu := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  simp only [eulerMascheroniSeq', if_neg hn.ne', eulerMascheroniSeq] at hl hu
  constructor <;> linarith

private lemma exp_gamma_le : exp eulerMascheroniConstant ≤ 2 := by
  apply (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).mp
  linarith [eulerMascheroniConstant_lt_two_thirds, log_two_gt_d9]

-- A tangent to the logarithm at e.
private lemma le_self_of_exp {u : ℝ} (hu : 0 < u) : exp 1 * log u ≤ u := by
  have h := log_le_sub_one_of_pos (div_pos hu (exp_pos 1))
  rw [log_div hu.ne' (exp_pos 1).ne', log_exp] at h
  have hl : log u ≤ u / exp 1 := by linarith
  simpa only [mul_comm] using (le_div_iff₀ (exp_pos 1)).mp hl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a211200.R1.lean#L209-L212 (via LTS Wiki)
private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair (by exact ne_of_lt hp.one_lt)]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a211200.R1.lean#L244-L266 (via LTS Wiki)
private lemma sigma_ge_four_of_mul {d m k : ℕ} (hd : 1 < d) (hdm : d < m) (hmul : d * m = k) :
    1 + d + m + k ≤ ArithmeticFunction.sigma 1 k := by
  rw [ArithmeticFunction.sigma_apply]
  let s : Finset ℕ := {1, d, m, k}
  have hk_gt : m < k := by nlinarith
  have hsub : s ⊆ k.divisors := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    have hk_ne0 : k ≠ 0 := by omega
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨one_dvd k, hk_ne0⟩
    · exact ⟨⟨m, hmul.symm⟩, hk_ne0⟩
    · exact ⟨⟨d, by linarith [mul_comm d x]⟩, hk_ne0⟩
    · exact ⟨dvd_refl x, hk_ne0⟩
  have hle : ∑ x ∈ s, x ^ 1 ≤ ∑ x ∈ k.divisors, x ^ 1 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsum_s : ∑ x ∈ s, x ^ 1 = 1 + d + m + k := by
    simp only [s]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  omega

private lemma sigma_lower {a b : ℕ} (ha : 5 ≤ a) (hb : 5 ≤ b) (h : Nat.Coprime a b) :
    ((a*b : ℕ) : ℝ) + 1 + 2 * √((a*b : ℕ) : ℝ) ≤
      ((ArithmeticFunction.sigma 1 (a*b) : ℕ) : ℝ) := by
  have hdiv : 1 + a + b + a*b ≤ ArithmeticFunction.sigma 1 (a*b) := by
    rcases lt_trichotomy a b with hab | hab | hab
    · exact sigma_ge_four_of_mul (by omega) hab rfl
    · subst b
      have he := h.eq_one_of_dvd (dvd_refl a)
      omega
    · have h' := sigma_ge_four_of_mul (by omega : 1 < b) hab (mul_comm b a)
      omega
  have hreal : 1 + (a : ℝ) + b + a*b ≤ ((ArithmeticFunction.sigma 1 (a*b) : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  rw [Nat.cast_mul]
  have hs : √((a : ℝ)*b) ≤ (a+b : ℝ)/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg ((a : ℝ) - b)]⟩
  linarith

-- To the right of X_m the numerator already exceeds m times the prime divisor sum.
private lemma prime_lower {p m : ℕ} (hp : p.Prime)
    (h : exp ((m : ℝ) / exp eulerMascheroniConstant) ≤ log p + eulerMascheroniConstant) :
    m ≤ f p := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hb := (harmonic_bounds hp.pos).1
  have hH := h.trans hb
  have hh : 0 < H p := (exp_pos _).trans_le hH
  have hm : (m : ℝ) ≤ exp eulerMascheroniConstant * log (H p) := by
    rw [mul_comm, ← div_le_iff₀ (exp_pos _)]
    exact (le_log_iff_exp_le hh).mpr hH
  have hl : 0 ≤ log (H p) := by
    exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg m).trans hm) (exp_pos _)
  have he : (p : ℝ) * exp eulerMascheroniConstant ≤ exp (H p) := by
    simpa only [exp_add, exp_log hp0] using exp_le_exp.mpr hb
  have h₁ : (m : ℝ) ≤ H p := by
    exact hm.trans ((mul_le_mul_of_nonneg_right
      (exp_gamma_le.trans exp_one_gt_two.le) hl).trans (le_self_of_exp hh))
  have h₂ : (p : ℝ) * m ≤ exp (H p) * log (H p) := by
    refine (mul_le_mul_of_nonneg_left hm hp0.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hl
  unfold f
  rw [sigma_one_prime hp, Nat.cast_add, Nat.cast_one]
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  linarith

-- Symmetric logarithm estimate, so the gap can be measured at the left endpoint.
private lemma log_gap {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (log y - log x) * (√y * √x) ≤ y - x := by
  have hy : 0 < y := hx.trans_le hxy
  have hu : 0 < √y := by positivity
  have hv : 0 < √x := by positivity
  have hs := self_le_sinh_iff.mpr (log_nonneg
    ((one_le_div hv).mpr (Real.sqrt_le_sqrt hxy) : 1 ≤ √y / √x))
  rw [sinh_eq, exp_neg, exp_log (div_pos hu hv), inv_div,
    log_div hu.ne' hv.ne', log_sqrt hy.le, log_sqrt hx.le] at hs
  have h : log y - log x ≤ √y / √x - √x / √y := by linarith
  refine (mul_le_mul_of_nonneg_right h (mul_pos hu hv).le).trans_eq ?_
  calc
    (√y / √x - √x / √y) * (√y * √x) = √y ^ 2 - √x ^ 2 := by field_simp
    _ = y - x := by rw [Real.sq_sqrt hy.le, Real.sq_sqrt hx.le]

private lemma harmonic_le_sqrt {n : ℕ} (hn : 55 ≤ n) : H n ≤ √(n : ℝ) := by
  have h55 : (55 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hs : (7 : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hl := le_self_of_exp (show 0 < √(n : ℝ) by linarith)
  rw [log_sqrt hn0.le] at hl
  have hH : H n ≤ 1 + log n := by
    simpa only [H, harmonic_eq_sum_Icc, one_div, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using harmonic_le_one_add_log n
  have hlog := log_nonneg (show (1 : ℝ) ≤ n by linarith)
  nlinarith [exp_one_gt_d9]

-- Within the indicated window the increase in log n is small. The 1/n term
-- accounts for replacing log n by log (n + 1) in the upper harmonic estimate.
private lemma window_log {n m x : ℝ} (hn : 55 ≤ n) (hm : 2 ≤ m)
    (hx : 0 < x) (hwin : n ≤ x + m / 2 * √x * log x) :
    log (n + 1) - log x ≤ m / (2 * √n) * (log x + eulerMascheroniConstant) := by
  have hn0 : 0 < n := by linarith
  have hs : 7 ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
  have hs0 : 0 < √n := by linarith
  have hmx : 1 ≤ x := by
    by_contra! h
    have hl := Real.log_neg hx h
    have hneg := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ m / 2 * √x by positivity) hl.le
    linarith
  have hstep : log (n + 1) - log n ≤ 1 / n := by
    have h := log_le_sub_one_of_pos (show 0 < (n + 1) / n by positivity)
    rw [log_div (by positivity) hn0.ne', add_div, div_self hn0.ne'] at h
    linarith
  have hgap : log n - log x ≤ m / (2 * √n) * log x := by
    rcases le_total n x with h | h
    · exact (sub_nonpos.mpr (log_le_log hn0 h)).trans
        (mul_nonneg (by positivity) (log_nonneg hmx))
    apply le_of_mul_le_mul_right _ (show 0 < √n * √x by positivity)
    refine (log_gap hx h).trans ?_
    have heq : m / (2 * √n) * log x * (√n * √x) = m / 2 * √x * log x := by
      field_simp
    linarith
  have hcorr : 1 / n ≤ m / (2 * √n) * eulerMascheroniConstant := by
    have hg := one_half_lt_eulerMascheroniConstant
    have hmg : 1 ≤ m * eulerMascheroniConstant := by nlinarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hn0 (by positivity)]
    nlinarith [Real.sq_sqrt hn0.le, mul_le_mul_of_nonneg_right hmg hn0.le]
  linarith

private lemma harmonic_pos_log {n : ℕ} (hn : 55 ≤ n) : 1 ≤ H n := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hl := log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  linarith [(harmonic_bounds (show 0 < n by omega)).1, log_two_gt_d9,
    one_half_lt_eulerMascheroniConstant]

private lemma log_weight_bound {n m : ℕ} (hn : 55 ≤ n) (hm : 2 ≤ m)
    {x : ℝ} (hx : 0 < x)
    (hxdef : log x + eulerMascheroniConstant = exp ((m : ℝ) / exp eulerMascheroniConstant))
    (hwin : (n : ℝ) ≤ x + m / 2 * √x * log x) :
    exp eulerMascheroniConstant * log (H n) ≤ m + m / √(n : ℝ) := by
  have hn' : 55 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hn0 : 0 < (n : ℝ) := by linarith
  have hh : 0 < H n := lt_of_lt_of_le zero_lt_one (harmonic_pos_log hn)
  have h := window_log hn' hm' hx hwin
  rw [hxdef] at h
  have hratio : H n / exp ((m : ℝ) / exp eulerMascheroniConstant) ≤
      1 + m / (2 * √(n : ℝ)) := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith [(harmonic_bounds (show 0 < n by omega)).2]
  have hl := log_le_sub_one_of_pos
    (div_pos hh (exp_pos ((m : ℝ) / exp eulerMascheroniConstant)))
  rw [log_div hh.ne' (exp_pos _).ne', log_exp] at hl
  have hlog : log (H n) ≤ m / exp eulerMascheroniConstant + m / (2 * √(n : ℝ)) := by
    linarith
  refine (mul_le_mul_of_nonneg_left hlog (exp_pos _).le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ (exp_pos _).ne']
  apply add_le_add_right
  calc
    _ ≤ 2 * ((m : ℝ) / (2 * √(n : ℝ))) :=
      mul_le_mul_of_nonneg_right exp_gamma_le (by positivity)
    _ = _ := by ring

-- The two extra divisors contribute enough to absorb both error terms.
private lemma absorb_errors {n m : ℝ} (hn : 55 ≤ n) (hm : 2 ≤ m) :
    √n + (n + 1) * (m + m / √n) < m * (n + 1 + 2 * √n) := by
  have hn0 : 0 < n := by linarith
  have hs : 0 < √n := by positivity
  have hsq := Real.sq_sqrt hn0.le
  have haux : n < m * (n - 1) := by nlinarith
  apply lt_of_mul_lt_mul_right _ hs.le
  rw [add_mul, mul_assoc (n+1), add_mul m, div_mul_cancel₀ _ hs.ne']
  nlinarith only [hsq, haux, congrArg (fun z : ℝ => m*z) hsq]

private lemma below_level {n m : ℕ} (hn : 55 ≤ n) (hm : 2 ≤ m)
    (hsig : (n : ℝ) + 1 + 2 * √(n : ℝ) ≤ ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ))
    {x : ℝ} (hx : 0 < x)
    (hxdef : log x + eulerMascheroniConstant = exp ((m : ℝ) / exp eulerMascheroniConstant))
    (hwin : (n : ℝ) ≤ x + m / 2 * √x * log x) : f n < m := by
  have hn' : 55 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hs : (0 : ℝ) < ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hsig
  have he : exp (H n) ≤ (n + 1 : ℝ) * exp eulerMascheroniConstant := by
    simpa only [exp_add, exp_log (by positivity : 0 < (n : ℝ) + 1)] using
      exp_le_exp.mpr (harmonic_bounds (show 0 < n by omega)).2
  unfold f
  apply (Nat.floor_lt' (by omega : m ≠ 0)).mpr
  rw [div_lt_iff₀ hs]
  calc
    _ ≤ √(n : ℝ) + (n + 1 : ℝ) * exp eulerMascheroniConstant * log (H n) :=
      add_le_add (harmonic_le_sqrt hn)
        (mul_le_mul_of_nonneg_right he (log_nonneg (harmonic_pos_log hn)))
    _ ≤ √(n : ℝ) + (n + 1 : ℝ) * (m + m / √(n : ℝ)) := by
      rw [mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (log_weight_bound hn hm hx hxdef hwin) (by positivity))
    _ < m * ((n : ℝ) + 1 + 2 * √(n : ℝ)) := absorb_errors hn' hm'
    _ ≤ _ := mul_le_mul_of_nonneg_left hsig (by positivity)

-- Lucas certificates for the two larger finite witnesses.
private lemma prime5 : Nat.Prime 8814593 := by
  refine lucas_primality _ (3 : ZMod 8814593) (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 8814593 - 1 = 2^15 * 269 by decide, hq.dvd_mul] at hd
  have ht : q = 2 ∨ q = 269 := hd.imp
    (fun h => (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp
  rcases ht with rfl | rfl <;> simp only [Nat.reduceSub, Nat.reduceDiv] <;>
    reduce_mod_char <;> decide

private lemma prime6 : Nat.Prime 2302911971329 := by
  refine lucas_primality _ (13 : ZMod 2302911971329) (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 2302911971329 - 1 = 2^22 * (3 * (29 * 6311)) by decide,
    hq.dvd_mul, hq.dvd_mul, hq.dvd_mul] at hd
  have ht : q = 2 ∨ q = 3 ∨ q = 29 ∨ q = 6311 := by
    rcases hd with h | h | h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
  rcases ht with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceSub, Nat.reduceDiv] <;>
    reduce_mod_char <;> decide

-- Finite analytic task. The intervals are deliberately rounded outwards.
-- Only the bounds on the five real numbers are needed, not any primality tests.
def H1 : Prop :=
  let X := fun m : ℕ => exp (exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant)
  X 2 ∈ Set.Icc 12 13 ∧ X 3 ∈ Set.Icc 120 130 ∧ X 4 ∈ Set.Icc 7000 7500 ∧
  X 5 ∈ Set.Icc 8760000 8810000 ∧ X 6 ∈ Set.Icc 2302880000000 2302910000000

-- One short interval per integer level. No divisor sums or harmonic numbers remain.
def H2 : Prop :=
  ∀ m : ℕ, 7 ≤ m →
    let x := exp (exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant)
    ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ x + m / 2 * √x * log x

lemma finite_witness {x : ℝ} {m p : ℕ} (hp : p.Prime)
    (l u s : ℝ) (k : ℕ) (h : x ∈ Set.Icc l u)
    (hs : s^2 ≤ l) (hk : (2 : ℝ)^k ≤ l) (hu : u ≤ p)
    (hl : (p : ℝ) ≤ l + m / 2 * s * (k * (0.69 : ℝ))) :
    ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ x + m / 2 * √x * log x := by
  refine ⟨p, hp, h.2.trans hu, hl.trans (add_le_add h.1 ?_)⟩
  have hlog : (k : ℝ) * 0.69 ≤ log x := by
    have h' := log_le_log (by positivity) (hk.trans h.1)
    rw [log_pow] at h'
    exact (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9])
      (Nat.cast_nonneg k)).trans h'
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hs.trans h.1))
    (by positivity)) hlog (by positivity) (by positivity)

private lemma coverage (h1 : H1) (h2 : H2) (m : ℕ) (hm : 2 ≤ m) :
    let x := exp (exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant)
    ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ x + m / 2 * √x * log x := by
  by_cases h : 7 ≤ m
  · exact h2 m h
  obtain ⟨h₂, h₃, h₄, h₅, h₆⟩ := h1
  interval_cases m
  · exact finite_witness (by norm_num : Nat.Prime 13) 12 13 3 3 h₂
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_witness (by norm_num : Nat.Prime 137) 120 130 10 6 h₃
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_witness (by norm_num : Nat.Prime 7681) 7000 7500 80 12 h₄
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_witness prime5 8760000 8810000 2900 20 h₅
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_witness prime6 2302880000000 2302910000000 1500000 30 h₆
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem of_level_intervals
    (cover : ∀ m : ℕ, 2 ≤ m →
      let x := exp (exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant)
      ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ x + m / 2 * √x * log x) :
    OMA.R_oeis_a211200_R1.H2 := by
  intro a b ha hb hcop hn hr
  have hf : f 1 = 1 := by norm_num [f, H, ArithmeticFunction.sigma_apply]
  have hm : 2 ≤ f (a*b) := by
    have := hr.2 1 le_rfl (by omega)
    omega
  let m := f (a*b)
  let x := exp (exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant)
  have hx : 0 < x := exp_pos _
  have hxdef : log x + eulerMascheroniConstant =
      exp ((m : ℝ) / exp eulerMascheroniConstant) := by
    unfold x
    rw [log_exp, sub_add_cancel]
  obtain ⟨p, hp, hxp, hpw⟩ := cover m hm
  rcases lt_or_ge p (a*b) with hlt | hge
  · have hl : m ≤ f p := prime_lower hp
      (hxdef.symm.trans_le (add_le_add (log_le_log hx hxp) le_rfl))
    exact (not_lt_of_ge hl) (hr.2 p hp.pos hlt)
  · have hle : ((a*b : ℕ) : ℝ) ≤ p := by exact_mod_cast hge
    exact (lt_irrefl m) (below_level hn hm (sigma_lower ha hb hcop) hx hxdef (hle.trans hpw))

-- Carneiro, Milinovich and Soundararajan, Fourier optimization and prime gaps,
-- Theorem 5 (arXiv:1708.04122) give the premise below assuming RH.
-- This alternative sufficient condition needs no separate numerical estimates.
theorem of_uniform_prime_intervals
    (primes : ∀ x : ℝ, 4 ≤ x → ∃ p : ℕ, p.Prime ∧ x ≤ p ∧
      (p : ℝ) ≤ x + 22 / 25 * √x * log x) : OMA.R_oeis_a211200_R1.H2 := by
  apply of_level_intervals
  intro m hm
  let x := exp (exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hdiv : 1 ≤ (m : ℝ) / exp eulerMascheroniConstant :=
    (one_le_div (exp_pos _)).mpr (exp_gamma_le.trans hm')
  have hx : 4 ≤ x := by
    have hl : 2 ≤ exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant := by
      linarith [exp_le_exp.mpr hdiv, exp_one_gt_d9, eulerMascheroniConstant_lt_two_thirds]
    have he : 4 ≤ exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_one_gt_two]
    exact he.trans (exp_le_exp.mpr hl)
  obtain ⟨p, hp, hxp, hpw⟩ := primes x hx
  refine ⟨p, hp, hxp, hpw.trans (add_le_add le_rfl ?_)⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : (22 : ℝ) / 25 ≤ m / 2) (Real.sqrt_nonneg x))
    (log_nonneg (by linarith : 1 ≤ x))

theorem main : H1 → H2 → OMA.R_oeis_a211200_R1.H2 := by
  intro h1 h2
  exact of_level_intervals (coverage h1 h2)

end OMA.R_oeis_a211200_R1_H2_R1
