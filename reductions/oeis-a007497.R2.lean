import OMAStatements.S_oeis_a007497

-- Reduction oeis-a007497.R2 of A007497: a(1) = 2, a(n) = sigma(a(n-1)).
-- Credit: @mariebks
-- The argument for the upper bound uses Robin (1984), Theorem 2, and exact finite checks.
-- Proof and certificates: https://github.com/mariebks/open-math-agents/tree/af615c1c62af959ed62bdff342f0582e34cafb5c/A007497-upper

namespace OMA.R_oeis_a007497_R2

open Real OMA.S_oeis_a007497

private lemma increasing_R {v w : ℝ} (hv : 1 ≤ v) (hvw : v ≤ w) : (891 / 500 * v + 649 / 1000 / v) ≤ (891 / 500 * w + 649 / 1000 / w) := by
  have hw : 1 ≤ w := hv.trans hvw
  have vp : 0 < v := by linarith
  have wp : 0 < w := by linarith
  have hp : (1:ℝ) ≤ v*w := one_le_mul_of_one_le_of_one_le hv hw
  have hc : 0 ≤ 891/500 - (649/1000)/(v*w) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (mul_pos vp wp)).mpr
    linarith
  have he : (891 / 500 * w + 649 / 1000 / w) - (891 / 500 * v + 649 / 1000 / v) = (w-v)*(891/500-(649/1000)/(v*w)) := by
    field_simp; ring
  exact sub_nonneg.mp (he ▸ mul_nonneg (sub_nonneg.mpr hvw) hc)

private lemma large_log (x : ℝ) (hx : 32768 ≤ x) : 10 ≤ log x := by
  have t : log (2^15:ℝ) ≤ log x := log_le_log (by positivity) (by norm_num; exact hx)
  rw [log_pow] at t
  norm_num at t
  linarith only [t,Real.log_two_gt_d9]

private lemma log_log_bound {s : ℝ} (hs : 10 ≤ s) : log (log (2*s)) ≤ s/9 := by
  have sp : 0 < s := by linarith
  have lt20 : log 20 < 3 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 10
    norm_num [Finset.sum_range_succ] at h
    linarith
  have log2s : log (2*s) ≤ 3*s/10 := calc
    log (2*s) = log 20+log (s/10) := by rw [← log_mul (by norm_num) (by positivity)]; congr 1; ring
    _ ≤ 3*s/10 := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0<s/10)]
  have lp : 0 < log (2*s) := log_pos (by linarith)
  calc
    _ ≤ log (3*s/10) := log_le_log lp log2s
    _ = log 3+log (s/10) := by rw [← log_mul (by norm_num) (by positivity)]; congr 1; ring
    _ ≤ s/9 := by linarith [Real.log_three_lt_d9,Real.log_le_sub_one_of_pos (by positivity : 0<s/10)]

private lemma log_bounds {x : ℝ} (hx : 1000 ≤ x) : 3 ≤ log x ∧ x ≤ (2058 + (x - 1000) * log (2 * log x)) := by
  have h := log_le_log (by norm_num : (0:ℝ)<3^3) (by nlinarith : (3:ℝ)^3 ≤ x)
  rw [log_pow] at h
  norm_num at h
  have hs : 3 ≤ log x := by linarith [Real.log_three_gt_d9]
  have h2 := log_le_log (by norm_num : (0:ℝ)<3) (by linarith : 3 ≤ 2*log x)
  have h1 : 1 ≤ log (2*log x) := by linarith [Real.log_three_gt_d9]
  exact ⟨hs,by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h1)]⟩

private lemma tail_upper {x : ℝ} (hx : 32768 ≤ x) :
    let envelope := 2058 + (x - 1000) * log (2 * log x)
    891 / 500 * log envelope + 649 / 1000 / log envelope < 2 * log x := by
  let envelope := 2058 + (x - 1000) * log (2 * log x)
  have xp : 0 < x := by linarith
  let s := log x
  have hs : 10 ≤ s := large_log x hx
  have sp : 0 < s := by linarith
  let t := log (2*s)
  have h9 : log (3^2:ℝ) ≤ t := log_le_log (by positivity) (by dsimp [s] at hs ⊢; nlinarith)
  rw [log_pow] at h9
  norm_num at h9
  have ht : 2058 ≤ 1000*t := by linarith [Real.log_three_gt_d9]
  have tp : 0 < t := by linarith
  have he : envelope ≤ x*t := by change 2058+(x-1000)*t ≤ x*t; linarith
  have hxE := (log_bounds (by linarith : 1000 ≤ x)).2
  have hEp : 0 < envelope := xp.trans_le hxE
  have hw : s ≤ log envelope := log_le_log xp hxE
  have hv : log envelope ≤ s+s/9 := calc
    _ ≤ log (x*t) := log_le_log hEp he
    _ = s+log t := log_mul xp.ne' tp.ne'
    _ ≤ _ := add_le_add_right (log_log_bound hs) _
  have hd : (649/1000:ℝ)/log envelope ≤ (649/1000)/10 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hs.trans hw)
  change 891/500 * log envelope+649/1000/log envelope < 2*s
  linarith

private lemma step_eq (n : ℕ) (hn : 1 ≤ n) : a (n+1) = ArithmeticFunction.sigma 1 (a n) := by
  cases n with
  | zero => omega
  | succ n => rfl

private lemma orbit_size (n : ℕ) (hn : 1 ≤ n) : n+1 ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [step_eq n hn,ArithmeticFunction.sigma_one_apply]
    let m := a n
    have hm : 1 < m := by dsimp [m]; omega
    have hsub : ({1,m} : Finset ℕ) ⊆ m.divisors := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl|hd
      · simp [ne_zero_of_lt hm]
      · have := Finset.mem_singleton.mp hd
        subst d
        simp [ne_zero_of_lt hm]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => d) hsub (by intros; omega)
    rw [Finset.sum_pair (by omega : 1 ≠ m)] at hsum
    change n+1+1 ≤ ∑ d ∈ m.divisors, d
    change n+1 ≤ m at ih
    omega

/-- The lower inequality in Cloitre's conjecture. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → (1 / 2 : ℝ) * log n < (a (n+1) : ℝ) / a n

/-- Ianakiev's divisibility conjecture. -/
def H2 : Prop := ∀ n : ℕ, 34 < n → 9 ∣ a n

/-- A rounded consequence of Robin's unconditional Theorem 2 (1984). -/
def H3 : Prop := ∀ m : ℕ, 1000 ≤ m →
  (ArithmeticFunction.sigma 1 m : ℝ) / m ≤ 891 / 500 * log (log m) + 649 / 1000 / log (log m)

/-- Finite orbit and finite analytic checks, with all constants as in verify.py. -/
def H4 : Prop :=
  (∀ n : ℕ, 2 ≤ n → n < 1000 → (a (n+1) : ℝ) / a n < 2*log n) ∧
  log (a 1000) ≤ 2058 ∧
  ∀ n : ℕ, 1000 ≤ n → n < 32768 →
    let v := log (2058 + ((n : ℝ) - 1000) * log (2 * log n))
    891 / 500 * v + 649 / 1000 / v < 2 * log n

/-- The upper half of Cloitre's inequality at every index in the project statement. -/
theorem upper_of_robin_and_checks (hr : H3) (hf : H4) :
    ∀ n : ℕ, 2 ≤ n → (a (n+1) : ℝ) / a n < 2*log n := by
  obtain ⟨hpref,hstart,hbridge⟩ := hf
  have step (n : ℕ) (hn : 1000 ≤ n) (he : log (a n) ≤ (2058 + ((n : ℝ) - 1000) * log (2 * log n))) :
      (a (n+1) : ℝ) / a n < 2*log n := by
    have ha := orbit_size n (by omega)
    have hnr : (1000:ℝ) ≤ n := by exact_mod_cast hn
    have hsize : (n:ℝ) ≤ a n := by exact_mod_cast (by omega : n ≤ a n)
    have hla := (log_bounds (hnr.trans hsize)).1
    have hv : 1 ≤ log (log (a n)) := by
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) hla,Real.log_three_gt_d9]
    have hw : log (log (a n)) ≤ log ((2058 + ((n : ℝ) - 1000) * log (2 * log n))) := log_le_log (by linarith) he
    rw [step_eq n (by omega)]
    apply lt_of_le_of_lt (hr _ (by omega))
    apply lt_of_le_of_lt (increasing_R hv hw)
    by_cases h : n < 32768
    · exact hbridge n hn h
    · exact tail_upper (by exact_mod_cast (by omega : 32768 ≤ n))
  intro n hn
  by_cases h : n < 1000
  · exact hpref n hn h
  · have h1000 : 1000 ≤ n := by omega
    apply step n h1000
    clear hn h
    induction n, h1000 using Nat.le_induction with
    | base =>
      change log (a 1000) ≤ 2058 + ((1000:ℝ)-1000)*log (2*log 1000)
      linarith only [hstart]
    | succ n hn ih =>
      have hprev := step n hn ih
      have ha := orbit_size n (by omega)
      have has := orbit_size (n+1) (by omega)
      have ha' : (0:ℝ) < a n := by exact_mod_cast (by omega : 0 < a n)
      have has' : (0:ℝ) < a (n+1) := by exact_mod_cast (by omega : 0 < a (n+1))
      have hnr : (1000:ℝ) ≤ n := by exact_mod_cast hn
      have hn' : (0:ℝ)<n := by linarith
      have hlog := (log_bounds hnr).1
      have hplus := Real.log_le_log (by positivity : (0:ℝ) < (a (n+1):ℝ)/(a n)) hprev.le
      rw [Real.log_div has'.ne' ha'.ne'] at hplus
      have hinc : log (2*log (n:ℝ)) ≤ log (2*log ((n:ℝ)+1)) :=
        Real.log_le_log (by linarith) (by linarith [Real.log_le_log hn' (by linarith : (n:ℝ) ≤ n+1)])
      push_cast
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n+1-1000) (sub_nonneg.mpr hinc)]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a007497.main := by
  intro lower divisible robin finite
  exact ⟨fun n hn => ⟨lower n hn, upper_of_robin_and_checks robin finite n hn⟩, divisible⟩

end OMA.R_oeis_a007497_R2
