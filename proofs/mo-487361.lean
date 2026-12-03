import OMAStatements.S_mo_487361

-- Problem: A bunch of hypergeometric series with converging rate $-1/27$
-- Upstream: formal-conjectures statements/mo-487361.lean:0 (declaration OMA.S_mo_487361.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo487361

-- Half-integer rising products give the factorial form of the binomial weight.
noncomputable def h : ℕ → ℝ
  | 0 => 1
  | n + 1 => h n * ((n : ℝ) + 1 / 2)

lemma h_pos (n : ℕ) : 0 < h n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [h]
    positivity

lemma h_factorial (n : ℕ) :
    h n = ((2*n).factorial : ℝ) / ((n.factorial : ℝ) * 4^n) := by
  induction n with
  | zero => norm_num [h]
  | succ n ih =>
    have hnat : 2 * (n + 1) = 2*n + 1 + 1 := by omega
    rw [h, ih, hnat, Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n),
      Nat.factorial_succ n, pow_succ]
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn, hf]
    <;> ring

noncomputable def b (n : ℕ) : ℝ := (-1)^n * h n ^ 3 / h (3*n)

lemma b_zero : b 0 = 1 := by norm_num [b, h]

lemma b_succ (n : ℕ) : b (n + 1) = b n *
    (-((2 * (n : ℝ) + 1)^3) / ((6*n+1)*(6*n+3)*(6*n+5))) := by
  have hnat : 3 * (n + 1) = 3*n + 1 + 1 + 1 := by omega
  unfold b
  rw [hnat, h, h, h, h, pow_succ (-1 : ℝ)]
  push_cast
  have h0 := (h_pos (3*n)).ne'
  have h1 : 0 < (6*(n : ℝ)+1) := by positivity
  have h3 : 0 < (6*(n : ℝ)+3) := by positivity
  have h5 : 0 < (6*(n : ℝ)+5) := by positivity
  field_simp [h0, h1.ne', h3.ne', h5.ne']
  <;> ring

lemma choose_factorial (m n : ℕ) (hle : n ≤ m) :
    (m.choose n : ℝ) = (m.factorial : ℝ) / ((n.factorial : ℝ)*((m-n).factorial : ℝ)) := by
  apply (eq_div_iff (by positivity)).2
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle

lemma g_succ (n : ℕ) : OMA.S_mo_487361.g (n+1) = -b (n+1) := by
  have a (m : ℕ) : 2*m-m=m := by omega
  have c (m : ℕ) : 3*m-m=2*m := by omega
  have d (m : ℕ) : 6*m-3*m=3*m := by omega
  have e (m : ℕ) : 2*(3*m)=6*m := by omega
  simp only [OMA.S_mo_487361.g, b, h_factorial, e,
    choose_factorial (2*(n+1)) (n+1) (by omega),
    choose_factorial (6*(n+1)) (3*(n+1)) (by omega),
    choose_factorial (3*(n+1)) (n+1) (by omega), a, c, d,
    Nat.add_sub_cancel, pow_succ (-1 : ℝ), pow_mul]
  have h1 : ((n+1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2*(n+1)).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((3*(n+1)).factorial : ℝ) ≠ 0 := by positivity
  have h6 : ((6*(n+1)).factorial : ℝ) ≠ 0 := by positivity
  have hp : (4 : ℝ)^n ≠ 0 := by positivity
  rw [← pow_mul, mul_comm 3 (n + 1), pow_mul]
  field_simp [h1, h2, h3, h6, hp]
  <;> ring

-- Hou and Sun’s Wilf–Zeilberger pair for the logarithm identity.
noncomputable def logF (n : ℕ) : ℕ → ℝ
  | 0 => b n / (2 * (2 * (n : ℝ) + 1))
  | k + 1 => logF n k * (((n : ℝ) + k + 3/2) * (k+1) / (2*n+k+2)^2)

noncomputable def logP (t x : ℝ) : ℝ :=
  4*t*(t+1)*(7*t^2+10*t+4) + (12+74*t+128*t^2+68*t^3)*x +
  (24+76*t+60*t^2)*x^2 + (12+18*t)*x^3

noncomputable def logG (n k : ℕ) : ℝ :=
  let t : ℝ := 2*(n : ℝ)+1
  logF n k * (logP t k / (3*(3*t-2)*(3*t+2)*(t+k+1)^2))

lemma logF_succ (n k : ℕ) :
    logF (n+1) k = logF n k *
      (-(2*(2*(n : ℝ)+1)^3*(2*n+2)^2) * (n+k+3/2) /
        (3*(6*n+1)*(6*n+5)*(2*n+k+2)^2*(2*n+k+3)^2)) := by
  have a : 0 < 6 * (n : ℝ) + 1 := by positivity
  have b : 0 < 6 * (n : ℝ) + 3 := by positivity
  have c : 0 < 6 * (n : ℝ) + 5 := by positivity
  induction k with
  | zero =>
    rw [logF, logF, b_succ]
    push_cast
    have d : 0 < 2*(n : ℝ)+1 := by positivity
    have e : 0 < 2*(n : ℝ)+3 := by positivity
    have f : 0 < 2*(n : ℝ)+2 := by positivity
    field_simp [a.ne', b.ne', c.ne', d.ne', e.ne', f.ne']
    <;> ring
  | succ k ih =>
    rw [logF, logF, ih]
    push_cast
    have d : 0 < 2*(n : ℝ)+k+2 := by positivity
    have e : 0 < 2*(n : ℝ)+k+3 := by positivity
    have f : 0 < 2*(n : ℝ)+k+4 := by positivity
    field_simp [a.ne', c.ne', d.ne', e.ne', f.ne']
    <;> ring

lemma log_wz (n k : ℕ) :
    logF (n+1) k - logF n k = logG n (k+1) - logG n k := by
  rw [logF_succ]
  unfold logG
  rw [logF.eq_2]
  push_cast
  have a : 0 < 6 * (n : ℝ) + 1 := by positivity
  have c : 0 < 6 * (n : ℝ) + 5 := by positivity
  have d : 0 < 2 * (n : ℝ) + k + 2 := by positivity
  have e : 0 < 2 * (n : ℝ) + k + 3 := by positivity
  have h1 : 3*(2*(n : ℝ)+1)-2 = 6*n+1 := by ring
  have h2 : 3*(2*(n : ℝ)+1)+2 = 6*n+5 := by ring
  have h3 : 2*(n : ℝ)+1+(k+1)+1 = 2*n+k+3 := by ring
  have h4 : 2*(n : ℝ)+1+k+1 = 2*n+k+2 := by ring
  rw [h1, h2, h3, h4]
  unfold logP
  field_simp [a.ne', c.ne', d.ne', e.ne']
  <;> ring


open Filter Topology

noncomputable def cen (n : ℕ) : ℝ := h n / n.factorial

lemma cen_pos (n : ℕ) : 0 < cen n := div_pos (h_pos _) (by positivity)

lemma cen_succ (n : ℕ) : cen (n+1) = cen n * (((n : ℝ)+1/2) / (n+1)) := by
  rw [cen, h, Nat.factorial_succ]
  unfold cen
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma cen_bound (n : ℕ) : ((n : ℝ)+1) * cen n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [cen, h]
  | succ n ih =>
    have np : 0 ≤ (n : ℝ) := by positivity
    have np1 : 0 < (n : ℝ) + 1 := by positivity
    have hh : ((n : ℝ)+2) * (n+1/2)^2 ≤ (n+1)^3 := by
      nlinarith
    push_cast
    rw [cen_succ]
    calc
      ((n : ℝ) + 1 + 1) * (cen n * ((n+1/2)/(n+1))) ^ 2
          = cen n ^ 2 * (((n : ℝ)+2) * (n+1/2)^2 / (n+1)^2) := by rw [mul_pow, div_pow]; ring
      _ ≤ cen n ^ 2 * ((n : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply (div_le_iff₀ (by positivity : 0 < ((n : ℝ)+1)^2)).2
        simpa only [pow_succ, mul_comm] using hh
      _ ≤ 1 := by linarith

lemma cen_le_inv_sqrt (n : ℕ) : cen n ≤ (Real.sqrt ((n : ℝ)+1))⁻¹ := by
  have np1 : 0 < (n : ℝ)+1 := by positivity
  apply (sq_le_sq₀ (cen_pos n).le (by positivity)).mp
  rw [inv_pow, Real.sq_sqrt np1.le]
  rw [← one_div]
  exact (le_div_iff₀ np1).2 (by simpa [mul_comm] using cen_bound n)

lemma cen_le_one (n : ℕ) : cen n ≤ 1 := by
  have hp : 0 ≤ (n : ℝ) := by positivity
  have hsq : 0 ≤ cen n ^ 2 := sq_nonneg _
  apply (sq_le_sq₀ (cen_pos n).le zero_le_one).mp
  nlinarith [cen_bound n, mul_nonneg hp hsq]

lemma logF_zero (k : ℕ) : logF 0 k = cen (k+1) / ((k : ℝ)+1) := by
  induction k with
  | zero => norm_num [logF, b_zero, cen, h]
  | succ k ih =>
    rw [logF.eq_2, ih]
    push_cast
    rw [cen_succ (k+1)]
    push_cast
    have hk1 : 0 < (k : ℝ)+1 := by positivity
    have hk2 : 0 < (k : ℝ)+2 := by positivity
    field_simp [hk1.ne', hk2.ne']
    <;> ring

lemma logF_zero_pos (k : ℕ) : 0 < logF 0 k := by
  rw [logF_zero]
  exact div_pos (cen_pos _) (by positivity)

lemma summable_logF_zero : Summable (logF 0) := by
  have hh : Summable (fun n : ℕ => ((n : ℝ)^ (3/2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hs := (summable_nat_add_iff 1).2 hh
  refine hs.of_nonneg_of_le (fun k => (logF_zero_pos k).le) ?_
  intro k
  rw [logF_zero]
  push_cast
  have hpos : 0 < (k : ℝ)+1 := by positivity
  calc
    cen (k+1) / ((k : ℝ)+1)
        ≤ (Real.sqrt ((k : ℝ)+1+1))⁻¹ / ((k : ℝ)+1) := by
      apply div_le_div_of_nonneg_right _ hpos.le
      simpa only [Nat.cast_add, Nat.cast_one] using cen_le_inv_sqrt (k+1)
    _ ≤ (Real.sqrt ((k : ℝ)+1))⁻¹ / ((k : ℝ)+1) := by
      apply div_le_div_of_nonneg_right _ hpos.le
      exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by linarith))
    _ = (((k : ℝ)+1) ^ (3/2 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1/2+1 by norm_num,
        Real.rpow_add hpos, Real.rpow_one, mul_inv, div_eq_mul_inv]

lemma cen_tendsto : Tendsto (fun k : ℕ => cen (k+1)) atTop (𝓝 0) := by
  have htop : Tendsto (fun k : ℕ => (k : ℝ)+2) atTop atTop := by
    refine tendsto_atTop.2 (fun a => ?_)
    filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop :
      Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop) a] with k hk
    linarith
  have hsq := (tendsto_inv_atTop_zero.comp htop).sqrt
  simp only [Real.sqrt_zero, Function.comp_apply, Real.sqrt_inv] at hsq
  apply squeeze_zero (fun k => (cen_pos _).le) _ hsq
  intro k
  convert cen_le_inv_sqrt (k+1) using 2
  push_cast
  ring

lemma b_bound (n : ℕ) : |b n| ≤ (1/9 : ℝ)^n := by
  induction n with
  | zero => norm_num [b_zero]
  | succ n ih =>
    have h1 : 0 < (6*(n : ℝ)+1) := by positivity
    have h2 : 0 < (6*(n : ℝ)+3) := by positivity
    have h3 : 0 < (6*(n : ℝ)+5) := by positivity
    have h4 : 0 < (2*(n : ℝ)+1) := by positivity
    rw [b_succ, abs_mul, pow_succ (1/9 : ℝ)]
    rw [abs_div, abs_neg, abs_of_pos (pow_pos h4 3),
      abs_of_pos (mul_pos (mul_pos h1 h2) h3)]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    apply (div_le_iff₀ (by positivity)).mpr
    have hA : (2*(n : ℝ)+1) ≤ 6*n+1 := by
      linarith [show 0 ≤ (n : ℝ) by positivity]
    have hB : 3*(2*(n : ℝ)+1) ≤ 6*n+5 := by linarith
    calc
      (2*(n : ℝ)+1)^3 = (1/9 : ℝ)*((2*n+1)*(6*n+3)*(3*(2*n+1))) := by ring
      _ ≤ (1/9 : ℝ)*((6*n+1)*(6*n+3)*(6*n+5)) := by gcongr

lemma logF_bound (n k : ℕ) : |logF n k| ≤ |b n| * logF 0 k := by
  induction k with
  | zero =>
    rw [logF.eq_1, logF.eq_1, b_zero]
    norm_num
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (2*(n : ℝ)+1))]
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    linarith [show 0 ≤ (n : ℝ) by positivity]
  | succ k ih =>
    rw [logF.eq_2, logF.eq_2, abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ (((n : ℝ)+k+3/2)*(k+1)/(2*n+k+2)^2))]
    rw [← mul_assoc |b n|]
    calc
      |logF n k| * (((n : ℝ)+k+3/2)*(k+1)/(2*n+k+2)^2)
          ≤ (|b n| * logF 0 k) * (((n : ℝ)+k+3/2)*(k+1)/(2*n+k+2)^2) := by gcongr
      _ ≤ _ := by
        have hf := (logF_zero_pos k).le
        have hn : 0 ≤ (n : ℝ) := by positivity
        have hk : 0 ≤ (k : ℝ) := by positivity
        push_cast
        norm_num
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        rw [mul_right_comm (n + k + 3/2 : ℝ), mul_right_comm (↑k + 3/2 : ℝ)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg hn (sq_nonneg (k : ℝ)),
          mul_nonneg hk (sq_nonneg (n : ℝ)), mul_nonneg hn hk]

lemma logF_summable (n : ℕ) : Summable (logF n) :=
  (summable_logF_zero.mul_left |b n|).of_norm_bounded (by
    simpa only [Real.norm_eq_abs] using logF_bound n)

lemma logF_tsum_tendsto : Tendsto (fun n => ∑' k, logF n k) atTop (𝓝 0) := by
  have hs := summable_logF_zero
  have hp : 0 ≤ ∑' k, logF 0 k := tsum_nonneg (fun k => (logF_zero_pos k).le)
  have hgeo : Tendsto (fun n => (1/9 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hlim : Tendsto (fun n => (1/9 : ℝ)^n * ∑' k, logF 0 k) atTop (𝓝 0) := by
    simpa only [zero_mul] using hgeo.mul_const (∑' k, logF 0 k)
  refine squeeze_zero_norm ?_ hlim
  intro n
  have hh (k : ℕ) : ‖logF n k‖ ≤ (1/9 : ℝ)^n * logF 0 k := by
    rw [Real.norm_eq_abs]
    exact (logF_bound n k).trans
      (mul_le_mul_of_nonneg_right (b_bound n) (logF_zero_pos k).le)
  have hsum := hs.mul_left ((1/9 : ℝ)^n)
  have hnorm := hsum.of_nonneg_of_le (fun k => norm_nonneg (logF n k)) hh
  exact (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum hh hsum).trans_eq (hs.tsum_mul_left _))

lemma logG_zero (n : ℕ) : logG n 0 =
    OMA.S_mo_487361.g (n+1) *
      (28*((n+1 : ℕ) : ℝ)^2-8*((n+1 : ℕ) : ℝ)+1) /
      ((2*((n+1 : ℕ) : ℝ)-1)^2*((n+1 : ℕ) : ℝ)) := by
  rw [g_succ, b_succ, logG, logF.eq_1]
  unfold logP
  push_cast
  norm_num only [Nat.cast_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), add_zero]
  have h1 : 3*(2*(n : ℝ)+1)-2 = 6*n+1 := by ring
  have h2 : 3*(2*(n : ℝ)+1)+2 = 6*n+5 := by ring
  have h3 : 2*((n : ℝ)+1)-1 = 2*n+1 := by ring
  rw [h1, h2, h3]
  field_simp
  <;> ring

lemma logG_summable : Summable (fun n => logG n 0) := by
  have hh : Summable (fun n => (3 : ℝ)*(1/9 : ℝ)^n) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(1/9 : ℝ)| < 1)).mul_left 3
  refine hh.of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs]
  let t : ℝ := 2*(n : ℝ)+1
  have hn : 0 ≤ (n : ℝ) := by positivity
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have hp : 0 < t := by linarith
  have ha : 0 < 3*t-2 := by linarith
  have hb : 0 < 3*t+2 := by positivity
  have heq : logG n 0 = b n * (2*(7*t^2+10*t+4)/(3*(3*t-2)*(3*t+2)*(t+1))) := by
    unfold logG
    rw [logF.eq_1]
    simp only [Nat.cast_zero, add_zero]
    change b n / (2*t) * (logP t 0/(3*(3*t-2)*(3*t+2)*(t+1)^2)) = _
    unfold logP
    field_simp [hp.ne', ha.ne', hb.ne']
    <;> ring
  have hratio : 2*(7*t^2+10*t+4)/(3*(3*t-2)*(3*t+2)*(t+1)) ≤ 3 := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      2*(7*t^2+10*t+4) ≤ 42*t^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) hp.le]
      _ ≤ 3*(3*(3*t-2)*(3*t+2)*(t+1)) := by
        have ha' : t ≤ 3*t-2 := by linarith
        have hb' : 3*t ≤ 3*t+2 := by linarith
        have hc' : 2 ≤ t+1 := by linarith
        calc
          42*t^2 ≤ 3*(3*t*(3*t)*2) := by nlinarith [sq_nonneg t]
          _ ≤ _ := by gcongr
  rw [heq, abs_mul]
  have hnumnn : 0 ≤ 2*(7*t^2+10*t+4) := by positivity
  rw [abs_of_nonneg (div_nonneg hnumnn (by positivity))]
  calc
    _ ≤ (1/9 : ℝ)^n * 3 :=
        mul_le_mul (b_bound n) hratio (by positivity) (by positivity)
    _ = _ := mul_comm _ _

lemma logG_tendsto (n : ℕ) : Tendsto (logG n) atTop (𝓝 0) := by
  let t : ℝ := 2*(n : ℝ)+1
  let d : ℝ := 3*(3*t-2)*(3*t+2)
  have ht : 1 ≤ t := by dsimp [t]; linarith [show 0 ≤ (n : ℝ) by positivity]
  have htp : 0 < t := by linarith
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) (by linarith)) (by positivity)
  let C := |b n| * (logP t 1 / d)
  have htend : Tendsto (fun k : ℕ => C * cen (k+1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using cen_tendsto.const_mul C
  refine squeeze_zero_norm ?_ htend
  intro k
  rw [Real.norm_eq_abs]
  change |logF n k * (logP t (k : ℝ) / (d*(t+k+1)^2))| ≤ _
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hpp : 0 ≤ logP t (k : ℝ) := by unfold logP; positivity
  have hpp1 : 0 ≤ logP t 1 := by unfold logP; positivity
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ logP t (k : ℝ) / (d*(t+k+1)^2))]
  have hl : logP t (k : ℝ) ≤ logP t 1 * ((k : ℝ)+1)^3 := by
    have h0 : 1 ≤ ((k : ℝ)+1)^3 := by nlinarith [sq_nonneg (k : ℝ)]
    have h1 : (k : ℝ) ≤ ((k : ℝ)+1)^3 := by nlinarith [sq_nonneg (k : ℝ)]
    have h2 : (k : ℝ)^2 ≤ ((k : ℝ)+1)^3 := by nlinarith
    have h3 : (k : ℝ)^3 ≤ ((k : ℝ)+1)^3 := by nlinarith
    unfold logP
    norm_num only [mul_one, one_pow]
    conv_rhs => rw [add_mul, add_mul, add_mul]
    exact add_le_add (add_le_add (add_le_add
      (by
        have hnon : 0 ≤ 4*t*(t+1)*(7*t^2+10*t+4) := by positivity
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h0 hnon)
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0≤12+74*t+128*t^2+68*t^3)))
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0≤24+76*t+60*t^2)))
      (mul_le_mul_of_nonneg_left h3 (by positivity : 0≤12+18*t))
  have hrat : logP t (k : ℝ) / (d*(t+k+1)^2) ≤ logP t 1 / d * ((k : ℝ)+1) := by
    rw [← div_div]
    have hl' : logP t (k : ℝ) / (t+k+1)^2 ≤ logP t 1 * ((k : ℝ)+1) := by
      apply (div_le_iff₀ (by positivity)).2
      refine hl.trans ?_
      calc
        logP t 1 * ((k : ℝ)+1)^3 = logP t 1 * ((k : ℝ)+1) * ((k : ℝ)+1)^2 := by ring
        _ ≤ _ := by gcongr; linarith
    convert (div_le_div_of_nonneg_right hl' hd.le) using 1 <;> first | rfl | ring
  apply (mul_le_mul (logF_bound n k) hrat (by positivity) (mul_nonneg (abs_nonneg _) (logF_zero_pos k).le)).trans_eq
  rw [logF_zero]
  dsimp only [C]
  field_simp

-- Sum the Wilf–Zeilberger relation first across each row, then down the boundary.
lemma wz_sum {F G : ℕ → ℕ → ℝ}
    (hw : ∀ n k, F (n+1) k - F n k = G n (k+1) - G n k)
    (hf : ∀ n, Summable (F n))
    (hg' : ∀ n, Tendsto (G n) atTop (𝓝 (0 : ℝ)))
    (ht : Tendsto (fun n => ∑' k, F n k) atTop (𝓝 (0 : ℝ)))
    (hg : Summable (fun n => G n 0)) :
    HasSum (fun n => G n 0) (∑' k, F 0 k) := by
  have hrow (n : ℕ) : (∑' k, F (n+1) k) - (∑' k, F n k) = 0 - G n 0 := by
    apply tendsto_nhds_unique ((hf (n+1)).hasSum.sub (hf n).hasSum).tendsto_sum_nat
    refine (Filter.Tendsto.congr ?_ ((hg' n).sub_const _))
    intro k
    rw [← Finset.sum_range_sub (G n) k]
    exact Finset.sum_congr rfl (fun i _ => (hw n i).symm)
  have hpartial (n : ℕ) :
      ∑ i ∈ Finset.range n, G i 0 = (∑' k, F 0 k) - ∑' k, F n k := by
    rw [← Finset.sum_range_sub' (fun i => ∑' k, F i k) n]
    exact Finset.sum_congr rfl (fun i _ => by linarith [hrow i])
  have hlim : Tendsto (fun n => (∑' k, F 0 k) - ∑' k, F n k) atTop
        (𝓝 (∑' k, F 0 k)) := by
    simpa only [sub_zero] using Filter.Tendsto.const_sub (∑' k, F 0 k) ht
  have heq := tendsto_nhds_unique hg.hasSum.tendsto_sum_nat (hlim.congr fun n => (hpartial n).symm)
  rw [← heq]
  exact hg.hasSum

lemma log_hasSum_reduction :
    HasSum (fun n => logG n 0) (∑' k, logF 0 k) :=
  wz_sum log_wz logF_summable logG_tendsto logF_tsum_tendsto logG_summable

open Set

-- Evaluate the central-binomial boundary series through its generating function.
lemma boundedSeries (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n => f n * x^n) := by
  refine (summable_geometric_of_abs_lt_one (r := |x|) (by simpa using hx)).of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (by positivity) (hf n)

lemma boundedSeriesWeighted (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * f (n+1) * x^n) := by
  have hh : ‖|x|‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hh
  have h2 := summable_geometric_of_abs_lt_one (r := |x|) (by simpa using hx)
  refine (h1.add h2).of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  have hh' : 0 ≤ |x|^n := by positivity
  calc
    _ ≤ ((n : ℝ)+1)*1*|x|^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf (n+1)) (by positivity)) hh'
    _ = ((n : ℝ)+1)*|x|^n := by ring
    _ = _ := by simp [add_mul]

lemma hasDerivAt_boundedSeries (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y => ∑' n : ℕ, f (n+1) * y^(n+1))
      (∑' n : ℕ, ((n : ℝ)+1) * f (n+1) * x^n) x := by
  let r := (|x|+1)/2
  have hr : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrx : |x| < r := by dsimp [r]; linarith
  have hrr : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr1
  have hu1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrr
  have hu2 := summable_geometric_of_abs_lt_one (r := r) (by simpa [Real.norm_eq_abs] using hrr)
  have hu : Summable (fun n : ℕ => ((n : ℝ)+1) * r^n) := by
    simpa only [pow_one, add_mul, one_mul] using hu1.add hu2
  apply hasDerivAt_tsum_of_isPreconnected (y₀ := 0)
    (g := fun n y => f (n+1) * y^(n+1))
    (g' := fun n y => ((n : ℝ)+1) * f (n+1) * y^n) hu isOpen_Ioo
    (convex_Ioo (-r) r).isPreconnected
  · intro n y hy
    have hd := ((hasDerivAt_id y).pow (n+1)).const_mul (f (n+1))
    convert hd using 1 <;> first | rfl | (simp [id] <;> ring) | ring
  · intro n y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    have hyabs : |y| ≤ r := (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
    calc
      _ ≤ (((n : ℝ)+1) * 1) * r^n := by gcongr; exact hf (n+1)
      _ = _ := by ring
  · exact ⟨by linarith, hr⟩
  · simp
  · exact abs_lt.mp hrx

noncomputable def centralGen (x : ℝ) : ℝ := ∑' n, cen n * x^n

lemma cen_abs_le (n : ℕ) : |cen n| ≤ 1 := by
  simpa only [abs_of_pos (cen_pos n)] using cen_le_one n

lemma centralGen_split {x : ℝ} (hx : |x| < 1) :
    centralGen x = 1 + ∑' n : ℕ, cen (n+1)*x^(n+1) := by
  unfold centralGen
  rw [(boundedSeries cen cen_abs_le hx).tsum_eq_zero_add]
  norm_num [cen, h]

lemma centralGen_deriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt centralGen ((centralGen x) / (2*(1-x))) x := by
  let A := ∑' n : ℕ, ((n : ℝ)+1) * cen (n+1) * x^n
  have hA : HasDerivAt (fun y => 1 + ∑' n : ℕ, cen (n+1)*y^(n+1)) A x :=
    (hasDerivAt_boundedSeries cen cen_abs_le hx).const_add 1
  have hder : HasDerivAt centralGen A x := by
    apply hA.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_abs) continuous_const).mem_nhds hx] with y hy
    exact centralGen_split hy
  suffices heq : A = centralGen x / (2*(1-x)) from heq ▸ hder
  have hs0 := boundedSeries cen cen_abs_le hx
  have hs1 : Summable (fun n : ℕ => (n : ℝ)*cen n*x^n) := by
    refine (summable_pow_mul_geometric_of_norm_lt_one 1
      (r := |x|) (by simpa [Real.norm_eq_abs] using hx)).of_norm_bounded ?_
    intro n
    simp only [pow_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    calc
      _ ≤ ((n:ℝ)*1)*|x|^n := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cen_abs_le n) (by positivity)) (by positivity)
      _ = _ := by ring
  have hsplit : (∑' n : ℕ, (n : ℝ)*cen n*x^n) = x*A := by
    rw [hs1.tsum_eq_zero_add]
    unfold A
    rw [← (boundedSeriesWeighted cen cen_abs_le hx).tsum_mul_left x]
    norm_num only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    congr 1
    ext n
    push_cast
    rw [pow_succ]
    ring
  have hval : A = (∑' n : ℕ, (n : ℝ)*cen n*x^n) + (1/2 : ℝ)*centralGen x := by
    unfold centralGen
    rw [← hs0.tsum_mul_left (1/2 : ℝ), ← hs1.tsum_add (hs0.mul_left (1/2 : ℝ))]
    unfold A
    congr 1
    ext n
    rw [cen_succ]
    have hp : 0 < (n : ℝ)+1 := by positivity
    field_simp [hp.ne']
    <;> ring
  rw [hsplit] at hval
  have hh : 0 < 1-x := by linarith [(abs_lt.mp hx).2]
  apply (eq_div_iff (by positivity)).2
  nlinarith

lemma centralGen_eq {x : ℝ} (hx : |x| < 1) :
    centralGen x = (Real.sqrt (1-x))⁻¹ := by
  let f := fun y => Real.sqrt (1-y) * centralGen y
  have hder (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt f 0 y := by
    have hy' : |y| < 1 := abs_lt.mpr hy
    have hpos : 0 < 1-y := by linarith [hy.2]
    have hspos := Real.sqrt_pos.2 hpos
    have hsqrt := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).sqrt hpos.ne'
    have hh := hsqrt.mul (centralGen_deriv hy')
    have he : (-1/(2*Real.sqrt (1-y)))*centralGen y +
        Real.sqrt (1-y)*(centralGen y/(2*(1-y))) = 0 := by
      field_simp [hspos.ne', hpos.ne']
      rw [Real.sq_sqrt hpos.le]; ring
    change HasDerivAt ((fun x => Real.sqrt (1-x)) * centralGen) 0 y
    simpa only [Pi.sub_apply, id, zero_sub, he] using hh
  have hf0 : f 0 = 1 := by
    have hzero : centralGen 0 = cen 0 := by
      unfold centralGen
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [zero_pow hn]
    norm_num [f,hzero,cen,h]
  have he := IsOpen.eqOn_of_deriv_eq isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun y hy => (hder y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hasDerivAt_const y (1 : ℝ)).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(hder y hy).deriv, (hasDerivAt_const y (1 : ℝ)).deriv])
    (x := 0) (by norm_num) hf0 (abs_lt.mp hx)
  have hpos : 0 < Real.sqrt (1-x) := Real.sqrt_pos.2 (by linarith [(abs_lt.mp hx).2])
  rw [← one_div]
  exact (eq_div_iff hpos.ne').2 (by simpa [f,mul_comm] using he)

noncomputable def centralLog (x : ℝ) : ℝ := ∑' n : ℕ, logF 0 n * x^(n+1)

lemma centralLog_cont : ContinuousOn centralLog (Icc (0 : ℝ) 1) := by
  apply continuousOn_tsum (u := logF 0) (fun n => by fun_prop) summable_logF_zero
  intro n x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (logF_zero_pos n), abs_pow, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (logF_zero_pos n).le (pow_le_one₀ hx.1 hx.2)

lemma centralLog_exact {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    centralLog x = 2*Real.log 2 - 2*Real.log (1+Real.sqrt (1-x)) := by
  let f := fun y => centralLog y - (2*Real.log 2 - 2*Real.log (1+Real.sqrt (1-y)))
  have hzero : f 0 = 0 := by
    norm_num [f,centralLog,zero_pow (Nat.succ_ne_zero _)]
  have hcont : ContinuousOn f (Icc 0 1) := by
    apply centralLog_cont.sub
    apply continuousOn_const.sub
    apply continuousOn_const.mul
    refine ContinuousOn.log (continuousOn_const.add (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn) ?_
    intro y hy
    positivity
  have hd (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt f 0 y := by
    have ha : |y| < 1 := by simpa [abs_of_pos hy.1] using hy.2
    have hpos : 0 < 1-y := by linarith [hy.2]
    have hs := Real.sqrt_pos.2 hpos
    have hfbound (n : ℕ) : |logF 0 n| ≤ 1 := by
      rw [abs_of_pos (logF_zero_pos n),logF_zero]
      apply (div_le_iff₀ (by positivity)).2
      linarith [cen_le_one (n+1), show 0 ≤ (n : ℝ) by positivity]
    let a : ℕ → ℝ := fun n => if n=0 then 0 else logF 0 (n-1)
    have hab (n : ℕ) : |a n| ≤ 1 := by by_cases hn : n=0 <;> simp [a, hn, hfbound]
    have hd' := hasDerivAt_boundedSeries a hab ha
    dsimp only [a] at hd'
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hd'
    have hval : y*(∑' n : ℕ, ((n : ℝ)+1)*logF 0 n*y^n) = (Real.sqrt (1-y))⁻¹ - 1 := by
      rw [← centralGen_eq ha, centralGen_split ha]
      have hs' : Summable (fun n : ℕ => ((n : ℝ)+1)*logF 0 n*y^n) :=
        (boundedSeriesWeighted a hab ha).congr (fun n => by simp [a])
      rw [← hs'.tsum_mul_left y]
      rw [add_sub_cancel_left]
      congr 1
      ext n
      rw [logF_zero,pow_succ]
      field_simp
      <;> ring
    have hd'' : HasDerivAt centralLog ((Real.sqrt (1-y) * (1+Real.sqrt (1-y)))⁻¹) y := by
      have he : (∑' n : ℕ, ((n : ℝ)+1)*logF 0 n*y^n) =
          (Real.sqrt (1-y) * (1+Real.sqrt (1-y)))⁻¹ := by
        apply (mul_left_cancel₀ (ne_of_gt hy.1))
        rw [hval]
        field_simp [hs.ne']
        nlinarith [Real.sq_sqrt hpos.le]
      exact he ▸ hd'
    have hinner := (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).sqrt hpos.ne').const_add 1
    have hout := (hasDerivAt_const y (2*Real.log 2)).sub
       ((hinner.log (by change 1+Real.sqrt (1-y) ≠ 0; positivity)).const_mul 2)
    have he : (Real.sqrt (1-y) * (1+Real.sqrt (1-y)))⁻¹ -
        (0 - 2*((-1/(2*Real.sqrt (1-y)))/(1+Real.sqrt (1-y)))) = 0 := by
      field_simp [hs.ne']
      <;> ring
    have hh := hd''.sub hout
    change HasDerivAt (centralLog - ((fun _ => 2*Real.log 2) -
      fun x => 2*Real.log (1+Real.sqrt (1-x)))) 0 y
    simp only [Pi.sub_apply,id,zero_sub] at he hh
    rwa [he] at hh
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · exact sub_eq_zero.mp hzero
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f hpos
    (hcont.mono (fun u hu => ⟨hu.1, hu.2.trans hx.2⟩))
    (fun y hy => (hd y ⟨hy.1, hy.2.trans_le hx.2⟩).differentiableAt.differentiableWithinAt)
  rw [(hd z ⟨hz.1,hz.2.trans_le hx.2⟩).deriv, hzero, sub_zero, sub_zero] at he
  have heq : f x = 0 := by
    have hh := (div_eq_iff hpos.ne').1 he.symm
    simpa using hh
  exact sub_eq_zero.mp heq

lemma logF_tsum : (∑' k, logF 0 k) = 2 * Real.log 2 := by
  simpa [centralLog] using centralLog_exact (x := 1) (by norm_num)

open Finset

-- Half-integer reciprocal-square tails and finite reciprocal differences.
noncomputable def hbTail (j : ℤ) : ℝ :=
  ∑' m : ℕ, ((j : ℝ) + m + 3/2)⁻¹ ^ 2

lemma half_ne (j : ℤ) : (j : ℝ) + 3/2 ≠ 0 := by
  intro h
  have hh : (2*j+3 : ℤ) = 0 := by
    exact_mod_cast (show 2*(j : ℝ)+3 = 0 by linarith)
  omega

lemma hbTail_summary (j : ℤ) :
    Summable (fun m : ℕ => ((j : ℝ) + m + 3/2)⁻¹ ^ 2) := by
  let N : ℕ := (-j).toNat
  apply (summable_nat_add_iff N).1
  have hs : Summable (fun m : ℕ => (((m+1 : ℕ) : ℝ)^2)⁻¹) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by norm_num))
  refine hs.of_nonneg_of_le (fun m => sq_nonneg _) ?_
  intro m
  have h0 : 0 ≤ j + (N : ℤ) := by dsimp [N]; omega
  have h0' : 0 ≤ (j:ℝ)+(N:ℝ) := by exact_mod_cast h0
  push_cast
  rw [inv_pow]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith

lemma hbTail_succ (j : ℤ) :
    hbTail j = ((j : ℝ)+3/2)⁻¹ ^ 2 + hbTail (j+1) := by
  unfold hbTail
  rw [(hbTail_summary j).tsum_eq_zero_add]
  push_cast
  congr 1
  · simp
  · congr 1
    ext m
    push_cast
    ring

noncomputable def hbDiff : ℤ → ℝ
  | .ofNat n => ∑ i ∈ range n, ((i : ℝ)+3/2)⁻¹
  | .negSucc n => -∑ i ∈ range (n+1), (1/2-(i : ℝ))⁻¹

lemma hbDiff_zero : hbDiff 0 = 0 := by simp [hbDiff]

lemma hbDiff_succ (j : ℤ) :
    hbDiff (j+1) = hbDiff j + ((j : ℝ)+3/2)⁻¹ := by
  cases j with
  | ofNat n =>
    change (∑ i ∈ range (n+1), ((i : ℝ)+3/2)⁻¹) =
      (∑ i ∈ range n, ((i : ℝ)+3/2)⁻¹) + ((n : ℝ)+3/2)⁻¹
    rw [sum_range_succ]
  | negSucc n =>
    have he : ((Int.negSucc n : ℤ) : ℝ)+3/2 = 1/2-(n : ℝ) := by
      push_cast
      ring
    rw [he]
    cases n with
    | zero => rw [show Int.negSucc 0+1 = 0 by decide]; norm_num [hbDiff]
    | succ n =>
      have hj : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      rw [hj]
      change -(∑ i ∈ range (n+1), (1/2-(i : ℝ))⁻¹) =
        -(∑ i ∈ range (n+1+1), (1/2-(i : ℝ))⁻¹) + (1/2-((n+1 : ℕ) : ℝ))⁻¹
      rw [sum_range_succ (n := n+1)]
      ring

lemma halfDiff_pair (n : ℕ) :
    hbDiff (n : ℤ) - hbDiff (-(n : ℤ)) =
       ((n : ℝ)-1/2)⁻¹ + ((n : ℝ)+1/2)⁻¹ := by
  induction n with
  | zero => norm_num [hbDiff]
  | succ n ih =>
    push_cast
    rw [hbDiff_succ]
    have hh := hbDiff_succ (-(n : ℤ)-1)
    rw [show -(n : ℤ)-1+1 = -(n : ℤ) by ring] at hh
    have hh' : hbDiff (-(↑n+1 : ℤ)) =
        hbDiff (-(n : ℤ)) - (1/2-(n : ℝ))⁻¹ := by
      convert eq_sub_of_add_eq hh.symm using 2 <;> push_cast <;> ring
    rw [hh']
    push_cast
    rw [show (1/2-(n : ℝ)) = -((n : ℝ)-1/2) by ring, inv_neg]
    rw [show (n : ℝ)+1-1/2 = (n : ℝ)+1/2 by ring]
    rw [show (n : ℝ)+1+1/2 = (n : ℝ)+3/2 by ring]
    linarith

lemma halfTail_pair (n : ℕ) :
    hbTail (n : ℤ) + hbTail (-(n : ℤ)) =
        2*hbTail 0 + 8 - (((n : ℝ)-1/2)⁻¹)^2 - (((n : ℝ)+1/2)⁻¹)^2 := by
  induction n with
  | zero => norm_num; ring
  | succ n ih =>
    push_cast
    have h1 := hbTail_succ (n : ℤ)
    have h2 := hbTail_succ (-(↑n+1 : ℤ))
    rw [show -(↑n+1 : ℤ)+1 = -(n : ℤ) by ring] at h2
    have hh : (((-(↑n+1 : ℤ) : ℤ) : ℝ)+3/2)⁻¹ ^ 2 =
        (((n : ℝ)-1/2)⁻¹)^2 := by
      rw [show ((-(↑n+1 : ℤ) : ℤ) : ℝ)+3/2 = -((n : ℝ)-1/2) by push_cast; ring,
        inv_neg, neg_sq]
    rw [hh] at h2
    push_cast at h1
    ring_nf at ih h1 h2 ⊢
    linarith

abbrev PS := PowerSeries ℝ
noncomputable def lin (a c : ℝ) : PS :=
  PowerSeries.C a + PowerSeries.C c * PowerSeries.X

lemma coeff0 (f : PS) : PowerSeries.coeff 0 f = PowerSeries.constantCoeff f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]

lemma coeff1_mul (f g : PS) :
    PowerSeries.coeff 1 (f*g) = PowerSeries.constantCoeff f * PowerSeries.coeff 1 g
      + PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) 1]
  simp [sum_range_succ, coeff0]

lemma coeff2_mul (f g : PS) :
    PowerSeries.coeff 2 (f*g) = PowerSeries.constantCoeff f * PowerSeries.coeff 2 g
      + PowerSeries.coeff 1 f * PowerSeries.coeff 1 g
      + PowerSeries.coeff 2 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) 2]
  norm_num [sum_range_succ, coeff0]

lemma const_inv (f : PS) :
    PowerSeries.constantCoeff f⁻¹ = (PowerSeries.constantCoeff f)⁻¹ := by
  simpa [coeff0] using (PowerSeries.coeff_inv 0 f)

lemma coeff1_inv {f : PS} (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.coeff 1 f⁻¹ =
      -PowerSeries.coeff 1 f / (PowerSeries.constantCoeff f)^2 := by
  have hh := congrArg (PowerSeries.coeff 1) (PowerSeries.inv_mul_cancel f hf)
  simp only [coeff1_mul, const_inv, PowerSeries.coeff_one, one_ne_zero, if_false] at hh
  field_simp [hf] at hh ⊢
  linarith

lemma coeff2_inv {f : PS} (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.coeff 2 f⁻¹ =
      (PowerSeries.coeff 1 f)^2 / (PowerSeries.constantCoeff f)^3
      - PowerSeries.coeff 2 f / (PowerSeries.constantCoeff f)^2 := by
  have hh := congrArg (PowerSeries.coeff 2) (PowerSeries.inv_mul_cancel f hf)
  simp only [coeff2_mul, const_inv, coeff1_inv hf, PowerSeries.coeff_one,
    OfNat.ofNat_ne_zero, if_false] at hh
  field_simp [hf] at hh ⊢
  linear_combination hh

lemma lin_const (a c : ℝ) : PowerSeries.constantCoeff (lin a c) = a := by
  simp [lin]
lemma lin_first (a c : ℝ) : PowerSeries.coeff 1 (lin a c) = c := by
  simp [lin, coeff1_mul, PowerSeries.coeff_X, PowerSeries.coeff_C]
lemma lin_second (a c : ℝ) : PowerSeries.coeff 2 (lin a c) = 0 := by
  simp [lin, coeff2_mul, PowerSeries.coeff_X, PowerSeries.coeff_C]

-- A formal power series with the needed second coefficient, extended by the gamma recurrence.
noncomputable def gammaSeed (c : ℝ) : PS :=
  PowerSeries.mk (fun n => if n=0 then 1 else if n=2 then c^2*hbTail 0/2 else 0)

noncomputable def gaPos (c : ℝ) : ℕ → PS
  | 0 => gammaSeed c
  | n+1 => gaPos c n * lin ((n : ℝ)+3/2) c
noncomputable def gaNeg (c : ℝ) : ℕ → PS
  | 0 => gammaSeed c
  | n+1 => gaNeg c n * (lin (1/2-(n : ℝ)) c)⁻¹

noncomputable def gammaPS (c : ℝ) : ℤ → PS
  | .ofNat n => gaPos c n
  | .negSucc n => gaNeg c (n+1)

lemma gammaPS_succ (c : ℝ) (j : ℤ) :
    gammaPS c (j+1) = gammaPS c j * lin ((j : ℝ)+3/2) c := by
  cases j with
  | ofNat n =>
    change gaPos c (n+1) = gaPos c n * lin ((n : ℝ)+3/2) c
    rfl
  | negSucc n =>
    have he : ((Int.negSucc n : ℤ) : ℝ)+3/2 = 1/2-(n : ℝ) := by
      push_cast
      ring
    have hnz : PowerSeries.constantCoeff (lin (1/2-(n : ℝ)) c) ≠ 0 := by
      rw [lin_const, ← he]
      exact half_ne _
    rw [he]
    have hn : gammaPS c (Int.negSucc n + 1) = gaNeg c n := by
      cases n with
      | zero => rfl
      | succ n =>
        rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega]
        rfl
    rw [hn]
    change gaNeg c n = gaNeg c (n+1) * lin (1/2-(n : ℝ)) c
    rw [gaNeg, mul_assoc, PowerSeries.inv_mul_cancel _ hnz, mul_one]

noncomputable def gammaConst (j : ℤ) : ℝ := PowerSeries.constantCoeff (gammaPS 0 j)

lemma gamma_const (c : ℝ) (j : ℤ) :
    PowerSeries.constantCoeff (gammaPS c j) = gammaConst j := by
  unfold gammaConst
  cases j with
  | ofNat n =>
    change PowerSeries.constantCoeff (gaPos c n) = PowerSeries.constantCoeff (gaPos 0 n)
    induction n with
    | zero => simp [gaPos,gammaSeed, ← coeff0]
    | succ n ih => simp only [gaPos,map_mul,lin_const,ih]
  | negSucc n =>
    have hh (m : ℕ) :
        PowerSeries.constantCoeff (gaNeg c m) = PowerSeries.constantCoeff (gaNeg 0 m) := by
      induction m with
      | zero => simp [gaNeg,gammaSeed, ← coeff0]
      | succ n ih => simp only [gaNeg,map_mul,const_inv,lin_const,ih]
    exact hh (n+1)

lemma gammaConst_succ (j : ℤ) :
    gammaConst (j+1) = gammaConst j * ((j : ℝ)+3/2) := by
  simp [gammaConst, gammaPS_succ, lin_const]

lemma gammaConst_ne (j : ℤ) : gammaConst j ≠ 0 := by
  cases j with
  | ofNat n =>
    induction n with
    | zero => simp [gammaConst, gammaPS,gaPos,gammaSeed, ← coeff0]
    | succ n ih =>
      change gammaConst ((n : ℤ)+1) ≠ 0
      rw [gammaConst_succ]
      exact mul_ne_zero ih (half_ne _)
  | negSucc n =>
    induction n with
    | zero =>
      intro h
      have hh := gammaConst_succ (Int.negSucc 0)
      rw [show Int.negSucc 0+1 = 0 by decide, h, zero_mul] at hh
      have hz : gammaConst 0 = 1 := by simp [gammaConst, gammaPS, gaPos,gammaSeed]
      rw [hz] at hh
      norm_num at hh
    | succ n ih =>
      intro h
      have hh := gammaConst_succ (Int.negSucc (n+1))
      rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega, h, zero_mul] at hh
      exact ih hh

lemma gamma_coeff_succ (c : ℝ) (j : ℤ) :
    PowerSeries.coeff 1 (gammaPS c (j+1)) =
       PowerSeries.coeff 1 (gammaPS c j) * ((j : ℝ)+3/2) + gammaConst j*c ∧
    PowerSeries.coeff 2 (gammaPS c (j+1)) =
       PowerSeries.coeff 2 (gammaPS c j) * ((j : ℝ)+3/2) +
        PowerSeries.coeff 1 (gammaPS c j)*c := by
  simp [gammaPS_succ, coeff1_mul, coeff2_mul, lin_const, lin_first, lin_second, gamma_const, add_comm]

lemma gamma_jet (c : ℝ) (j : ℤ) :
    PowerSeries.coeff 1 (gammaPS c j) = gammaConst j*c*hbDiff j ∧
    PowerSeries.coeff 2 (gammaPS c j) =
      gammaConst j*c^2*(hbDiff j ^ 2+hbTail j)/2 := by
  have hz : PowerSeries.coeff 1 (gammaPS c 0) = gammaConst 0*c*hbDiff 0 ∧
      PowerSeries.coeff 2 (gammaPS c 0) = gammaConst 0*c^2*(hbDiff 0 ^ 2+hbTail 0)/2 := by
    simp [gammaPS, gaPos, gammaSeed, gammaConst, hbDiff_zero, ← coeff0]
  have hi (i : ℤ) :
      (PowerSeries.coeff 1 (gammaPS c i) = gammaConst i*c*hbDiff i ∧
       PowerSeries.coeff 2 (gammaPS c i) = gammaConst i*c^2*(hbDiff i^2+hbTail i)/2) ↔
      (PowerSeries.coeff 1 (gammaPS c (i+1)) = gammaConst (i+1)*c*hbDiff (i+1) ∧
       PowerSeries.coeff 2 (gammaPS c (i+1)) = gammaConst (i+1)*c^2*(hbDiff (i+1)^2+hbTail (i+1))/2) := by
    have ⟨h1,h2⟩ := gamma_coeff_succ c i
    rw [h1,h2,gammaConst_succ,hbDiff_succ,eq_sub_of_add_eq (by
      simpa only [add_comm] using (hbTail_succ i).symm :
      hbTail (i+1) + (((i : ℝ)+3/2)⁻¹)^2 = hbTail i)]
    have hk := half_ne i
    generalize (i : ℝ)+3/2 = x at hk ⊢
    have hcalc₁ : gammaConst i*x*c*(hbDiff i+x⁻¹) =
        (gammaConst i*c*hbDiff i)*x + gammaConst i*c := by
      field_simp [hk]
      <;> ring
    have hcalc₂ : gammaConst i*x*c^2*((hbDiff i+x⁻¹)^2+(hbTail i-x⁻¹^2))/2 =
        (gammaConst i*c^2*(hbDiff i^2+hbTail i)/2)*x + (gammaConst i*c*hbDiff i)*c := by
      field_simp [hk]
      <;> ring
    rw [hcalc₁,hcalc₂]
    constructor
    · rintro ⟨h1,h2⟩
      rw [h1,h2]
      constructor <;> rfl
    · rintro ⟨h1,h2⟩
      have he := mul_right_cancel₀ hk (add_right_cancel h1)
      exact ⟨he, mul_right_cancel₀ hk (add_right_cancel (he ▸ h2))⟩
  cases j with
  | ofNat n =>
    induction n with
    | zero => exact hz
    | succ n ih => exact (hi (n : ℤ)).mp ih
  | negSucc n =>
    induction n with
    | zero => exact (hi (-1)).mpr (by simpa using hz)
    | succ n ih =>
      have hstep : Int.negSucc (n+1)+1 = Int.negSucc n := by omega
      exact (hi (Int.negSucc (n+1))).mpr (by simpa only [hstep] using ih)

abbrev PF := FractionRing PS
noncomputable def emb : PS →+* PF := algebraMap PS PF

lemma emb_ne {f : PS} (hf : PowerSeries.constantCoeff f ≠ 0) : emb f ≠ 0 := by
  intro he
  have hf0 : f = 0 := IsFractionRing.injective PS PF (he.trans (map_zero _).symm)
  exact hf (by simp [hf0])

lemma emb_inv (f : PS) (hf : PowerSeries.constantCoeff f ≠ 0) :
    emb f⁻¹ = (emb f)⁻¹ := by
  have h : emb f⁻¹ * emb f = 1 := by
    rw [← map_mul, PowerSeries.inv_mul_cancel _ hf, map_one]
  apply (mul_right_cancel₀ (emb_ne hf))
  simpa [inv_mul_cancel₀ (emb_ne hf)] using h

lemma emb_lin (a c : ℝ) :
    emb (lin a c) = emb (PowerSeries.C a) + emb (PowerSeries.C c) * emb PowerSeries.X := by
  simp [lin]

noncomputable def kernel (a b : ℝ) (n k : ℤ) : PS :=
  gammaPS a (n+k) * gammaPS b (n+k) *
    (gammaPS (a+b) (k-n) * gammaPS 0 (3*n+k))⁻¹

noncomputable def zF (a b : ℝ) (n k : ℤ) : PS :=
  kernel a b n k * (lin ((n : ℝ)+(k : ℝ)+1) ((a+b)/2))⁻¹

noncomputable def zR (a b : ℝ) (n k : ℤ) : PS :=
  let Y := lin ((k : ℝ)-(n : ℝ)+1/2) (a+b)
  let X := lin ((n : ℝ)+(k : ℝ)+1) ((a+b)/2)
  let D0 := lin (3*(n : ℝ)+(k : ℝ)+3/2) 0
  let D1 := lin (3*(n : ℝ)+(k : ℝ)+5/2) 0
  let dA := lin (2*(n : ℝ)+1) (-a)
  let dB := lin (2*(n : ℝ)+1) (-b)
  Y * (Y-1) * (X*D0*D1)⁻¹ - Y * D0⁻¹ * (2*(dA⁻¹+dB⁻¹))

noncomputable def zG (a b : ℝ) (n k : ℤ) : PS :=
  kernel a b n k * zR a b n k

lemma gamma_emb_succ (c : ℝ) (j : ℤ) :
    emb (gammaPS c (j+1)) = emb (gammaPS c j) * emb (lin ((j : ℝ)+3/2) c) := by
  rw [gammaPS_succ, map_mul]

lemma kernel_emb (a b : ℝ) (n k : ℤ) :
    emb (kernel a b n k) =
      emb (gammaPS a (n+k)) * emb (gammaPS b (n+k)) /
        (emb (gammaPS (a+b) (k-n)) * emb (gammaPS 0 (3*n+k))) := by
  unfold kernel
  rw [map_mul, map_mul, emb_inv _ (by
    rw [map_mul, gamma_const, gamma_const]
    exact mul_ne_zero (gammaConst_ne _) (gammaConst_ne _)), map_mul, div_eq_mul_inv]

lemma kernel_k_step (a b : ℝ) (n k : ℤ) :
    emb (kernel a b n (k+1)) = emb (kernel a b n k) *
      (emb (lin ((n : ℝ)+(k : ℝ)+3/2) a) *
       emb (lin ((n : ℝ)+(k : ℝ)+3/2) b) /
       (emb (lin ((k : ℝ)-(n : ℝ)+3/2) (a+b)) *
        emb (lin (3*(n : ℝ)+(k : ℝ)+3/2) 0))) := by
  rw [kernel_emb, kernel_emb]
  rw [show n+(k+1) = n+k+1 by ring,
    show k+1-n = k-n+1 by ring, show 3*n+(k+1) = 3*n+k+1 by ring]
  simp only [gamma_emb_succ, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, div_eq_mul_inv,
    mul_inv_rev]
  ring

lemma kernel_n_step (a b : ℝ) (n k : ℤ) :
    emb (kernel a b (n+1) k) = emb (kernel a b n k) *
      (emb (lin ((n : ℝ)+(k : ℝ)+3/2) a) *
       emb (lin ((n : ℝ)+(k : ℝ)+3/2) b) *
       emb (lin ((k : ℝ)-(n : ℝ)+1/2) (a+b)) /
       (emb (lin (3*(n : ℝ)+(k : ℝ)+3/2) 0) *
        emb (lin (3*(n : ℝ)+(k : ℝ)+5/2) 0) *
        emb (lin (3*(n : ℝ)+(k : ℝ)+7/2) 0))) := by
  rw [kernel_emb, kernel_emb]
  rw [show n+1+k = n+k+1 by ring,
    show k-(n+1) = k-n-1 by ring,
    show 3*(n+1)+k = 3*n+k+1+1+1 by ring]
  have he := gamma_emb_succ (a+b) (k-n-1)
  rw [show k-n-1+1 = k-n by ring] at he
  rw [he]
  simp only [gamma_emb_succ, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_one,
    div_eq_mul_inv, mul_inv_rev]
  have he' : ((k : ℝ)-(n : ℝ)-1)+3/2 = (k : ℝ)-(n : ℝ)+1/2 := by ring
  have hD1 : 3*(n : ℝ)+(k : ℝ)+1+3/2 = 3*(n : ℝ)+(k : ℝ)+5/2 := by ring
  have hD2 : 3*(n : ℝ)+(k : ℝ)+1+1+3/2 = 3*(n : ℝ)+(k : ℝ)+7/2 := by ring
  try rw [he']
  try rw [hD1]
  try rw [hD2]
  have hy : emb (lin ((k : ℝ)-(n : ℝ)+1/2) (a+b)) ≠ 0 := by
    apply emb_ne
    rw [lin_const, show (k : ℝ)-(n : ℝ)+1/2 = ((k-n-1 : ℤ) : ℝ)+3/2 by push_cast; ring]
    exact half_ne _
  have e : (emb (lin ((k:ℝ)-(n:ℝ)+1/2) (a+b)))⁻¹ *
      emb (lin ((k:ℝ)-(n:ℝ)+1/2) (a+b)) = 1 := inv_mul_cancel₀ hy
  have e' : emb (lin ((k:ℝ)-(n:ℝ)+1/2) (a+b)) *
      (emb (lin ((k:ℝ)-(n:ℝ)+1/2) (a+b)))⁻¹ = 1 := mul_inv_cancel₀ hy
  generalize emb (lin ((k:ℝ)-(n:ℝ)+1/2) (a+b)) = v at e' ⊢
  linear_combination (norm := ring_nf) -e' *
    emb (gammaPS a (n+k)) * emb (gammaPS b (n+k)) *
    emb (lin ((n:ℝ)+(k:ℝ)+3/2) a) * emb (lin ((n:ℝ)+(k:ℝ)+3/2) b) *
    (emb (gammaPS (a+b) (k-n-1)))⁻¹ *
    (emb (gammaPS 0 (3*n+k)))⁻¹ *
    (emb (lin (3*(n:ℝ)+(k:ℝ)+3/2) 0))⁻¹ *
    (emb (lin (3*(n:ℝ)+(k:ℝ)+5/2) 0))⁻¹ *
    (emb (lin (3*(n:ℝ)+(k:ℝ)+7/2) 0))⁻¹
  have h' : emb (lin ((1/2:ℝ)-(n:ℝ)+(k:ℝ)) (a+b)) ≠ 0 := by
    convert hy using 2 <;> ring
  simp only [mul_assoc,e',mul_inv_cancel₀ h',mul_one,sub_self]

-- The rational certificate is proved over an arbitrary field of characteristic zero.
lemma wz_rat_certificate {K : Type*} [Field K] [CharZero K] (x n a b : K)
    (hx : x+(a+b)/2 ≠ 0) (hx1 : x+1+(a+b)/2 ≠ 0)
    (hD0 : x+2*n+1/2 ≠ 0) (hD1 : x+2*n+3/2 ≠ 0) (hD2 : x+2*n+5/2 ≠ 0)
    (ha : 2*n+1-a ≠ 0) (hb : 2*n+1-b ≠ 0)
    (hy : x-2*n+1/2+a+b ≠ 0) :
    let p := (x+1/2+a)*(x+1/2+b)
    let D := x+2*n+1/2
    let Y := x-2*n-1/2+a+b
    let cap := 2*((2*n+1-a)⁻¹+(2*n+1-b)⁻¹)
    let r := fun X Y D => Y*(Y-1)/((X+(a+b)/2)*D*(D+1)) - Y/D*cap
    (p*Y/(D*(D+1)*(D+2)))/(x+1+(a+b)/2) - (x+(a+b)/2)⁻¹
      = p/((Y+1)*D)*r (x+1) (Y+1) (D+1) - r x Y D := by
  dsimp only
  let D := x+2*n+1/2
  let Y := x-2*n-1/2+a+b
  let L := x+(a+b)/2
  let A := 2*n+1-a
  let B := 2*n+1-b
  let P := (x+1/2+a)*(x+1/2+b)
  let C := 2*(A⁻¹+B⁻¹)
  have hL1 : L+1 ≠ 0 := by
    unfold L; convert hx1 using 1 <;> ring
  have hy1 : Y+1 ≠ 0 := by
    unfold Y; convert hy using 1 <;> ring
  have hd1 : D+1 ≠ 0 := by
    unfold D; convert hD1 using 1 <;> ring
  have hd2 : D+2 ≠ 0 := by
    unfold D; convert hD2 using 1 <;> ring
  rw [show x+1+(a+b)/2 = L+1 by dsimp [L]; ring,
    show D+1+1 = D+2 by ring, add_sub_cancel_right]
  change P*Y/(D*(D+1)*(D+2))/(L+1) - L⁻¹ =
    P/((Y+1)*D)*((Y+1)*Y/((L+1)*(D+1)*(D+2)) - (Y+1)/(D+1)*C) -
      (Y*(Y-1)/(L*D*(D+1)) - Y/D*C)
  have hh : P/((Y+1)*D)*((Y+1)*Y/((L+1)*(D+1)*(D+2)) - (Y+1)/(D+1)*C) =
      P*Y/(D*(D+1)*(D+2))/(L+1) - P*C/(D*(D+1)) := by
    field_simp [hx,hD0,hd1,hd2,hL1,hy1]
    <;> ring
  rw [hh]
  have hp : P = Y*(D+1)+A*B := by dsimp [P,Y,D,A,B]; ring
  have hc : A*B*C = 2*(D-Y+1) := by
    calc
      A*B*C = 2*(A+B) := by
        dsimp only [C]
        field_simp [show A≠0 from ha,show B≠0 from hb]
        <;> ring
      _ = _ := by dsimp [D,Y,A,B]; ring
  have hPC : P*C = Y*(D+1)*C+2*(D-Y+1) := by rw [hp,add_mul,hc]
  have hnum : Y*(Y-1)+2*L*(D-Y+1) = D*(D+1) := by dsimp [D,Y,L]; ring
  suffices hn' : -(L⁻¹) = -P*C/(D*(D+1)) - (Y*(Y-1)/(L*D*(D+1)) - Y/D*C) by
    linear_combination hn'
  rw [show -P*C = -(P*C) by ring, hPC]
  have hEq : -(Y*(D+1)*C+2*(D-Y+1))/(D*(D+1)) -
      (Y*(Y-1)/(L*D*(D+1)) - Y/D*C) =
      -(Y*(Y-1)+2*L*(D-Y+1))/(L*D*(D+1)) := by
    field_simp [show D≠0 from hD0,show L≠0 from hx,hd1]
    <;> ring
  rw [hEq,hnum]
  field_simp [show D≠0 from hD0,show L≠0 from hx,hd1]


noncomputable def cEmb : ℝ →+* PF := emb.comp PowerSeries.C

instance : CharZero PF := ⟨fun m n he => by
  have h : cEmb (m:ℝ) = cEmb (n:ℝ) := by simpa only [map_natCast] using he
  exact_mod_cast cEmb.injective h⟩

@[simp] lemma cEmb_one : cEmb 1 = 1 := map_one cEmb
@[simp] lemma cEmb_two : cEmb 2 = 2 := map_natCast cEmb 2
@[simp] lemma cEmb_three : cEmb 3 = 3 := map_natCast cEmb 3
@[simp] lemma cEmb_five : cEmb 5 = 5 := map_natCast cEmb 5
@[simp] lemma cEmb_seven : cEmb 7 = 7 := map_natCast cEmb 7

lemma cEmb_inv (x : ℝ) : cEmb x⁻¹ = (cEmb x)⁻¹ := map_inv₀ cEmb x
lemma cEmb_div (x y : ℝ) : cEmb (x/y) = cEmb x / cEmb y := map_div₀ cEmb x y

lemma emb_lin_eq (a c : ℝ) : emb (lin a c) = cEmb a + cEmb c * emb PowerSeries.X :=
  emb_lin a c

lemma emb_lin_ne (a c : ℝ) (ha : a ≠ 0) : emb (lin a c) ≠ 0 :=
  emb_ne (by simpa only [lin_const] using ha)

lemma zF_emb (a b : ℝ) (n k : ℤ) (hn : 0 ≤ n) (hk : 0 ≤ k) :
    emb (zF a b n k) =
      emb (kernel a b n k) / (cEmb ((n : ℝ)+(k : ℝ)+1) + (cEmb a*emb PowerSeries.X+cEmb b*emb PowerSeries.X)/2) := by
  have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  unfold zF
  rw [map_mul, emb_inv _ (by rw [lin_const]; positivity), emb_lin_eq, map_add, cEmb_div, map_add]
  rw [div_eq_mul_inv]
  simp only [cEmb_one,cEmb_two,map_add]
  ring_nf

lemma zR_emb (a b : ℝ) (n k : ℤ) (hn : 0 ≤ n) (hk : 0 ≤ k) :
    let x : PF := cEmb ((n : ℝ)+(k : ℝ)+1)
    let N : PF := cEmb (n : ℝ)
    let A : PF := cEmb a * emb PowerSeries.X
    let B : PF := cEmb b * emb PowerSeries.X
    let L := x+(A+B)/2
    let D := x+2*N+1/2
    let Y := x-2*N-1/2+A+B
    emb (zR a b n k) = Y*(Y-1)/(L*D*(D+1)) -
      Y/D*(2*((2*N+1-A)⁻¹+(2*N+1-B)⁻¹)) := by
  have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  unfold zR
  dsimp only
  simp only [map_sub, map_mul, map_add, map_one, map_ofNat]
  rw [emb_inv _ (by simp only [map_mul, lin_const]; positivity),
    emb_inv _ (by rw [lin_const]; positivity),
    emb_inv _ (by rw [lin_const]; positivity),
    emb_inv _ (by rw [lin_const]; positivity)]
  simp only [map_mul, emb_lin_eq, map_add, map_sub, map_mul, map_zero, zero_mul, add_zero,
    map_neg, neg_mul, cEmb_div, map_ofNat]
  simp only [div_eq_mul_inv, mul_inv_rev,cEmb_one,cEmb_two,cEmb_three,cEmb_five,cEmb_seven]
  ring_nf

set_option maxRecDepth 4000 in
lemma raw_wz (a b : ℝ) (n k : ℕ) :
    zF a b ((n : ℤ)+1) k - zF a b n k = zG a b n ((k : ℤ)+1) - zG a b n k := by
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hk : 0 ≤ (k : ℤ) := by positivity
  have hn1 : 0 ≤ (n : ℤ)+1 := by omega
  have hk1 : 0 ≤ (k : ℤ)+1 := by omega
  apply IsFractionRing.injective PS PF
  change emb _ = emb _
  rw [map_sub,map_sub,zF_emb _ _ _ _ hn1 hk,zF_emb _ _ _ _ hn hk]
  unfold zG
  rw [map_mul,map_mul,zR_emb _ _ _ _ hn hk1,zR_emb _ _ _ _ hn hk,
    kernel_n_step, kernel_k_step]
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_one, emb_lin_eq, map_add, map_sub, map_mul,
    map_one, map_zero, zero_mul, add_zero, cEmb_div, map_ofNat,
    cEmb_one,cEmb_two,cEmb_three,cEmb_five,cEmb_seven]
  let N := cEmb (n : ℝ)
  let K := cEmb (k : ℝ)
  let A := cEmb a * emb PowerSeries.X
  let B := cEmb b * emb PowerSeries.X
  let X := N+K+1
  have cast_ne (x c : ℝ) (hx : x ≠ 0) :
      cEmb x + cEmb c * emb PowerSeries.X ≠ 0 :=
    (emb_lin_eq x c) ▸ emb_lin_ne x c hx
  have L0 : X+(A+B)/2 ≠ 0 := by
    convert cast_ne ((n : ℝ)+k+1) ((a+b)/2) (by positivity) using 1
    simp only [X,N,K,A,B,cEmb_div,map_add,map_sub,map_mul,map_one,map_zero,zero_mul,add_zero,
      cEmb_one,cEmb_two,cEmb_three,cEmb_five,cEmb_seven]
    ring
  have L1 : X+1+(A+B)/2 ≠ 0 := by
    convert cast_ne ((n : ℝ)+k+2) ((a+b)/2) (by positivity) using 1
    simp only [X,N,K,A,B,cEmb_div,map_add,map_sub,map_mul,map_one,map_zero,zero_mul,add_zero,
      cEmb_one,cEmb_two,cEmb_three,cEmb_five,cEmb_seven]
    ring
  have D0 : X+2*N+1/2 ≠ 0 := by
    convert cast_ne (3*(n : ℝ)+k+3/2) 0 (by positivity) using 1
    simp only [X,N,K,cEmb_div,map_add,map_sub,map_mul,map_one,map_zero,zero_mul,add_zero,
      cEmb_one,cEmb_two,cEmb_three,cEmb_five,cEmb_seven]
    ring
  have D1 : X+2*N+3/2 ≠ 0 := by
    convert cast_ne (3*(n : ℝ)+k+5/2) 0 (by positivity) using 1
    simp only [X,N,K,cEmb_div,map_add,map_sub,map_mul,map_one,map_zero,zero_mul,add_zero,
      cEmb_one,cEmb_two,cEmb_three,cEmb_five,cEmb_seven]
    ring
  have D2 : X+2*N+5/2 ≠ 0 := by
    convert cast_ne (3*(n : ℝ)+k+7/2) 0 (by positivity) using 1
    simp only [X,N,K,cEmb_div,map_add,map_sub,map_mul,map_one,map_zero,zero_mul,add_zero,
      cEmb_one,cEmb_two,cEmb_three,cEmb_five,cEmb_seven]
    ring
  have hA : 2*N+1-A ≠ 0 := by
    convert cast_ne (2*(n : ℝ)+1) (-a) (by positivity) using 1
    simp only [N,A,map_add,map_mul,map_one,map_neg,cEmb_two]
    ring
  have hB : 2*N+1-B ≠ 0 := by
    convert cast_ne (2*(n : ℝ)+1) (-b) (by positivity) using 1
    simp only [N,B,map_add,map_mul,map_one,map_neg,cEmb_two]
    ring
  have hY : X-2*N+1/2+A+B ≠ 0 := by
    have hh : (k : ℝ)-(n : ℝ)+3/2 ≠ 0 := by
      rw [show (k : ℝ)-(n : ℝ)+3/2 = (((k : ℤ)-(n : ℤ) : ℤ) : ℝ)+3/2 by push_cast; ring]
      exact half_ne _
    convert cast_ne ((k : ℝ)-(n : ℝ)+3/2) (a+b) hh using 1
    simp only [X,N,K,A,B,cEmb_div,map_add,map_sub,map_mul,map_one,map_zero,zero_mul,add_zero,
      cEmb_one,cEmb_two,cEmb_three,cEmb_five,cEmb_seven]
    ring
  have hC := wz_rat_certificate X N A B L0 L1 D0 D1 D2 hA hB hY
  dsimp only at hC
  dsimp only [X,N,K,A,B] at hC ⊢
  linear_combination (norm := ring_nf) emb (kernel a b n k) * hC

noncomputable def kap (n k : ℤ) : ℝ :=
  gammaConst (n+k)^2 / (gammaConst (k-n)*gammaConst (3*n+k))

noncomputable def delta (n k : ℤ) : ℝ :=
  hbDiff (n+k)-hbDiff (k-n)

lemma kernel_const (a b : ℝ) (n k : ℤ) :
    PowerSeries.constantCoeff (kernel a b n k) = kap n k := by
  rw [kernel, map_mul, map_mul, const_inv, map_mul, gamma_const, gamma_const,
      gamma_const, gamma_const, kap, div_eq_mul_inv, pow_two]

lemma kernel_coeffs (a b : ℝ) (n k : ℤ) :
    PowerSeries.coeff 1 (kernel a b n k) = kap n k*(a+b)*delta n k ∧
    PowerSeries.coeff 2 (kernel a b n k) =
      kap n k/2*((a+b)^2*delta n k ^ 2 +
        (a^2+b^2)*hbTail (n+k) - (a+b)^2*hbTail (k-n)) := by
  have hden : PowerSeries.constantCoeff
      (gammaPS (a+b) (k-n)*gammaPS 0 (3*n+k)) ≠ 0 := by
    simp [gamma_const, gammaConst_ne]
  unfold kernel kap delta
  simp only [coeff1_mul, coeff2_mul, coeff1_inv hden, coeff2_inv hden,
    map_mul, gamma_const, const_inv, (gamma_jet a (n+k)).1,
    (gamma_jet b (n+k)).1, (gamma_jet (a+b) (k-n)).1, (gamma_jet 0 (3*n+k)).1,
    (gamma_jet a (n+k)).2, (gamma_jet b (n+k)).2, (gamma_jet (a+b) (k-n)).2, (gamma_jet 0 (3*n+k)).2]
  constructor <;> field_simp [gammaConst_ne] <;> ring

-- Taking the difference of the two quadratic coefficients yields a real telescoping pair.
noncomputable def zF2 (n k : ℕ) : ℝ :=
  PowerSeries.coeff 2 (zF (2/3) (2/3) n k) -
  PowerSeries.coeff 2 (zF (4/3) (-2/3) n k)

noncomputable def zG2 (n k : ℕ) : ℝ :=
  PowerSeries.coeff 2 (zG (2/3) (2/3) n k) -
  PowerSeries.coeff 2 (zG (4/3) (-2/3) n k)

lemma wz2 (n k : ℕ) :
    zF2 (n+1) k - zF2 n k = zG2 n (k+1) - zG2 n k := by
  have h1 := congrArg (PowerSeries.coeff 2) (raw_wz (2/3) (2/3) n k)
  have h2 := congrArg (PowerSeries.coeff 2) (raw_wz (4/3) (-2/3) n k)
  simp only [map_sub, ← Int.natCast_succ] at h1 h2
  unfold zF2 zG2
  linarith

lemma F2_eq (n k : ℕ) :
    let x : ℝ := n+k+1
    let D := delta n k
    zF2 n k = (kap n k / (6*x)) *
        ((2*D-x⁻¹)^2 + x⁻¹ ^2 - 4*(hbTail ((n : ℤ)+k)+hbTail ((k : ℤ)-n))) := by
  dsimp only
  let x : ℝ := n+k+1
  have hx : x ≠ 0 := by dsimp [x]; positivity
  have hlin (c : ℝ) : PowerSeries.constantCoeff (lin x c) ≠ 0 := by simp [lin_const,hx]
  unfold zF2 zF
  simp only [Int.cast_natCast]
  change PowerSeries.coeff 2 (kernel (2/3) (2/3) n k * (lin x _)⁻¹) -
    PowerSeries.coeff 2 (kernel (4/3) (-2/3) n k * (lin x _)⁻¹) = _
  simp only [coeff2_mul,kernel_const,(kernel_coeffs _ _ _ _).1,(kernel_coeffs _ _ _ _).2,
    const_inv, coeff1_inv (hlin _), coeff2_inv (hlin _), lin_const, lin_first, lin_second]
  change _ = kap n k / (6*x) *
    ((2*delta n k-x⁻¹)^2+x⁻¹^2-4*(hbTail ((n : ℤ)+k)+hbTail ((k : ℤ)-n)))
  field_simp [hx]
  <;> ring

noncomputable def r0 (x y d u : ℝ) : ℝ := y*(y-1)/(x*d*(d+1)) - 4*y/(u*d)

noncomputable def r1 (x y d u : ℝ) : ℝ :=
  ((4*y-2)/x - y*(y-1)/x^2)/(d*(d+1)) - (8/u+4*y/u^2)/d

noncomputable def r2 (x y d u : ℝ) : ℝ :=
  (4/x - (4*y-2)/x^2 + y*(y-1)/x^3)/(d*(d+1)) - 8/(u^2*d)

noncomputable def ratPS (a b x y d u : ℝ) : PS :=
  let Y := lin y (a+b)
  Y*(Y-1)*(lin x ((a+b)/2) * lin d 0 * lin (d+1) 0)⁻¹ -
    Y*(lin d 0)⁻¹*(2*((lin u (-a))⁻¹+(lin u (-b))⁻¹))

lemma zR_ratPS (a b : ℝ) (n k : ℤ) :
    zR a b n k = ratPS a b ((n:ℝ)+k+1) ((k:ℝ)-n+1/2) (3*(n:ℝ)+k+3/2) (2*(n:ℝ)+1) := by
  unfold zR ratPS
  dsimp only
  have he : 3*(n:ℝ)+(k:ℝ)+5/2 = 3*(n:ℝ)+(k:ℝ)+3/2+1 := by ring
  rw [he]

lemma rat_jets (a b x y d u : ℝ) (hx : x≠0) (hd : d≠0) (hd1 : d+1≠0) (hu : u≠0) :
    PowerSeries.constantCoeff (ratPS a b x y d u) = r0 x y d u ∧
    PowerSeries.coeff 1 (ratPS a b x y d u) = ((a+b)/2)*r1 x y d u ∧
    PowerSeries.coeff 2 (ratPS a b x y d u) =
      ((a+b)/2)^2*r2 x y d u - 2*y*(a^2+b^2)/(u^3*d) := by
  have hden : PowerSeries.constantCoeff (lin x ((a+b)/2) * lin d 0 * lin (d+1) 0) ≠ 0 := by
    simp [lin_const,hx,hd,hd1]
  have hd' : PowerSeries.constantCoeff (lin d 0) ≠ 0 := by simp [lin_const,hd]
  have ha : PowerSeries.constantCoeff (lin u (-a)) ≠ 0 := by simp [lin_const,hu]
  have hb : PowerSeries.constantCoeff (lin u (-b)) ≠ 0 := by simp [lin_const,hu]
  have hC1 : PowerSeries.coeff 1 (2 : PS) = 0 := by rw [show (2:PS)=1+1 by norm_num, map_add]; norm_num
  have hC2 : PowerSeries.coeff 2 (2 : PS) = 0 := by rw [show (2:PS)=1+1 by norm_num, map_add]; norm_num
  unfold ratPS r0 r1 r2
  simp only [map_sub,map_mul,map_add,map_one,map_ofNat,const_inv,coeff1_mul,coeff2_mul,
    coeff1_inv hden, coeff2_inv hden,coeff1_inv hd',coeff2_inv hd',coeff1_inv ha,coeff2_inv ha,
    coeff1_inv hb,coeff2_inv hb,lin_const,lin_first,lin_second,hC1,hC2,
    PowerSeries.coeff_one,show (1:ℕ)≠0 by decide,show (2:ℕ)≠0 by decide,if_false]
  refine ⟨?_,?_,?_⟩ <;> field_simp [hx,hd,hd1,hu] <;> ring

lemma G2_eq (n k : ℕ) :
    let x : ℝ := n+k+1
    let y : ℝ := (k : ℝ)-n+1/2
    let d : ℝ := 3*(n:ℝ)+k+3/2
    let u : ℝ := 2*(n:ℝ)+1
    let D := delta n k
    zG2 n k = kap n k / 3 *
      (r2 x y d u + 8*y/(u^3*d) + 2*D*r1 x y d u +
        (2*D^2 - 2*(hbTail ((n : ℤ)+k)+hbTail ((k : ℤ)-n)))*r0 x y d u) := by
  dsimp only
  let x : ℝ := n+k+1
  let y : ℝ := (k : ℝ)-n+1/2
  let d : ℝ := 3*(n:ℝ)+k+3/2
  let u : ℝ := 2*(n:ℝ)+1
  have hx : x≠0 := by dsimp [x]; positivity
  have hd : d≠0 := by dsimp [d]; positivity
  have hd1 : d+1≠0 := by dsimp [d]; positivity
  have hu : u≠0 := by dsimp [u]; positivity
  unfold zG2 zG
  rw [zR_ratPS,zR_ratPS]
  simp only [Int.cast_natCast]
  change PowerSeries.coeff 2 (kernel (2/3) (2/3) n k * ratPS (2/3) (2/3) x y d u) -
    PowerSeries.coeff 2 (kernel (4/3) (-2/3) n k * ratPS (4/3) (-2/3) x y d u) = _
  have h1 := rat_jets (2/3) (2/3) x y d u hx hd hd1 hu
  have h2 := rat_jets (4/3) (-2/3) x y d u hx hd hd1 hu
  simp only [coeff2_mul,kernel_const,(kernel_coeffs _ _ _ _).1,(kernel_coeffs _ _ _ _).2,
    h1.1, h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2]
  change _ = kap n k / 3 * (r2 x y d u + 8*y/(u^3*d) + 2*delta n k*r1 x y d u +
    (2*delta n k ^ 2-2*(hbTail ((n : ℤ)+k)+hbTail ((k : ℤ)-n)))*r0 x y d u)
  ring

-- The explicit real formulas allow summable bounds on the rows and evaluation of their limits.
noncomputable def sF (n k : ℕ) : ℝ :=
  let x : ℝ := n+k+1
  let D := delta n k
  (kap n k / (6*x)) *
    ((2*D-x⁻¹)^2 + x⁻¹ ^2 - 4*(hbTail ((n : ℤ)+k)+hbTail ((k : ℤ)-n)))

lemma gammaConst_shift (j : ℤ) (m : ℕ) :
    gammaConst (j+m) = gammaConst j * ∏ i ∈ range m, ((j : ℝ)+i+3/2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Int.natCast_succ, ← add_assoc, gammaConst_succ, ih]
    rw [prod_range_succ]
    push_cast
    ring

lemma diff_shift (j : ℤ) (m : ℕ) :
    hbDiff (j+m) - hbDiff j = ∑ i ∈ range m, ((j : ℝ)+i+3/2)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Int.natCast_succ, ← add_assoc, hbDiff_succ, sum_range_succ]
    push_cast
    linarith

lemma kap_prod (n k : ℕ) : kap n k =
    ∏ i ∈ range (2*n),
      (((k : ℝ)-n+i+3/2)/((k : ℝ)+n+i+3/2)) := by
  have h1 : ((k : ℤ)-n)+((2*n : ℕ) : ℤ) = (n : ℤ)+k := by push_cast; ring
  have h2 : ((n : ℤ)+k)+((2*n : ℕ) : ℤ) = 3*(n : ℤ)+k := by push_cast; ring
  have ha := gammaConst_shift ((k:ℤ)-n) (2*n)
  have hb := gammaConst_shift ((n:ℤ)+k) (2*n)
  rw [h1] at ha
  rw [h2] at hb
  unfold kap
  rw [hb]
  have he : ∏ i ∈ range (2*n), ((↑((n:ℤ)+k):ℝ)+i+3/2) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    push_cast
    positivity
  rw [prod_div_distrib]
  have h0 := gammaConst_ne ((k:ℤ)-n)
  have hh := gammaConst_ne ((n:ℤ)+k)
  push_cast at ha ⊢
  have he' : ∏ i ∈ range (2*n), ((k : ℝ)+n+i+3/2) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    positivity
  have eqb : ∏ i ∈ range (2*n), ((n:ℝ)+k+i+3/2) =
      ∏ i ∈ range (2*n), ((k:ℝ)+n+i+3/2) :=
    prod_congr rfl (fun i _ => by ring)
  rw [eqb]
  rw [ha] at hh
  have hp : (∏ i ∈ range (2*n), ((k:ℝ)-(n:ℝ)+i+3/2)) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hh
    exact hh rfl
  rw [ha]
  generalize (∏ i ∈ range (2*n), ((k:ℝ)-(n:ℝ)+i+3/2)) = p at hp ⊢
  field_simp [h0,gammaConst_ne,he',hp]
  <;> ring

lemma delta_sum (n k : ℕ) :
    delta n k = ∑ i ∈ range (2*n), (((k:ℝ)-n+i+3/2)⁻¹) := by
  have hh := diff_shift ((k : ℤ)-n) (2*n)
  rw [show ((k : ℤ)-n)+((2*n : ℕ) : ℤ) = (n : ℤ)+k by push_cast; ring] at hh
  push_cast at hh
  exact hh

lemma half_inv_abs (j : ℤ) : |((j : ℝ)+3/2)⁻¹| ≤ 2 := by
  rw [abs_inv]
  have h : (1/2 : ℝ) ≤ |(j : ℝ)+3/2| := by
    by_cases hj : -1 ≤ j
    · have hh : (-1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hz : j ≤ -2 := by omega
      have hh : (j:ℝ) ≤ -2 := by exact_mod_cast hz
      rw [abs_of_nonpos (by linarith)]
      linarith
  exact (inv_anti₀ (by norm_num : (0:ℝ)<1/2) h).trans_eq (by norm_num)

lemma delta_all_bound (n k : ℕ) : |delta n k| ≤ 4*(n : ℝ) := by
  rw [delta_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range (2*n), (2:ℝ) := by
      apply sum_le_sum
      intro i hi
      have h := half_inv_abs ((k:ℤ)-n+i)
      push_cast at h
      exact h
    _ = _ := by simp; push_cast; ring

lemma kap_factor_abs_le (n k i : ℕ) :
    |((k:ℝ)-n+i+3/2)/((k:ℝ)+n+i+3/2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < (k:ℝ)+n+i+3/2)]
  apply (div_le_iff₀ (by positivity)).2
  rw [one_mul,abs_le]
  constructor <;> linarith [show 0 ≤ (n:ℝ) by positivity,
    show 0 ≤ (i:ℝ) by positivity, show 0 ≤ (k:ℝ) by positivity]

lemma kap_abs_le_one (n k : ℕ) : |kap n k| ≤ 1 := by
  rw [kap_prod, abs_prod]
  have hh := Finset.prod_le_prod (s:=range (2*n))
    (fun (i:ℕ) _ => abs_nonneg (((k:ℝ)-n+i+3/2)/((k:ℝ)+n+i+3/2)))
    (fun i _ => kap_factor_abs_le n k i)
  simpa only [prod_const_one] using hh

lemma kap_low (n k : ℕ) (hk : k < 2*n) :
    |kap n k| ≤ (2/3:ℝ)^n := by
  have hn : 1 ≤ n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : (k:ℝ)<2*(n:ℝ) := by exact_mod_cast hk
  rw [kap_prod, abs_prod, show 2*n=n+n by omega, prod_range_add]
  have h1 := prod_le_prod (s:=range n)
    (fun i hi => abs_nonneg (((k:ℝ)-n+i+3/2)/((k:ℝ)+n+i+3/2)))
    (fun i hi => kap_factor_abs_le n k i)
  have h2 : (∏ j ∈ range n, |((k:ℝ)-n+((n+j : ℕ):ℝ)+3/2)/
      ((k:ℝ)+n+((n+j : ℕ):ℝ)+3/2)|) ≤ (2/3:ℝ)^n := by
    calc
      _ ≤ ∏ j ∈ range n, (2/3:ℝ) := by
        apply prod_le_prod (fun _ _ => abs_nonneg _)
        intro j hj
        have hj' : (j:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hj))
        push_cast
        rw [show (k:ℝ)-n+(n+j)+3/2 = (k:ℝ)+j+3/2 by ring, abs_of_nonneg (by positivity)]
        apply (div_le_iff₀ (by positivity)).2
        linarith
      _ = _ := by simp only [prod_const, card_range]
  exact (mul_le_mul (by simpa using h1) h2 (by positivity) (by norm_num)).trans_eq (one_mul _)

lemma real_bernoulli (q : ℝ) (hq : 0≤q) (m : ℕ) :
    1+(m:ℝ)*q ≤ (1+q)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (sq_nonneg q)]

lemma kap_high_bound (n k : ℕ) (hn : 0 < n) (hk : 2*n ≤ k) :
    |kap n k| ≤ ((k:ℝ)+1)/(2*(n:ℝ)^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : 2*(n:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  let q : ℝ := 2*(n:ℝ) / ((k:ℝ)+n+1)
  have hq : 0 < q := by dsimp [q]; positivity
  rw [kap_prod, abs_prod]
  have hp : (∏ i ∈ range (2*n),
    |((k:ℝ)-n+i+3/2)/((k:ℝ)+n+i+3/2)|) ≤ ((1+q)⁻¹)^(2*n) := by
    calc
      _ ≤ ∏ _i ∈ range (2*n), (1+q)⁻¹ := by
        apply prod_le_prod (fun i hi => abs_nonneg _)
        intro i hi
        have hi' : (i:ℝ)+1 ≤ 2*(n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
        have ha : 0 ≤ (k:ℝ)-n+i+3/2 := by linarith [show 0≤(i:ℝ) by positivity]
        rw [abs_of_nonneg (div_nonneg ha (by positivity)),← one_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        dsimp [q]
        field_simp
        nlinarith [mul_nonneg hn'.le (show 0≤2*(n:ℝ)-(i:ℝ)-1 by linarith)]
      _ = _ := by simp
  refine hp.trans ?_
  rw [inv_pow]
  apply le_trans (inv_anti₀ (show 0 < ((2*n : ℕ):ℝ)*q by positivity)
    (le_trans (by linarith : ((2*n : ℕ):ℝ)*q ≤ 1+((2*n : ℕ):ℝ)*q) (real_bernoulli q hq.le (2*n))))
  push_cast
  dsimp [q]
  rw [←one_div]
  field_simp [hn'.ne']
  linarith

lemma delta_high (n k : ℕ) (hk : 2*n≤k) :
    |delta n k| ≤ 4*(n:ℝ)/((k:ℝ)+1) := by
  have hk' : 2*(n:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  rw [delta_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (2*n), (2:ℝ)/((k:ℝ)+1) := by
      apply sum_le_sum
      intro i hi
      have hi' : 0≤(i:ℝ) := by positivity
      rw [abs_of_pos (by
        apply inv_pos.mpr
        linarith)]
      rw [← one_div]
      apply (div_le_div_iff₀ (by linarith) (by positivity)).2
      linarith
    _ = _ := by simp; push_cast; ring

lemma tail_pos (j : ℤ) : 0 ≤ hbTail j := tsum_nonneg (fun n => sq_nonneg _)

lemma tail_le_small (j : ℤ) (hj : 0≤j) :
    hbTail j ≤ ((j:ℝ)+1/2)⁻¹ := by
  have hj' : 0≤(j:ℝ) := by exact_mod_cast hj
  let a := fun m : ℕ => ((j:ℝ)+m+1/2)⁻¹
  have hInf : Tendsto (fun m : ℕ => (m:ℝ)+(j:ℝ)+1/2) atTop atTop := by
    refine tendsto_atTop.2 (fun c => ?_)
    filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop :
      Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop) c] with m hm
    linarith
  have hh : Tendsto a atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp hInf).congr
    intro m
    dsimp [a,Function.comp_def]
    congr 1
    ring
  have hf (m : ℕ) : ((j:ℝ)+m+3/2)⁻¹^2 ≤ a m-a (m+1) := by
    dsimp [a]
    push_cast
    rw [show (j:ℝ)+(m+1)+1/2 = (j:ℝ)+m+3/2 by ring]
    have h1 : 0 < (j:ℝ)+m+1/2 := by positivity
    have h2 : 0 < (j:ℝ)+m+3/2 := by positivity
    field_simp [h1.ne',h2.ne']
    nlinarith
  have hsum := (hbTail_summary j).hasSum.tendsto_sum_nat
  have hsum' : Tendsto (fun n => a 0-a n) atTop (𝓝 (a 0)) := by
    simpa using hh.const_sub (a 0)
  have he : a 0 = ((j:ℝ)+1/2)⁻¹ := by simp [a]
  rw [← he]
  refine le_of_tendsto_of_tendsto' hsum hsum' (fun m => ?_)
  rw [← sum_range_sub' a m]
  exact sum_le_sum (fun i _ => hf i)

lemma tail_uniform (j : ℤ) : hbTail j ≤ 2*hbTail 0+8 := by
  by_cases hj : 0≤j
  · have hj' : 0≤(j:ℝ) := by exact_mod_cast hj
    have hle : ((j:ℝ)+1/2)⁻¹≤2 :=
      (inv_anti₀ (by norm_num : (0:ℝ)<1/2) (by linarith)).trans_eq (by norm_num)
    exact (tail_le_small j hj).trans (hle.trans (by linarith [tail_pos 0]))
  · have hh : j = -(j.natAbs : ℤ) := by
      omega
    have h := halfTail_pair j.natAbs
    rw [← hh] at h
    linarith [tail_pos (j.natAbs:ℤ),
      sq_nonneg (((j.natAbs:ℝ)-1/2)⁻¹),sq_nonneg (((j.natAbs:ℝ)+1/2)⁻¹)]


lemma sF_abs (n k : ℕ) :
    let x : ℝ := n+k+1
    |sF n k| ≤ |kap n k| / (6*x) *
      (8*|delta n k|^2 + 3*x⁻¹^2 + 4*(hbTail ((n : ℤ)+k)+hbTail ((k : ℤ)-n))) := by
  dsimp only
  unfold sF
  dsimp only
  let x : ℝ := n+k+1
  change _ ≤ |kap n k|/(6*x) * _
  have hx : 0 < x := by dsimp [x]; positivity
  rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < 6*x)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : 0≤ 4*(hbTail ((n:ℤ)+k)+hbTail ((k:ℤ)-n)) :=
    mul_nonneg (by norm_num) (add_nonneg (tail_pos _) (tail_pos _))
  calc
    _ ≤ ((2*delta n k-x⁻¹)^2+x⁻¹^2) + 4*(hbTail ((n:ℤ)+k)+hbTail ((k:ℤ)-n)) :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity),abs_of_nonneg ht])
    _ ≤ _ := by
      rw [sq_abs]
      nlinarith [sq_nonneg (2*delta n k+x⁻¹)]

lemma sF_high (n k : ℕ) (hk : 2*n≤k) :
    |sF n k| ≤ 14/((k:ℝ)+1)^2 := by
  let x : ℝ := (n:ℝ)+k+1
  let y : ℝ := (k:ℝ)+1
  let A := |kap n k|
  have hy : 1≤y := by dsimp [y]; linarith [show 0≤(k:ℝ) by positivity]
  have hya : 0<y := by linarith
  have hx : 0<x := by dsimp [x]; positivity
  have hxy : y≤x := by dsimp [x,y]; linarith [show 0≤(n:ℝ) by positivity]
  have hkk : A≤1 := kap_abs_le_one n k
  have hA : 0≤A := abs_nonneg _
  have hD : A*|delta n k|^2 ≤ 8/y := by
    cases n with
    | zero =>
      have hdz : delta 0 k=0 := by unfold delta; simp
      simp only [Int.natCast_zero, hdz]
      simp only [abs_zero, zero_pow (by decide : 2≠0),mul_zero]
      positivity
    | succ n =>
      have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
      have hka : A ≤ y/(2*((n+1:ℕ):ℝ)^2) := kap_high_bound _ _ (by omega) hk
      calc
        _ ≤ A*(4*((n+1:ℕ):ℝ)/y)^2 := by gcongr; exact delta_high (n+1) k hk
        _ ≤ (y/(2*((n+1:ℕ):ℝ)^2))*(4*((n+1:ℕ):ℝ)/y)^2 := by gcongr
        _ = _ := by field_simp [hya.ne',hn.ne']; ring
  have hI : A*x⁻¹^2 ≤ 1/y := by
    have hinv : x⁻¹ ≤ y⁻¹ := inv_anti₀ hya hxy
    have hyi : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
    have hI0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
    calc
      _ ≤ 1*x⁻¹^2 := by gcongr
      _ ≤ 1/y := by
        rw [one_mul,one_div]
        calc
          x⁻¹^2 ≤ y⁻¹^2 := pow_le_pow_left₀ hI0 hinv 2
          _ ≤ y⁻¹ := by nlinarith [mul_nonneg (inv_nonneg.mpr hya.le) (sub_nonneg.mpr hyi)]
  have hT : A*(hbTail ((n:ℤ)+k)+hbTail ((k:ℤ)-n)) ≤ 4/y := by
    have hnm : 0 ≤ ((k:ℤ)-n) := by omega
    have hnp : 0 ≤ ((n:ℤ)+k) := by positivity
    have hkr : 2*(n:ℝ)≤(k:ℝ) := by exact_mod_cast hk
    have hTm : hbTail ((k:ℤ)-n) ≤ 2/y := by
      apply (tail_le_small _ hnm).trans
      rw [←one_div]
      push_cast
      apply (div_le_div_iff₀ (by linarith) hya).2
      dsimp [y]
      linarith
    have hTp : hbTail ((n:ℤ)+k) ≤ 2/y := by
      apply (tail_le_small _ hnp).trans
      rw [←one_div]
      push_cast
      apply (div_le_div_iff₀ (by positivity) hya).2
      dsimp [y]
      linarith [show 0≤(n:ℝ) by positivity, show 0≤(k:ℝ) by positivity]
    calc
      _ ≤ 1*(hbTail ((n:ℤ)+k)+hbTail ((k:ℤ)-n)) :=
        mul_le_mul_of_nonneg_right hkk (add_nonneg (tail_pos _) (tail_pos _))
      _ ≤ _ := by rw [one_mul]; exact (add_le_add hTp hTm).trans_eq (by ring)
  refine (sF_abs n k).trans ?_
  change A/(6*x)*(8*|delta n k|^2+3*x⁻¹^2+4*(hbTail ((n:ℤ)+k)+hbTail ((k:ℤ)-n))) ≤ 14/y^2
  rw [div_mul_eq_mul_div]
  have hbnd : A*(8*|delta n k|^2+3*x⁻¹^2+4*(hbTail ((n:ℤ)+k)+hbTail ((k:ℤ)-n))) ≤ 84/y := by
    calc
      _ = 8*(A*|delta n k|^2)+3*(A*x⁻¹^2)+4*(A*(hbTail ((n:ℤ)+k)+hbTail ((k:ℤ)-n))) := by ring
      _ ≤ 8*(8/y)+3*(1/y)+4*(4/y) := by gcongr
      _ = 83/y := by ring
      _ ≤ 84/y := div_le_div_of_nonneg_right (by norm_num) hya.le
  refine (div_le_div_of_nonneg_right hbnd (by positivity)).trans ?_
  have he : 84/y/(6*x)=14/y/x := by field_simp [hx.ne',hya.ne']; ring
  rw [he,show 14/y^2=14/y/y by rw [pow_two,div_div]]
  exact div_le_div_of_nonneg_left (by positivity) hya hxy

noncomputable def rowConstant : ℝ := 200 + 16*hbTail 0

lemma rowConstant_pos : 0 < rowConstant := by
  unfold rowConstant
  linarith [tail_pos 0]

noncomputable def rowPower (n : ℕ) : ℝ := ((n:ℝ)+1)^4*(2/3:ℝ)^n

lemma rowPower_summable : Summable rowPower := by
  let q : ℝ := 2/3
  have h := (summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 4 (r:=q) (by norm_num [q]))
  refine (h.mul_left (3/2:ℝ)).congr (fun n => ?_)
  unfold rowPower q
  push_cast
  rw [pow_succ (2/3:ℝ)]
  ring

lemma sF_low (n k : ℕ) (hk : k<2*n) :
    |sF n k| ≤ rowConstant*rowPower n / ((k:ℝ)+1)^2 := by
  let x : ℝ := (n:ℝ)+k+1
  let y : ℝ := (k:ℝ)+1
  let v : ℝ := (n:ℝ)+1
  have hy : 0<y := by dsimp [y]; positivity
  have hx : 0<x := by dsimp [x]; positivity
  have hv : 1≤v := by dsimp [v]; linarith [show 0≤(n:ℝ) by positivity]
  have hxx : 1≤x := by dsimp [x]; linarith [show 0≤(n:ℝ) by positivity,show 0≤(k:ℝ) by positivity]
  have hk' : (k:ℝ)+1≤2*(n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hD := delta_all_bound n k
  have hK := kap_low n k hk
  have hT : hbTail ((n:ℤ)+k)+hbTail ((k:ℤ)-n) ≤ 4*hbTail 0+16 :=
    by linarith [tail_uniform ((n:ℤ)+k),tail_uniform ((k:ℤ)-n)]
  have hInv : x⁻¹ ^2 ≤ 1 := by
    have hi := inv_le_one_of_one_le₀ hxx
    exact (pow_le_pow_left₀ (by positivity) hi 2).trans_eq (by norm_num)
  refine (sF_abs n k).trans ?_
  change _ ≤ rowConstant*rowPower n/y^2
  have hp : 8*|delta n k|^2+3*x⁻¹^2+4*(hbTail ((n:ℤ)+k)+hbTail ((k:ℤ)-n))
      ≤ rowConstant*v^2 := by
    have hD' : |delta n k|^2 ≤ 16*(n:ℝ)^2 :=
      (pow_le_pow_left₀ (abs_nonneg _) hD 2).trans_eq (by ring)
    unfold rowConstant
    have hb : 0≤hbTail 0 := tail_pos _
    have hV : 1≤v^2 := by nlinarith [sq_nonneg (v-1)]
    have hvn : (n:ℝ)^2≤v^2 := by dsimp [v]; nlinarith [show 0≤(n:ℝ) by positivity]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hV)]
  have hyv : y^2 ≤ (2*v)^2 := by
    apply pow_le_pow_left₀ hy.le
    dsimp [y,v]
    linarith
  have hTpos := add_nonneg (tail_pos ((n:ℤ)+k)) (tail_pos ((k:ℤ)-n))
  have hRpos := rowConstant_pos
  calc
    _ ≤ (2/3:ℝ)^n/(6*x)*(rowConstant*v^2) := by gcongr <;> positivity
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,rowPower]
      change ((2/3:ℝ)^n*(rowConstant*v^2))/(6*x) ≤ rowConstant*(v^4*(2/3:ℝ)^n)/y^2
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have he : (2/3:ℝ)^n*(rowConstant*v^2)*y^2 ≤ (2/3:ℝ)^n*(rowConstant*v^2)*(2*v)^2 := by
        gcongr
      refine he.trans ?_
      have hvn : 0≤(2/3:ℝ)^n*rowConstant*v^4 := by positivity [rowConstant_pos]
      nlinarith [mul_nonneg hvn (sub_nonneg.mpr hxx)]

lemma sF_dominated (n k : ℕ) :
    ‖sF n k‖ ≤ (14+rowConstant*(∑' m, rowPower m)) / ((k:ℝ)+1)^2 := by
  rw [Real.norm_eq_abs]
  have h0 : 0 ≤ ∑' m, rowPower m := tsum_nonneg (fun m => by unfold rowPower; positivity)
  have hR := rowConstant_pos.le
  by_cases hk : k<2*n
  · refine (sF_low n k hk).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : rowPower n ≤ ∑' m, rowPower m := rowPower_summable.le_tsum n
      (fun m _ => by unfold rowPower; positivity)
    linarith [mul_le_mul_of_nonneg_left h hR]
  · refine (sF_high n k (by omega)).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_nonneg hR h0]

lemma sF_row_summable (n : ℕ) : Summable (sF n) := by
  have hs : Summable (fun k : ℕ => (((k:ℝ)+1)^2)⁻¹) := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2))
  exact ((hs.mul_left (14+rowConstant*(∑' m,rowPower m))).congr
    (fun n => by rw [div_eq_mul_inv])).of_norm_bounded (sF_dominated n)

lemma sF_column_tendsto (k : ℕ) : Tendsto (fun n => sF n k) atTop (𝓝 0) := by
  have hlim := rowPower_summable.tendsto_atTop_zero
  have hl : Tendsto (fun n => rowConstant*rowPower n/((k:ℝ)+1)^2) atTop (𝓝 0) := by
    simpa using (hlim.const_mul rowConstant).div_const (((k:ℝ)+1)^2)
  refine squeeze_zero_norm' (a := fun n => rowConstant*rowPower n/((k:ℝ)+1)^2) ?_ hl
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  simpa only [Real.norm_eq_abs] using sF_low n k (by omega)

noncomputable def sG (n k : ℕ) : ℝ :=
    let x : ℝ := n+k+1
    let y : ℝ := (k : ℝ)-n+1/2
    let d : ℝ := 3*(n:ℝ)+k+3/2
    let u : ℝ := 2*(n:ℝ)+1
    let D := delta n k
    kap n k / 3 *
      (r2 x y d u + 8*y/(u^3*d) + 2*D*r1 x y d u +
        (2*D^2 - 2*(hbTail ((n : ℤ)+k)+hbTail ((k : ℤ)-n)))*r0 x y d u)

-- Subtract the nonzero boundary limit before summing the telescoping identity.
noncomputable def remainder (n : ℕ) : ℝ := 8/(3*(2*(n:ℝ)+1)^3)

lemma sF_tsum_tendsto : Tendsto (fun n => ∑' k, sF n k) atTop (𝓝 0) := by
  have hs : Summable (fun k : ℕ => (((k:ℝ)+1)^2)⁻¹) := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2))
  have hb : Summable (fun k : ℕ => (14+rowConstant*(∑' m,rowPower m)) / ((k:ℝ)+1)^2) :=
    (hs.mul_left _).congr (fun n => by rw [div_eq_mul_inv])
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hb sF_column_tendsto
    (Filter.Eventually.of_forall sF_dominated)

lemma inv_atTop (c : ℝ) : Tendsto (fun k : ℕ => ((k:ℝ)+c)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k:ℝ)+c) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop :
      Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop) (t-c)] with k hk
    linarith
  exact tendsto_inv_atTop_zero.comp h

lemma ratio_atTop (a b : ℝ) : Tendsto (fun k : ℕ => ((k:ℝ)+a)/((k:ℝ)+b)) atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => 1+(a-b)*((k:ℝ)+b)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using ((inv_atTop b).const_mul (a-b)).const_add 1
  apply ht.congr'
  filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop :
    Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop) (1-b)] with k hk
  have hh : (k:ℝ)+b ≠ 0 := by linarith
  field_simp [hh]
  <;> ring

lemma kap_tendsto (n : ℕ) : Tendsto (fun k : ℕ => kap n k) atTop (𝓝 1) := by
  have h := tendsto_finset_prod (range (2*n)) (fun i _ => ratio_atTop (-(n:ℝ)+i+3/2) (n+i+3/2))
  simp only [prod_const_one] at h
  apply h.congr
  intro k
  rw [kap_prod]
  apply prod_congr rfl
  intro i hi
  congr 1 <;> ring

lemma delta_tendsto (n : ℕ) : Tendsto (fun k : ℕ => delta n k) atTop (𝓝 0) := by
  have h := tendsto_finset_sum (range (2*n)) (fun i _ => inv_atTop (-(n:ℝ)+i+3/2))
  simp only [sum_const_zero] at h
  apply h.congr
  intro k
  rw [delta_sum]
  apply sum_congr rfl
  intro i hi
  congr 1
  ring

lemma tail_translate_tendsto (c : ℤ) : Tendsto (fun k : ℕ => hbTail ((k:ℤ)+c)) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun k : ℕ => ((k:ℝ)+((c:ℝ)+1/2))⁻¹)
  · exact Filter.Eventually.of_forall (fun k => tail_pos _)
  · filter_upwards [eventually_ge_atTop c.natAbs] with k hk
    have h : 0≤(k:ℤ)+c := by omega
    apply (tail_le_small _ h).trans_eq
    push_cast
    ring
  · exact inv_atTop ((c:ℝ)+1/2)

lemma sG_tendsto (n : ℕ) : Tendsto (sG n) atTop (𝓝 (remainder n)) := by
  let u : ℝ := 2*(n:ℝ)+1
  let x := fun k : ℕ => (n:ℝ)+k+1
  let y := fun k : ℕ => (k:ℝ)-n+1/2
  let d := fun k : ℕ => 3*(n:ℝ)+k+3/2
  have hu : 0<u := by dsimp [u]; positivity
  have xi : Tendsto (fun k => (x k)⁻¹) atTop (𝓝 0) := by
    apply (inv_atTop ((n:ℝ)+1)).congr
    intro k
    unfold x
    congr 1
    ring
  have di : Tendsto (fun k => (d k)⁻¹) atTop (𝓝 0) := by
    apply (inv_atTop (3*(n:ℝ)+3/2)).congr
    intro k
    unfold d
    congr 1
    ring
  have d1i : Tendsto (fun k => (d k+1)⁻¹) atTop (𝓝 0) := by
    apply (inv_atTop (3*(n:ℝ)+5/2)).congr
    intro k
    unfold d
    congr 1
    ring
  have yx : Tendsto (fun k => y k/x k) atTop (𝓝 1) := by
    apply (ratio_atTop (-(n:ℝ)+1/2) ((n:ℝ)+1)).congr
    intro k
    unfold x y
    congr 1 <;> ring
  have yd : Tendsto (fun k => y k/d k) atTop (𝓝 1) := by
    apply (ratio_atTop (-(n:ℝ)+1/2) (3*(n:ℝ)+3/2)).congr
    intro k
    unfold d y
    congr 1 <;> ring
  have y1x : Tendsto (fun k => (y k-1)/x k) atTop (𝓝 1) := by
    apply (ratio_atTop (-(n:ℝ)-1/2) ((n:ℝ)+1)).congr
    intro k
    unfold x y
    congr 1 <;> ring
  have y1d : Tendsto (fun k => (y k-1)/(d k+1)) atTop (𝓝 1) := by
    apply (ratio_atTop (-(n:ℝ)-1/2) (3*(n:ℝ)+5/2)).congr
    intro k
    unfold d y
    congr 1 <;> ring
  have hr0 : Tendsto (fun k => r0 (x k) (y k) (d k) u) atTop (𝓝 (-4/u)) := by
    have h := ((yx.mul y1d).mul di).sub (yd.const_mul (4/u))
    simp only [one_mul,mul_one,mul_zero,zero_sub] at h
    refine (show Tendsto _ _ (𝓝 (-4/u)) from by simpa only [neg_div] using h).congr ?_
    intro k
    unfold r0
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hr1 : Tendsto (fun k => r1 (x k) (y k) (d k) u) atTop (𝓝 (-4/u^2)) := by
    have h := (((yx.const_mul 4).sub (xi.const_mul 2)).sub (yx.mul y1x)).mul (di.mul d1i)
    have h' := h.sub ((di.const_mul (8/u)).add (yd.const_mul (4/u^2)))
    simp only [mul_one,mul_zero,sub_zero,zero_add,zero_sub] at h'
    refine (show Tendsto _ _ (𝓝 (-4/u^2)) from by simpa only [neg_div] using h').congr ?_
    intro k
    unfold r1
    rw [pow_two (x k)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hr2 : Tendsto (fun k => r2 (x k) (y k) (d k) u) atTop (𝓝 0) := by
    have h := (((xi.const_mul 4).sub (((yx.const_mul 4).sub (xi.const_mul 2)).mul xi)).add
      ((yx.mul y1x).mul xi)).mul (di.mul d1i)
    have h' := h.sub (di.const_mul (8/u^2))
    simp only [mul_one,mul_zero,zero_sub,zero_add,sub_zero] at h'
    apply h'.congr
    intro k
    unfold r2
    rw [pow_succ (x k) 2,pow_two (x k)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hd := delta_tendsto n
  have ht1 : Tendsto (fun k : ℕ => hbTail ((n:ℤ)+k)) atTop (𝓝 0) := by
    simpa only [add_comm (n:ℤ)] using tail_translate_tendsto (n:ℤ)
  have ht2 : Tendsto (fun k : ℕ => hbTail ((k:ℤ)-n)) atTop (𝓝 0) := by
    simpa only [sub_eq_add_neg] using tail_translate_tendsto (-(n:ℤ))
  have h := ((kap_tendsto n).div_const 3).mul (((hr2.add (yd.const_mul (8/u^3))).add
    ((hd.const_mul 2).mul hr1)).add
      ((((hd.pow 2).const_mul 2).sub ((ht1.add ht2).const_mul 2)).mul hr0))
  simp only [mul_zero,zero_mul,add_zero,zero_add,sub_zero,mul_one,zero_pow (by decide : 2≠0)] at h
  have he : (1/3:ℝ)*(8/u^3) = remainder n := by
    unfold remainder u
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← he]
  apply h.congr
  intro k
  unfold sG
  dsimp [x,y,d,u]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

-- Reciprocal sums needed to evaluate the two boundaries of the zeta identity.
noncomputable def ro (n : ℕ) : ℝ := ((n : ℝ)+1/2)⁻¹
noncomputable def rr (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
noncomputable def zr : ℝ := ∑' n : ℕ, (rr n)^3

lemma ro_pos (n : ℕ) : 0 < ro n := by unfold ro; positivity
lemma rr_pos (n : ℕ) : 0 < rr n := by unfold rr; positivity
lemma rr_le_ro (n : ℕ) : rr n ≤ ro n := by
  unfold rr ro
  exact inv_anti₀ (by positivity) (by linarith)
lemma ro_le (n : ℕ) : ro n ≤ 2*rr n := by
  unfold ro rr
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hp : 0 < (n : ℝ)+1/2 := by positivity
  have hq : 0 < (n : ℝ)+1 := by positivity
  rw [← one_div, ← one_div, mul_one_div]
  apply (div_le_div_iff₀ hp hq).2
  linarith

lemma summable_rr_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n => rr n ^ p) := by
  simpa [rr,inv_pow,Nat.cast_add] using
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr hp)

lemma summable_ro_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n => ro n ^ p) := by
  refine ((summable_rr_pow hp).mul_left ((2:ℝ)^p)).of_nonneg_of_le
    (fun n => pow_nonneg (ro_pos n).le _) ?_
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (ro_pos n).le (ro_le n) p

lemma ro_tendsto : Tendsto ro atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1/2) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) x] with n hn
    linarith
  exact tendsto_inv_atTop_zero.comp ht

lemma ro_shift_hasSum (N : ℕ) :
    HasSum (fun m => ro m - ro (m+N)) (∑ j ∈ range N, ro j) := by
  have he (m : ℕ) :
      ro m - ro (m+N) = (N : ℝ) * ro m * ro (m+N) := by
    unfold ro
    push_cast
    field_simp
    <;> ring
  have hmono (m : ℕ) : ro (m+N) ≤ ro m := by
    unfold ro
    apply inv_anti₀ (by positivity)
    push_cast
    linarith [show 0 ≤ (N : ℝ) by positivity]
  have hh : Summable (fun m => ro m - ro (m+N)) := by
    refine ((summable_ro_pow (p := 2) (by norm_num)).mul_left (N : ℝ)).of_nonneg_of_le
      (fun m => sub_nonneg.mpr (hmono m)) ?_
    intro m
    rw [he, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono m) (ro_pos m).le) (by positivity)
  have hsum (M : ℕ) :
      ∑ m ∈ range M, (ro m - ro (m+N)) =
        (∑ j ∈ range N, ro j) - ∑ j ∈ range N, ro (M+j) := by
    have e1 := sum_range_add ro M N
    have e2 := sum_range_add ro N M
    rw [Nat.add_comm N M] at e2
    simp only [Nat.add_comm N] at e2
    rw [sum_sub_distrib]
    linarith
  have hg (j : ℕ) : Tendsto (fun M => ro (M+j)) atTop (𝓝 0) :=
    ro_tendsto.comp (tendsto_atTop.2 fun d => by
      filter_upwards [eventually_ge_atTop d] with m hm
      change d ≤ m+j
      omega)
  have hg' : Tendsto (fun M => ∑ j ∈ range N, ro (M+j)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (range N) (fun j _ => hg j)
  have hout := tendsto_nhds_unique hh.hasSum.tendsto_sum_nat
    ((by simpa only [sub_zero] using hg'.const_sub (∑ j ∈ range N, ro j) :
      Tendsto (fun M => (∑ j ∈ range N, ro j)-∑ j ∈ range N, ro (M+j)) atTop
        (𝓝 (∑ j ∈ range N, ro j))).congr (fun M => (hsum M).symm))
  exact hout ▸ hh.hasSum

lemma ro_shift_one (n : ℕ) :
    HasSum (fun m => ro (n+m)-ro (n+m+1)) (ro n) := by
  have h0 : HasSum (fun m => ro m-ro (m+1)) (ro 0) := by
    simpa using ro_shift_hasSum 1
  have he : ro n + (∑ i ∈ range n, (ro i-ro (i+1))) = ro 0 := by
    rw [sum_range_sub']
    ring
  have hh := (hasSum_nat_add_iff n (f := fun m => ro m-ro (m+1))).mpr (he.symm ▸ h0)
  simpa only [Nat.add_comm n] using hh

lemma ro_tail_bound (n : ℕ) : ∑' m : ℕ, ro (m+n+1)^2 ≤ ro n := by
  have ht : Summable (fun m : ℕ => ro (m+n+1)^2) := by
    simpa only [Nat.add_assoc] using
      ((summable_nat_add_iff (n+1)).2 (summable_ro_pow (p:=2) (by norm_num)))
  rw [← (ro_shift_one n).tsum_eq]
  refine ht.tsum_le_tsum (fun m => ?_) (ro_shift_one n).summable
  conv_rhs => rw [Nat.add_comm n m]
  unfold ro
  push_cast
  have ha : 0 < (m : ℝ)+n+1/2 := by positivity
  have hb : 0 < (m : ℝ)+n+1+1/2 := by positivity
  field_simp [ha.ne',hb.ne']
  nlinarith

noncomputable def paired (n : ℕ) (x : ℝ) : ℝ :=
  x^(2*n+1)/((2*n:ℕ)+1) - x^(2*n+2)/((2*n:ℕ)+2)

lemma paired_one (n : ℕ) : paired n 1 = (ro n-rr n)/2 := by
  unfold paired ro rr
  push_cast
  have hn : 0 ≤ (n : ℝ) := by positivity
  field_simp
  <;> ring

lemma paired_mono (n : ℕ) : MonotoneOn (paired n) (Icc (0 : ℝ) 1) := by
  have hder (x : ℝ) : HasDerivAt (paired n) (x^(2*n)*(1-x)) x := by
    have h1 := ((hasDerivAt_id x).pow (2*n+1)).div_const (((2*n:ℕ)+1):ℝ)
    have h2 := ((hasDerivAt_id x).pow (2*n+2)).div_const (((2*n:ℕ)+2):ℝ)
    convert h1.sub h2 using 1 <;> try rfl <;> try dsimp [id]
    have a : 2*n+1-1 = 2*n := by omega
    have b : 2*n+2-1 = 2*n+1 := by omega
    rw [a,b,pow_succ]
    push_cast
    field_simp
    <;> ring
    <;> simp only [id]
  exact monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by unfold paired; fun_prop)
    (fun x _ => (hder x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hder x).deriv]
      rw [interior_Icc] at hx
      exact mul_nonneg (pow_nonneg hx.1.le _) (sub_nonneg.mpr hx.2.le))

lemma paired_tsum_eq {x : ℝ} (hx : |x| < 1) :
    (∑' n, paired n x) = Real.log (1+x) := by
  have hn : |(-x)| < 1 := by simpa using hx
  have h : HasSum (fun n : ℕ => -((-x)^(n+1)/((n:ℝ)+1))) (Real.log (1+x)) := by
    simpa only [sub_neg_eq_add,neg_neg] using (Real.hasSum_pow_div_log_of_abs_lt_one hn).neg
  let f := fun n : ℕ => -((-x)^(n+1)/((n:ℝ)+1))
  have hE : Summable (fun k : ℕ => f (2*k)) :=
    h.summable.comp_injective (i := fun k : ℕ => 2*k) (by intro a b h; dsimp at h; omega)
  have hO : Summable (fun k : ℕ => f (2*k+1)) :=
    h.summable.comp_injective (i := fun k : ℕ => 2*k+1) (by intro a b h; dsimp at h; omega)
  have he (n : ℕ) : (-x)^(2*n) = x^(2*n) := by
    rw [pow_mul, pow_mul, neg_sq]
  have he1 (n : ℕ) : (-x)^(2*n+1) = -x^(2*n+1) := by
    rw [pow_succ,pow_succ,he]
    ring
  have he2 (n : ℕ) : (-x)^(2*n+1+1) = x^(2*n+2) := by
    rw [pow_succ,he1,show 2*n+2 = 2*n+1+1 by omega,pow_succ]
    ring
  have hh : (fun n => f (2*n)+f (2*n+1)) = (fun n => paired n x) := by
    funext n
    dsimp only [f,paired]
    rw [he1,he2]
    push_cast
    ring
  rw [← hh,hE.tsum_add hO]
  exact (tsum_even_add_odd hE hO).trans h.tsum_eq

lemma ro_rr_hasSum : HasSum (fun n => ro n - rr n) (2*Real.log 2) := by
  have h1 : Summable (fun n => paired n 1) := by
    refine ((summable_rr_pow (p := 2) (by norm_num)).mul_left 1).of_nonneg_of_le ?_ ?_
    · intro n
      have hg : paired n 0 ≤ paired n 1 := paired_mono n (by simp) (by simp) zero_le_one
      simpa [paired,zero_pow (by omega : 2*n+1≠0),zero_pow (by omega : 2*n+2≠0)] using hg
    · intro n
      rw [paired_one,one_mul]
      have he : (ro n-rr n)/2 = ro n * rr n / 4 := by
        unfold ro rr
        have h0 : 0 < (n : ℝ)+1/2 := by positivity
        have h1 : 0 < (n : ℝ)+1 := by positivity
        field_simp [h0.ne',h1.ne']
        <;> ring
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_right (ro_le n) (rr_pos n).le]
  have hc : ContinuousOn (fun x => ∑' n, paired n x) (Icc 0 1) := by
    apply continuousOn_tsum (u := fun n => paired n 1) (fun n => by unfold paired; fun_prop) h1
    intro n x hx
    have h0 := paired_mono n (by simp : 0 ∈ Icc (0:ℝ) 1) hx hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      simpa [paired,zero_pow (by omega : 2*n+1≠0),zero_pow (by omega : 2*n+2≠0)] using h0)]
    exact paired_mono n hx (by simp) hx.2
  let v : ℕ → ℝ := fun n => 1 - rr n
  have hv0 (n : ℕ) : 0 ≤ v n := by
    unfold v rr
    have hh : ((n : ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [show 0≤(n:ℝ) by positivity])
    linarith
  have hv1 (n : ℕ) : v n < 1 := by unfold v; linarith [rr_pos n]
  have hv : Tendsto v atTop (𝓝 1) := by
    have hrr := ro_tendsto
    have hrr' : Tendsto rr atTop (𝓝 0) := squeeze_zero (fun n => (rr_pos n).le) rr_le_ro hrr
    simpa [v] using hrr'.const_sub 1
  have hv' : Tendsto v atTop (𝓝[Icc (0:ℝ) 1] 1) :=
    tendsto_inf.2 ⟨hv, tendsto_principal.mpr (.of_forall fun n => ⟨hv0 n, (hv1 n).le⟩)⟩
  have hL : Tendsto (fun n => Real.log (1+v n)) atTop (𝓝 (Real.log 2)) := by
    have hh : Tendsto (fun n => (1:ℝ)+v n) atTop (𝓝 2) := by
      convert hv.const_add 1 using 1 <;> norm_num
    exact (Real.continuousAt_log (by norm_num : (2:ℝ)≠0)).tendsto.comp hh
  have he := tendsto_nhds_unique ((hc 1 (by simp)).tendsto.comp hv')
    (hL.congr (fun n => (paired_tsum_eq (by simpa [abs_of_nonneg (hv0 n)] using hv1 n)).symm))
  have h1e : HasSum (fun n => paired n 1) (Real.log 2) := he ▸ h1.hasSum
  have hh := h1e.mul_left (2:ℝ)
  have eqf : (fun n => (2:ℝ)*paired n 1) = fun n => ro n-rr n := by
    funext n
    rw [paired_one]
    ring
  rwa [eqf] at hh

lemma ro_rr_shift_tsum (n : ℕ) :
    ∑' m, (rr m-ro (m+n+1)) = (∑ j ∈ range (n+1), ro j)-2*Real.log 2 := by
  have h := (ro_shift_hasSum (n+1)).sub ro_rr_hasSum
  have h' : HasSum (fun m => rr m-ro (m+n+1)) ((∑ j ∈ range (n+1), ro j)-2*Real.log 2) := by
    have he : (fun m => (ro m-ro (m+(n+1))) - (ro m-rr m)) =
        (fun m => rr m-ro (m+n+1)) := by
      funext m; simp only [Nat.add_assoc]; ring
    rwa [he] at h
  exact h'.tsum_eq

-- Partial fractions and reindexing cancel the two sums over triangular index sets.
lemma ro_euler :
    (∑' m : ℕ, rr m * (∑' n : ℕ, ro (m+n+1)^2)) =
      (∑' n : ℕ, ro n^3) - 2*Real.log 2*(∑' n : ℕ, ro n^2) := by
  let A := fun m n : ℕ => ro m * ro (m+n+1)^2
  let B := fun m n : ℕ => rr m * ro (m+n+1)^2
  let C := fun m n : ℕ => if m<n then ro m * ro n^2 else 0
  have hs (m : ℕ) : Summable (fun n => ro (m+n+1)^2) := by
    simpa [Nat.add_comm m,Nat.add_assoc] using
      (summable_nat_add_iff (m+1)).2 (summable_ro_pow (p:=2) (by norm_num))
  have hA : Summable (Function.uncurry A) := by
    apply (summable_prod_of_nonneg (fun p => by
      change 0 ≤ A p.1 p.2; unfold A; exact mul_nonneg (ro_pos _).le (sq_nonneg _))).2
    refine ⟨fun m => (hs m).mul_left (ro m), ?_⟩
    apply (summable_ro_pow (p:=2) (by norm_num)).of_nonneg_of_le
      (fun m => tsum_nonneg (fun n => by unfold A; exact mul_nonneg (ro_pos _).le (sq_nonneg _)))
    intro m
    change (∑' n, A m n) ≤ _
    rw [show (fun n => A m n) = fun n => ro m * ro (m+n+1)^2 by rfl, (hs m).tsum_mul_left]
    rw [pow_two]
    apply mul_le_mul_of_nonneg_left _ (ro_pos _).le
    simpa [Nat.add_comm m] using ro_tail_bound m
  have hB : Summable (Function.uncurry B) :=
    hA.of_nonneg_of_le (fun p => by change 0 ≤ B p.1 p.2; unfold B; exact mul_nonneg (rr_pos _).le (sq_nonneg _))
      (fun p => mul_le_mul_of_nonneg_right (rr_le_ro _) (sq_nonneg _))
  have hsC (m : ℕ) : Summable (C m) := by
    refine ((summable_ro_pow (p := 2) (by norm_num)).mul_left (ro m)).of_nonneg_of_le
      (fun n => by unfold C; split_ifs <;> first | exact le_rfl | exact mul_nonneg (ro_pos _).le (sq_nonneg _))
      (fun n => by unfold C; split_ifs <;> first | exact le_rfl | exact mul_nonneg (ro_pos _).le (sq_nonneg _))
  have hCeq (m : ℕ) : (∑' n, C m n) = ∑' n, A m n := by
    rw [← (hsC m).sum_add_tsum_nat_add (m+1)]
    have hfin : ∑ i ∈ range (m+1), C m i = 0 := by
      apply sum_eq_zero
      intro n hn
      simp [C,show ¬m<n by exact not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hn))]
    rw [hfin,zero_add]
    congr 1
    ext n
    have h : m < n+(m+1) := by omega
    simp [C,A,h,show n+(m+1)=m+n+1 by omega]
  have hC : Summable (Function.uncurry C) := by
    apply (summable_prod_of_nonneg (fun p => by
      change 0 ≤ C p.1 p.2; unfold C; split_ifs <;> first | exact le_rfl | exact mul_nonneg (ro_pos _).le (sq_nonneg _))).2
    exact ⟨hsC, hA.prod.congr (fun m => (hCeq m).symm)⟩
  have hCn (n : ℕ) : (∑' m, C m n) = (ro n)^2 * (∑ j ∈ range n, ro j) := by
    have h : Summable (fun m => C m n) :=
      (hC.comp_injective (i:=Prod.swap) Prod.swap_injective).prod_factor n
    rw [← h.sum_add_tsum_nat_add n]
    have hh : (fun m : ℕ => C (m+n) n) = fun _ => 0 := by
      ext m
      simp [C,show ¬m+n<n by omega]
    change (∑ m ∈ range n, C m n) + (∑' m, C (m+n) n) = _
    rw [hh,tsum_zero,add_zero,mul_sum]
    exact sum_congr rfl (fun m hm => by simp [C,mem_range.mp hm,mul_comm])
  have hpartial (n : ℕ) : (∑' m, B m n) =
      ro n^3 - (2*Real.log 2)*ro n^2 + ((∑' m, C m n) - ∑' m, A n m) := by
    have he (m : ℕ) :
        B m n = ro n^2*(rr m-ro (m+n+1))-A n m := by
      unfold A B ro rr
      push_cast
      have h1 : 0 < (m : ℝ)+1 := by positivity
      have h2 : 0 < (n : ℝ)+1/2 := by positivity
      have h3 : 0 < (m : ℝ)+n+1+1/2 := by positivity
      rw [show (n : ℝ)+m+1+1/2 = (m : ℝ)+n+1+1/2 by ring]
      field_simp [h1.ne', h2.ne', h3.ne']
      <;> ring
    simp_rw [he]
    have hh := ((ro_shift_hasSum (n+1)).sub ro_rr_hasSum).summable
    have hr : Summable (fun m => rr m-ro (m+n+1)) := hh.congr (fun m => by
      simp only [Nat.add_assoc]; ring)
    have hAn : Summable (A n) := hA.prod_factor n
    rw [(hr.mul_left (ro n^2)).tsum_sub hAn,hr.tsum_mul_left,ro_rr_shift_tsum,hCn,sum_range_succ]
    ring
  calc
    _ = ∑' m, ∑' n, B m n := by
      congr 1
      ext m
      exact ((hs m).tsum_mul_left (rr m)).symm
    _ = ∑' n, ∑' m, B m n := hB.tsum_comm.symm
    _ = _ := by
      simp_rw [hpartial]
      have ha : Summable (fun n => ∑' m, A n m) := hA.prod
      have hc : Summable (fun n => ∑' m, C m n) :=
        (hC.comp_injective (i:=Prod.swap) Prod.swap_injective).prod
      have hs3 := summable_ro_pow (p:=3) (by norm_num)
      have hs2 := (summable_ro_pow (p:=2) (by norm_num)).mul_left (2*Real.log 2)
      rw [(hs3.sub hs2).tsum_add (hc.sub ha),hs3.tsum_sub hs2,hc.tsum_sub ha,
        (summable_ro_pow (p := 2) (by norm_num)).tsum_mul_left]
      rw [hC.tsum_comm]
      simp_rw [hCeq]
      ring

lemma ro_cube_tsum : (∑' n : ℕ, ro n^3) = 7*zr := by
  let f := fun n : ℕ => ((n : ℝ)^3)⁻¹
  have h : Summable f := Real.summable_nat_pow_inv.mpr (by norm_num)
  have he := h.comp_injective (i := fun n : ℕ => 2*n) (by intro a b h; dsimp at h; omega)
  have ho := h.comp_injective (i := fun n : ℕ => 2*n+1) (by intro a b h; dsimp at h; omega)
  have htot : ∑' n, f n = zr := by
    rw [h.tsum_eq_zero_add]
    simp [zr,f,rr,inv_pow,Nat.cast_add]
  have hE : ∑' n, f (2*n) = (1/8:ℝ)*zr := by
    have hh (n : ℕ) : f (2*n) = (1/8:ℝ)*f n := by
      unfold f
      push_cast
      rw [mul_pow,mul_inv]
      norm_num
    simp_rw [hh]
    rw [h.tsum_mul_left,htot]
  have hO : ∑' n, f (2*n+1) = (1/8:ℝ)*(∑' n, ro n^3) := by
    have hh (n : ℕ) : f (2*n+1) = (1/8:ℝ)*ro n^3 := by
      unfold f ro
      push_cast
      have hh : (2:ℝ)*n+1 = 2*((n:ℝ)+1/2) := by ring
      rw [hh,mul_pow,mul_inv,inv_pow]
      norm_num
    simp_rw [hh]
    rw [(summable_ro_pow (p := 3) (by norm_num)).tsum_mul_left]
  have hEq := tsum_even_add_odd (f := f) he ho
  rw [hE,hO, htot] at hEq
  linarith


noncomputable def zetaTerm (n : ℕ) : ℝ :=
  let k : ℝ := ((n+1 : ℕ) : ℝ)
  OMA.S_mo_487361.g (n+1) * (448*k^4-104*k^3+24*k^2-8*k+1) /
    ((2*k-1)^4*k^3)

lemma kap_succ_zero (n : ℕ) :
    kap ((n:ℤ)+1) 0 = kap n 0 *
       (((n:ℝ)+3/2)^2 * (1/2-(n:ℝ)) /
        ((3*(n:ℝ)+3/2)*(3*(n:ℝ)+5/2)*(3*(n:ℝ)+7/2))) := by
  unfold kap
  simp only [add_zero,zero_sub]
  have hn : gammaConst (-(n:ℤ)) = gammaConst (-(n:ℤ)-1) * (1/2-(n:ℝ)) := by
    have h := gammaConst_succ (-(n:ℤ)-1)
    rw [show -(n:ℤ)-1+1 = -(n:ℤ) by ring] at h
    have he : (((-(n:ℤ)-1):ℤ):ℝ)+3/2 = 1/2-(n:ℝ) := by push_cast; ring
    simpa only [he] using h
  rw [show -(↑n+1:ℤ) = -(n:ℤ)-1 by ring,
    show 3*((n:ℤ)+1) = 3*(n:ℤ)+1+1+1 by ring]
  rw [gammaConst_succ (n:ℤ),gammaConst_succ (3*(n:ℤ)+1+1),
      gammaConst_succ (3*(n:ℤ)+1),gammaConst_succ (3*(n:ℤ)), hn]
  have hp : (1/2-(n:ℝ)) ≠ 0 := by
    convert half_ne (-(n:ℤ)-1) using 1 <;> push_cast <;> ring
  push_cast
  rw [show 3*(n:ℝ)+1+1+3/2=3*(n:ℝ)+7/2 by ring,
    show 3*(n:ℝ)+1+3/2=3*(n:ℝ)+5/2 by ring]
  have hpc : (1-2*(n:ℝ)) ≠ 0 := by
    rw [show 1-2*(n:ℝ)=2*(1/2-(n:ℝ)) by ring]
    exact mul_ne_zero (by norm_num) hp
  have hpc' : (1-(n:ℝ)*2) ≠ 0 := by rwa [mul_comm (n:ℝ) 2]
  field_simp [gammaConst_ne,hp,hpc]
  <;> ring_nf <;> field_simp [hpc'] <;> ring

lemma kap_zero (n : ℕ) :
    kap n 0 = -b n * (2*(n:ℝ)+1)^2/((2*(n:ℝ)-1)*(6*(n:ℝ)+1)) := by
  induction n with
  | zero =>
    change kap ((0:ℕ):ℤ) ((0:ℕ):ℤ) = _
    rw [kap_prod 0 0]
    norm_num [b_zero]
  | succ n ih =>
    rw [Int.natCast_succ, kap_succ_zero, ih,b_succ]
    push_cast
    have he : 2*(n:ℝ)-1 ≠ 0 := by
      intro h
      have h' : 2*(n:ℤ)-1 = 0 := by exact_mod_cast h
      omega
    rw [show 2*((n:ℝ)+1)-1=2*(n:ℝ)+1 by ring,
      show 6*((n:ℝ)+1)+1=6*(n:ℝ)+7 by ring]
    field_simp [he]
    <;> ring

lemma logG_b_weight (n : ℕ) :
    let t : ℝ := 2*(n:ℝ)+1
    logG n 0 = b n*(2*(7*t^2+10*t+4)/(3*(3*t-2)*(3*t+2)*(t+1))) := by
  dsimp only
  unfold logG
  rw [logF.eq_1]
  simp only [Nat.cast_zero,add_zero]
  let t : ℝ := 2*(n:ℝ)+1
  change b n/(2*t)*(logP t 0/(3*(3*t-2)*(3*t+2)*(t+1)^2))=_
  have ht : 1≤t := by dsimp [t]; linarith [show 0≤(n:ℝ) by positivity]
  have h1 : (3*t-2)≠0 := by linarith
  have h2 : (3*t+2)≠0 := by linarith
  have h3 : t≠0 := by linarith
  have h4 : t+1≠0 := by linarith
  unfold logP
  field_simp [h1,h2,h3,h4]
  <;> ring

-- The target summand is a linear combination of the log summand and the quadratic coefficient.
lemma zetaTerm_cert (n : ℕ) :
    zetaTerm n = (16+4*hbTail 0)*logG n 0 - 3*sG n 0 := by
  unfold zetaTerm sG delta r0 r1 r2
  simp only [Nat.cast_zero,Int.cast_zero,add_zero,zero_add,zero_sub]
  rw [g_succ,b_succ,kap_zero,halfDiff_pair,halfTail_pair,logG_b_weight]
  push_cast
  have hn : 0≤(n:ℝ) := by positivity
  have he : 2*(n:ℝ)-1 ≠ 0 := by
    intro h
    have hh : 2*(n:ℤ)-1=0 := by exact_mod_cast h
    omega
  have he' : (n:ℝ)-1/2≠0 := by
    intro hh; apply he; linarith
  rw [show 2*((n:ℝ)+1)-1=2*(n:ℝ)+1 by ring,
    show 3*(2*(n:ℝ)+1)-2=6*(n:ℝ)+1 by ring,
    show 3*(2*(n:ℝ)+1)+2=6*(n:ℝ)+5 by ring]
  field_simp [he,he']
  <;> ring

lemma zetaTerm_summable : Summable zetaTerm := by
  let q : ℝ := 1/9
  have hu : Summable (fun n : ℕ => ((n:ℝ)+1)^4*q^n) := by
    have hh := (summable_nat_add_iff 1).2
      (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 4 (r:=q) (by norm_num [q]))
    refine (hh.mul_left (9:ℝ)).congr (fun n => ?_)
    dsimp [q]
    push_cast
    rw [pow_succ (1/9:ℝ)]
    ring
  apply (hu.mul_left 585).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,zetaTerm,g_succ]
  push_cast
  let x : ℝ := (n:ℝ)+1
  have hx : 1≤x := by dsimp [x]; linarith [show 0≤(n:ℝ) by positivity]
  have hpos : 0<x := by linarith
  have hden : 1≤(2*x-1)^4*x^3 := by
    have h1 : 1≤2*x-1 := by linarith
    calc
      1 = (1:ℝ)*1 := by norm_num
      _ ≤ _ := mul_le_mul (one_le_pow₀ h1) (one_le_pow₀ hx) (by norm_num) (by positivity)
  change |-b (n+1)*(448*x^4-104*x^3+24*x^2-8*x+1)/((2*x-1)^4*x^3)| ≤ 585*(x^4*q^n)
  rw [abs_div,abs_of_pos (by linarith : 0<(2*x-1)^4*x^3),abs_mul,abs_neg]
  have hpoly : |448*x^4-104*x^3+24*x^2-8*x+1|≤585*x^4 := by
    have h1 : 1≤x^4 := one_le_pow₀ hx
    have h2 : x≤x^4 := by
      have h : 1≤x^3 := one_le_pow₀ hx
      rw [pow_succ _ 3,mul_comm]
      simpa using mul_le_mul_of_nonneg_left h hpos.le
    have h3 : x^2≤x^4 := by
      have h : 1≤x^2 := one_le_pow₀ hx
      rw [show x^4=x^2*x^2 by ring]
      simpa using mul_le_mul_of_nonneg_left h (sq_nonneg x)
    have h4 : x^3≤x^4 := by
      rw [pow_succ _ 3]
      simpa using mul_le_mul_of_nonneg_left hx (pow_nonneg hpos.le 3)
    rw [abs_le]
    constructor <;> nlinarith [pow_nonneg hpos.le 4,pow_nonneg hpos.le 3,sq_nonneg x]
  have hb : |b (n+1)| ≤ q^n := by
    refine (b_bound (n+1)).trans ?_
    unfold q
    rw [pow_succ (1/9:ℝ)]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  calc
    _ ≤ |b (n+1)| *|448*x^4-104*x^3+24*x^2-8*x+1| := by
      apply (div_le_iff₀ (by linarith)).2
      simpa using mul_le_mul_of_nonneg_left hden (by positivity :
        0 ≤ |b (n+1)| *|448*x^4-104*x^3+24*x^2-8*x+1|)
    _ ≤ q^n*(585*x^4) := by
      exact mul_le_mul hb hpoly (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma remainder_hasSum : HasSum remainder ((7/3)*zr) := by
  have he (n : ℕ) : remainder n = ro n^3/3 := by
    unfold ro remainder
    rw [show 2*(n:ℝ)+1 = 2*((n:ℝ)+1/2) by ring,inv_pow]
    have hn : (n:ℝ)+1/2 ≠ 0 := by positivity
    field_simp [hn]
    <;> ring
  have hh := (summable_ro_pow (p := 3) (by norm_num)).hasSum
  rw [ro_cube_tsum] at hh
  have hg := hh.mul_left (1/3:ℝ)
  have eqf : (fun n => (1/3:ℝ)*ro n^3) = remainder :=
    funext (fun n => by rw [he]; ring)
  rw [eqf] at hg
  simpa only [show ((1:ℝ)/3)*(7*zr) = (7/3)*zr by ring] using hg

lemma sF_zero_tsum : (∑' k, sF 0 k) = 1/3*zr - (4/3)*(7*zr-2*Real.log 2*(hbTail 0+4)) := by
  have he (k : ℕ) : sF 0 k = (1/3)*rr k ^ 3 - (4/3)*(rr k * hbTail k) := by
    unfold sF delta rr
    simp only [Nat.cast_zero,Int.cast_zero,zero_add,sub_zero,sub_self]
    have hkap : kap 0 (k:ℤ) = 1 := by
      change kap ((0:ℕ):ℤ) (k:ℤ) = 1
      rw [kap_prod 0 k]
      simp
    rw [hkap]
    have hk : (k:ℝ)+1 ≠ 0 := by positivity
    field_simp [hk]
    <;> ring
  have ht : (∑' n, ro n^2) = hbTail 0+4 := by
    rw [(summable_ro_pow (p := 2) (by norm_num)).tsum_eq_zero_add]
    rw [show ro 0^2=4 by norm_num [ro]]
    rw [add_comm]
    congr 1
    unfold hbTail
    congr 1
    funext n
    unfold ro
    push_cast
    ring
  have hu (k : ℕ) : hbTail k = ∑' m : ℕ, ro (k+m+1)^2 := by
    unfold hbTail ro
    congr 1
    funext m
    push_cast
    ring
  have hb : Summable (fun n => rr n * hbTail n) := by
    refine (summable_ro_pow (p := 2) (by norm_num)).of_nonneg_of_le
      (fun n => mul_nonneg (rr_pos n).le (tail_pos _)) ?_
    intro n
    rw [pow_two,hu]
    apply mul_le_mul (rr_le_ro n) _ (tsum_nonneg (fun m => sq_nonneg _)) (ro_pos n).le
    simpa [Nat.add_comm n] using ro_tail_bound n
  simp_rw [he]
  rw [((summable_rr_pow (p := 3) (by norm_num)).mul_left (1/3:ℝ)).tsum_sub (hb.mul_left (4/3:ℝ)),
    (summable_rr_pow (p := 3) (by norm_num)).tsum_mul_left, hb.tsum_mul_left]
  simp_rw [hu]
  rw [ro_euler,ro_cube_tsum,ht]
  rfl

lemma zeta_hasSum_real : HasSum zetaTerm (20*zr) := by
  have hlog : HasSum (fun n => logG n 0) (2*Real.log 2) := by
    simpa only [logF_tsum] using log_hasSum_reduction
  have hFw (n k : ℕ) : sF (n+1) k - sF n k =
      (sG n (k+1)-remainder n) - (sG n k-remainder n) := by
    have hF (n k : ℕ) : sF n k = zF2 n k := (F2_eq n k).symm
    have hG (n k : ℕ) : sG n k = zG2 n k := (G2_eq n k).symm
    simp only [hF,hG]
    linarith [wz2 n k]
  have hGt (n : ℕ) : Tendsto (fun k => sG n k-remainder n) atTop (𝓝 0) := by
    simpa only [sub_self] using (sG_tendsto n).sub_const (remainder n)
  have hgs : Summable (fun n => sG n 0) := by
    refine (((hlog.summable.mul_left (16+4*hbTail 0)).sub zetaTerm_summable).mul_left (1/3:ℝ)).congr ?_
    intro n
    rw [zetaTerm_cert]
    ring
  have hz := (wz_sum hFw sF_row_summable hGt sF_tsum_tendsto
    (hgs.sub remainder_hasSum.summable)).add remainder_hasSum
  have hg : HasSum (fun n => sG n 0) ((∑' k,sF 0 k)+(7/3)*zr) := by
    simpa only [sub_add_cancel] using hz
  have hf := (hlog.mul_left (16+4*hbTail 0)).sub (hg.mul_left 3)
  have he : (16+4*hbTail 0)*(2*Real.log 2) - 3*((∑' k,sF 0 k)+(7/3)*zr) = 20*zr := by
    rw [sF_zero_tsum]
    ring
  rw [he] at hf
  simpa only [← zetaTerm_cert] using hf

lemma zr_complex : (zr:ℂ) = riemannZeta 3 := by
  rw [show (3:ℂ) = ((3:ℕ):ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by norm_num : 1<3)]
  have hs : Summable (fun n : ℕ => ((n:ℝ)^3)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have he : (∑' n : ℕ, ((n:ℝ)^3)⁻¹) = zr := by
    rw [hs.tsum_eq_zero_add]
    simp [zr,rr,inv_pow,Nat.cast_add]
  rw [← he, Complex.ofReal_tsum]
  simp [one_div]

end OMA.Mo487361

theorem OMA.solution : type_of% @OMA.S_mo_487361.main := by
  constructor
  · have h := OMA.Mo487361.log_hasSum_reduction
    rw [OMA.Mo487361.logF_tsum] at h
    simpa only [OMA.Mo487361.logG_zero] using h
  · have h := Complex.ofRealCLM.hasSum OMA.Mo487361.zeta_hasSum_real
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_ofNat,
      OMA.Mo487361.zr_complex,OMA.Mo487361.zetaTerm] using h
