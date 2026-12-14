import OMAReductions.R_oeis_a343802_R1

/-!
For A343802, write x = √(π² 10^n / 3) and N = ⌊x⌋ - 1.
The distance from N to x is 1 + {x}. Keep this margin in the sawtooth
estimate, since a uniform bound over all integers would lose the dependence
on the selected subsequence. Two discrete summations by parts control the
other terms from a single estimate for the Mertens function.

With ε = 3/(2n²), the normalized costs are 3ε for truncating the Dirichlet
series and 1/(4n) + ε/4 + εn for the periodic quadratic. Their sum is
7/(4n) + 39/(8n²). The first six exponents require neither estimate.

Source: https://oeis.org/A343802
-/

open Finset ArithmeticFunction Filter OMA.S_oeis_a343802

namespace OMA.R_oeis_a343802_R1_H1_R1

/-- Cancellation beyond the cutoff N/n, including the infinite tail. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  let N := (F n).toNat - 1
  ∀ k : ℕ, N / n ≤ k →
    |∑ d ∈ Ioc 0 k, (moebius d : ℝ)| ≤ 3 / (2 * (n : ℝ)^2) * k

/-- A one-sided bound on the signed sawtooth sum at the decimal endpoints. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  let x := Real.sqrt (Real.pi ^ 2 * 10 ^ n / 3)
  let N := (F n).toNat - 1
  (∑ d ∈ Ioc 0 N, (moebius d : ℝ) / d * (1 - 2 * Int.fract ((N : ℝ) / d))) +
    (7 / (4 * (n : ℝ)) + 39 / (8 * (n : ℝ)^2)) ≤ 12 / Real.pi ^ 2 * (1 + Int.fract x)

lemma floor_formula (n : ℕ) :
    F n = ⌊Real.sqrt (Real.pi ^ 2 * 10 ^ n / 3)⌋ := by
  unfold F
  split
  · next h =>
      congr 1
      symm
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), ← pow_mul,
        show n / 2 * 2 = n by omega]
      ring
  · next h =>
      congr 1
      symm
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul]
      conv_lhs => rw [show n = (n - 1) / 2 * 2 + 1 by omega, pow_succ]
      ring

lemma floor_margin (n : ℕ) : 3 * ((F n : ℝ) ^ 2) ≤ Real.pi ^ 2 * 10 ^ n := by
  have hp : (0 : ℝ) ≤ F n := by exact_mod_cast R_oeis_a343802_R1.floor_nonneg n
  rw [floor_formula] at hp ⊢
  have h := pow_le_pow_left₀ hp (Int.floor_le _) 2
  rw [Real.sq_sqrt (by positivity)] at h
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_endpoint (n : ℕ) (hn : n ≤ 5) :
    (∑ i ∈ Icc 1 ((F n).toNat - 1), Nat.totient i) < 10 ^ n := by
  have hf := floor_margin n
  have hpi : Real.pi ^ 2 < 3.1416 ^ 2 := by
    exact pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
  have bound (b : ℕ) (hb : 3.1416 ^ 2 * (10 : ℝ)^n < 3 * ((b : ℝ) + 2)^2)
      (hs : (∑ i ∈ Icc 1 b, Nat.totient i) < 10 ^ n) :
      (∑ i ∈ Icc 1 ((F n).toNat - 1), Nat.totient i) < 10 ^ n := by
    have hu : (F n).toNat - 1 ≤ b := by
      by_contra! h
      have hh : (b : ℝ) + 2 ≤ F n := by
        exact_mod_cast (show (b : ℤ) + 2 ≤ F n by omega)
      have := pow_le_pow_left₀ (by positivity) hh 2
      linarith [mul_lt_mul_of_pos_right hpi (show (0 : ℝ) < 10 ^ n by positivity)]
    exact lt_of_le_of_lt (sum_le_sum_of_subset (Icc_subset_Icc_right hu)) hs
  interval_cases n
  · exact bound 0 (by norm_num) (by decide)
  · exact bound 4 (by norm_num) (by decide)
  · exact bound 17 (by norm_num) (by decide)
  · exact bound 56 (by norm_num) (by decide +kernel)
  · exact bound 180 (by norm_num) (by decide +kernel)
  · exact bound 572 (by norm_num) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/oeis-a334701.lean#L1296-L1332 (via LTS Wiki)
lemma hasSum_moebius_div_sq :
    HasSum (fun k : ℕ => (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hmul : LSeries (fun n : ℕ => (ArithmeticFunction.zeta n : ℂ)) 2 *
      LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) 2 = 1 :=
    ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  have hzeta : LSeries (fun n : ℕ => (ArithmeticFunction.zeta n : ℂ)) 2 = (Real.pi : ℂ) ^ 2 / 6 := by
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLmu : LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) 2 =
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [hzeta] at hmul
    have hpi2 : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 := div_ne_zero (pow_ne_zero 2 hpi0) (by norm_num)
    apply mul_left_cancel₀ hpi2
    rw [hmul]
    push_cast
    field_simp [hpi0]
  have hsumC : HasSum (LSeries.term (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) 2)
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [← hLmu]
    exact (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hterm : ∀ k : ℕ, LSeries.term (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) 2 k =
      (((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [LSeries.term]
    · simp only [LSeries.term, hk, ↓reduceIte]
      have hpow : ((k : ℂ) ^ (2 : ℂ)) = ((k : ℂ) ^ (2 : ℕ)) := by norm_cast
      rw [hpow]
      push_cast
      rfl
  have hsumC' : HasSum (fun k : ℕ => (((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ))
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    convert hsumC using 1
    ext k
    exact (hterm k).symm
  exact Complex.hasSum_ofReal.mp hsumC'

/-- The compensating term 2ε/k absorbs the possible loss at each Abel step. -/
lemma tail_step {k m ε : ℝ} (hk : 0 < k) (he : 0 ≤ ε) (hm : |m| ≤ ε * k) :
    m / k^2 - m / (k+1)^2 + 2*ε/k - 2*ε/(k+1) ≥ 0 := by
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ m + ε*k by linarith [(abs_le.mp hm).1])
    (show 0 ≤ 2*k+1 by positivity), mul_nonneg he hk.le]

lemma quadratic_bound (N : ℕ) (hN : 0 < N) (ε : ℝ) (he : 0 ≤ ε)
    (hm : ∀ k : ℕ, N ≤ k → |∑ d ∈ Ioc 0 k, (moebius d : ℝ)| ≤ ε * k) :
    (∑ d ∈ Ioc 0 N, (moebius d : ℝ) / (d : ℝ)^2) ≤ 6 / Real.pi^2 + 3*ε/N := by
  let M (k : ℕ) := ∑ d ∈ Ioc 0 k, (moebius d : ℝ)
  let S (k : ℕ) := ∑ d ∈ Ioc 0 k, (moebius d : ℝ) / (d : ℝ)^2
  have inv (k : ℕ) (hk : N ≤ k) :
      S N - 3*ε/N ≤ S k - M k / (k : ℝ)^2 - 2*ε/k := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h : M N / (N : ℝ)^2 ≤ ε/N := by
        have h : M N ≤ ε*N := (abs_le.mp (hm N le_rfl)).2
        field_simp
        simpa [mul_comm] using h
      rw [mul_div_assoc, mul_div_assoc]
      linarith
    | succ k hk ih =>
      have hk' : (0 : ℝ) < k := by exact_mod_cast hN.trans_le hk
      have step := tail_step (m := M k) hk' he (hm k hk)
      have hs : S (k+1) = S k + (moebius (k+1) : ℝ) / ((k : ℝ)+1)^2 := by
        unfold S
        rw [sum_Ioc_succ_top (Nat.zero_le k), Nat.cast_add, Nat.cast_one]
      have hM : M (k+1) = M k + moebius (k+1) := sum_Ioc_succ_top (Nat.zero_le k) _
      rw [hs, hM, Nat.cast_add, Nat.cast_one, add_div]
      linarith
  apply sub_le_iff_le_add.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hasSum_moebius_div_sq.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (N+1)] with j hj
  obtain _ | k := j
  · omega
  have hk : N ≤ k := by omega
  have hk' := hN.trans_le hk
  have h : -(ε/(k : ℝ)) ≤ M k / (k : ℝ)^2 := by
    have h : -(ε*k) ≤ M k := (abs_le.mp (hm k hk)).1
    field_simp
    exact h
  have hz : range (k+1) = insert 0 (Ioc 0 k) := by ext i; simp
  rw [hz, sum_insert (by simp)]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, zero_add]
  change S N - 3*ε/N ≤ S k
  have hi := inv k hk
  rw [mul_div_assoc, mul_div_assoc] at hi
  rw [mul_div_assoc]
  linarith [hi, show 0 ≤ ε/(k : ℝ) by positivity]

lemma bump_bounds (x : ℝ) :
    0 ≤ Int.fract x * (1 - Int.fract x) ∧ Int.fract x * (1 - Int.fract x) ≤ 1/4 :=
  ⟨mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le),
    by nlinarith [sq_nonneg (Int.fract x - 1/2)]⟩

/-- The periodic quadratic is continuous across the jump in the sawtooth. -/
lemma bump_lipschitz (x y : ℝ) (hy : y ≤ x) :
    |Int.fract x * (1 - Int.fract x) - Int.fract y * (1 - Int.fract y)| ≤ x - y := by
  have hx0 := Int.fract_nonneg x
  have hy0 := Int.fract_nonneg y
  have hx1 := Int.fract_lt_one x
  have hy1 := Int.fract_lt_one y
  have h := Int.floor_mono hy
  rcases h.eq_or_lt with h | h
  · have e : Int.fract x - Int.fract y = x - y := by unfold Int.fract; rw [h]; ring
    have hd : 0 ≤ Int.fract x - Int.fract y := e.symm ▸ sub_nonneg.mpr hy
    rw [← e, abs_le]
    constructor <;> nlinarith only [mul_nonneg hd (add_nonneg hx0 hy0),
      mul_nonneg hd (show 0 ≤ 2 - Int.fract x - Int.fract y by linarith)]
  · have hf : (⌊y⌋ : ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast h
    have gap : Int.fract x + (1 - Int.fract y) ≤ x - y := by
      linarith [Int.floor_add_fract x, Int.floor_add_fract y]
    rw [abs_le]
    constructor <;> nlinarith [(bump_bounds x).1, (bump_bounds y).1,
      sq_nonneg (Int.fract y - 1), sq_nonneg (Int.fract x)]

lemma bump_step (N n k : ℕ) (h : N < n * (k + 1)) (ε m : ℝ)
    (he : 0 ≤ ε) (hm : |m| ≤ ε*k) :
    let g (j : ℕ) := Int.fract ((N : ℝ)/j) * (1 - Int.fract ((N : ℝ)/j))
    m * (g k - g (k+1)) ≥ -(ε*n) := by
  intro g
  apply neg_le_of_abs_le
  rw [abs_mul]
  by_cases hk : k = 0
  · subst k
    simp at hm
    rw [hm, abs_zero, zero_mul]
    positivity
  have hk' : (0 : ℝ) < k := by positivity
  have hh : (N : ℝ) < n * ((k : ℝ)+1) := by exact_mod_cast h
  calc
    _ ≤ ε*k * ((N : ℝ)/k - N/((k : ℝ)+1)) := by
      apply mul_le_mul hm _ (abs_nonneg _) (by positivity)
      unfold g
      rw [Nat.cast_add, Nat.cast_one]
      exact bump_lipschitz _ _ (div_le_div_of_nonneg_left (by positivity) hk' (by linarith))
    _ = ε * (N/((k : ℝ)+1)) := by field_simp; ring
    _ ≤ ε * n := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hh.le) he

/-- Use the trivial bound up to B = N/n. Beyond B, the first differences
of the periodic weight cost at most εn per step. -/
lemma correction_bound (N n : ℕ) (hN : 0 < N) (hn : 0 < n) (ε : ℝ) (he : 0 ≤ ε)
    (hm : ∀ k : ℕ, N / n ≤ k → |∑ d ∈ Ioc 0 k, (moebius d : ℝ)| ≤ ε * k) :
    -(N : ℝ) * (1/(4*(n : ℝ)) + ε/4 + ε*n) ≤
      ∑ d ∈ Ioc 0 N, (moebius d : ℝ) *
        (Int.fract ((N : ℝ)/d) * (1 - Int.fract ((N : ℝ)/d))) := by
  let B := N/n
  let g (j : ℕ) := Int.fract ((N : ℝ)/j) * (1 - Int.fract ((N : ℝ)/j))
  let M (k : ℕ) := ∑ d ∈ Ioc 0 k, (moebius d : ℝ)
  let R (k : ℕ) := ∑ d ∈ Ioc 0 k, (moebius d : ℝ) * g d
  have hb : B ≤ N := Nat.div_le_self _ _
  have small : -(N : ℝ) * (1/(4*(n : ℝ))) ≤ R B := by
    calc
      _ ≤ (B : ℝ) * (-(1/4)) := by
        have h : (B : ℝ) * n ≤ N := by exact_mod_cast Nat.div_mul_le_self N n
        field_simp
        linarith
      _ = ∑ _d ∈ Ioc 0 B, (-(1/4) : ℝ) := by simp
      _ ≤ R B := by
        apply sum_le_sum
        intro d _
        have hd : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
        apply neg_le_of_abs_le
        rw [abs_mul, abs_of_nonneg (bump_bounds _).1]
        exact (mul_le_mul hd (bump_bounds _).2 (bump_bounds _).1 zero_le_one).trans_eq
          (one_mul _)
  have bd : M B * g B ≤ ε * N / 4 := by
    have hu : M B ≤ ε*N := (abs_le.mp (hm B le_rfl)).2.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) he)
    exact (mul_le_mul hu (bump_bounds _).2 (bump_bounds _).1 (by positivity)).trans_eq
      (by ring)
  have inv (k : ℕ) (hk : B ≤ k) :
      -(N : ℝ) * (1/(4*(n : ℝ)) + ε/4) - k*(ε*n) ≤ R k - M k * g k := by
    induction k, hk using Nat.le_induction with
    | base => linarith [show 0 ≤ (B : ℝ) * (ε*n) by positivity]
    | succ k hk ih =>
      have hh : N < n * (k+1) := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_of_le hk)
      have step : M k * (g k - g (k+1)) ≥ -(ε*n) := bump_step N n k hh ε (M k) he (hm k hk)
      have hs : R (k+1) = R k + (moebius (k+1) : ℝ) * g (k+1) :=
        sum_Ioc_succ_top (Nat.zero_le k) _
      have hM : M (k+1) = M k + moebius (k+1) := sum_Ioc_succ_top (Nat.zero_le k) _
      rw [hs, hM, Nat.cast_add, Nat.cast_one]
      linarith only [ih, step]
  have hg : g N = 0 := by simp [g, div_self (show (N : ℝ) ≠ 0 by positivity)]
  have hi := inv N hb
  rw [hg, mul_zero] at hi
  change _ ≤ R N
  linarith only [hi]

lemma triangle_expand (q r x : ℝ) (h : x = q + r) :
    q * (q+1) = x^2 + x*(1-2*r) - r*(1-r) := by
  rw [h]
  ring

lemma expand_sum (N : ℕ) :
    2 * ((∑ d ∈ Ioc 0 N, moebius d *
      (((N / d + 1) * (N / d) / 2 : ℕ) : ℤ) : ℤ) : ℝ) =
    (N : ℝ)^2 * (∑ d ∈ Ioc 0 N, (moebius d : ℝ) / (d : ℝ)^2) +
    N * (∑ d ∈ Ioc 0 N, (moebius d : ℝ) / d * (1 - 2 * Int.fract ((N : ℝ)/d))) -
    ∑ d ∈ Ioc 0 N, (moebius d : ℝ) *
      (Int.fract ((N : ℝ)/d) * (1 - Int.fract ((N : ℝ)/d))) := by
  rw [Int.cast_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  have hdiv : 2 ∣ (N/d+1)*(N/d) := by
    rw [mul_comm]
    exact even_iff_two_dvd.mp (Nat.even_mul_succ_self _)
  have he : (N : ℝ)/d = ((N/d : ℕ) : ℝ) + Int.fract ((N : ℝ)/d) := by
    have h := Int.floor_add_fract ((N : ℝ)/d)
    rw [Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv, Int.cast_natCast] at h
    exact h.symm
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero hdiv, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linear_combination (moebius d : ℝ) * triangle_expand _ _ _ he

lemma endpoint_gap (n N : ℕ) (hN : 0 < N) (h : N = (F n).toNat - 1) :
    let x := Real.sqrt (Real.pi ^ 2 * 10 ^ n / 3)
    (N : ℝ)^2 * (6 / Real.pi^2) + N * (12 / Real.pi^2 * (1 + Int.fract x)) <
      2 * (10 : ℝ)^n := by
  intro x
  have hf : (N : ℝ) + 1 = F n := by exact_mod_cast (show (N : ℤ) + 1 = F n by omega)
  rw [floor_formula] at hf
  have hx : x = N + (1 + Int.fract x) := by linarith [Int.floor_add_fract x]
  have hs : ((N : ℝ) + (1 + Int.fract x))^2 = Real.pi ^ 2 * 10 ^ n / 3 := by
    rw [← hx]
    exact Real.sq_sqrt (by positivity)
  have hp := Real.pi_pos
  field_simp
  nlinarith only [hs, sq_pos_of_pos (show 0 < 1 + Int.fract x by
    linarith [Int.fract_nonneg x])]

lemma error_budget (n : ℝ) (hn : 0 < n) :
    let ε := 3 / (2 * n^2)
    3*ε + (1/(4*n) + ε/4 + ε*n) ≤ 7/(4*n) + 39/(8*n^2) := by
  dsimp only
  apply le_of_eq
  field_simp
  ring

theorem main : H1 → H2 → OMA.R_oeis_a343802_R1.H1 := by
  intro mertens saw n
  dsimp only
  by_cases hn : n ≤ 5
  · rw [← R_oeis_a343802_R1.summatory_totient]
    exact_mod_cast small_endpoint n hn
  have hn6 : 6 ≤ n := by omega
  have hn0 : 0 < n := by omega
  let N := (F n).toNat - 1
  by_cases hz : N = 0
  · rw [show (F n).toNat - 1 = 0 from hz]
    simp
  have hN := Nat.pos_of_ne_zero hz
  let ε := 3 / (2 * (n : ℝ)^2)
  have he : 0 ≤ ε := by unfold ε; positivity
  have hm := mertens n hn6
  have hq := quadratic_bound N hN ε he
    (fun k hk => hm k ((Nat.div_le_self N n).trans hk))
  have hr := correction_bound N n hN hn0 ε he hm
  have hs := saw n hn6
  have hb := error_budget n (by positivity)
  have hg := endpoint_gap n N hN rfl
  have hq' := mul_le_mul_of_nonneg_left hq (sq_nonneg (N : ℝ))
  rw [mul_add, show (N : ℝ)^2 * (3*ε/N) = N * (3*ε) by field_simp] at hq'
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) N)
  have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) N)
  suffices twice : 2 * ((∑ d ∈ Ioc 0 N, moebius d *
      (((N / d + 1) * (N / d) / 2 : ℕ) : ℤ) : ℤ) : ℝ) < 2 * (10 : ℝ)^n by
    exact_mod_cast (lt_of_mul_lt_mul_left twice (by norm_num))
  rw [expand_sum]
  apply lt_of_le_of_lt _ hg
  dsimp only [N, ε] at hq' hr hs' hb' ⊢
  linarith only [hq', hr, hs', hb']

end OMA.R_oeis_a343802_R1_H1_R1
