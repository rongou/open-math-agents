import OMAReductions.R_oeis_a349459_R2

/-!
For every n ≥ 4 we construct a good prime strictly below n(n−1).
This covers any competitor at least n(n−1), in particular the squares in R2.H1.

The earlier, stronger-than-needed solution of R1.H1 by AlexZander-666
(merged PR #186452) already implies the requested step. The new bound
uses the parity of the extremal pair, a smaller argument for the prime
interval theorem and new finite certificates.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/53bf711a4b57effd9b55e65033a669350c8a3fb5/proofs/oeis-a349459.R1.H1.lean#L12-L835 (via LTS Wiki)
-- AlexZander-666, merged PR #186452, Apache-2.0. The interval proof through
-- tail_prime and the Pratt verifier below are reused from this source.
-- Its divisor sum and factorial estimates are from the merged proofs
-- Erdos399.erdos_399.variants.sum_two_squares.R1.H2 and oeis-a102237.R1.H2.
namespace A349459Square

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction
lemma oma_cnt_mul (P : ℕ → Prop) [DecidablePred P] (N d : ℕ) (hd : 0 < d) :
    ((range (N+1)).filter (fun k => P k ∧ d ∣ k)).card
      = ((range (N/d+1)).filter (fun t => P (d*t))).card := by
  symm
  apply Finset.card_bij (fun t _ => d*t)
  · intro t ht
    simp only [mem_filter, mem_range] at ht ⊢
    have h1 : t ≤ N/d := by omega
    have h2 := (Nat.le_div_iff_mul_le hd).mp h1
    refine ⟨?_, ht.2, dvd_mul_right d t⟩
    rw [mul_comm]; omega
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨hk1, hP, t, rfl⟩ := hk
    refine ⟨t, ?_, rfl⟩
    simp only [mem_filter, mem_range]
    have : t ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
    exact ⟨by omega, hP⟩

lemma oma_sum_log (N : ℕ) (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ N) :
    ∑ k ∈ S, Real.log k = ∑ d ∈ Icc 1 N, Λ d * ((S.filter (fun k => d ∣ k)).card : ℝ) := by
  have h1 : ∀ k ∈ S, Real.log k = ∑ d ∈ Icc 1 N, if d ∣ k then Λ d else 0 := by
    intro k hk
    obtain ⟨hk1, hkN⟩ := hS k hk
    rw [← vonMangoldt_sum, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hkN⟩, hd⟩
    · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith


private def apSet (m a N : ℕ) := (range (N+1)).filter (fun k ↦ k % m = a)
private noncomputable def apLog (m a h : ℕ) : ℝ :=
  ∑ i ∈ range h, Real.log (m * i + a : ℕ)

private theorem ap_sum (m a h : ℕ) (ha : 0 < a) (ham : a < m) :
    ∑ k ∈ apSet m a (m * h), Real.log (k : ℝ) = apLog m a h := by
  unfold apLog
  symm
  apply sum_nbij' (fun i ↦ m*i+a) (fun k ↦ k/m)
  · intro i hi
    simp only [mem_range] at hi
    have h := Nat.mul_le_mul_left m (show i+1 ≤ h by omega)
    simp only [apSet, mem_filter, mem_range]
    rw [Nat.mul_add] at h
    simp [Nat.add_mod, Nat.mod_eq_of_lt ham]
    omega
  · intro k hk
    simp only [apSet, mem_filter, mem_range] at hk
    have eqn := Nat.mod_add_div k m
    apply mem_range.mpr
    by_contra! hn
    have := Nat.mul_le_mul_left m hn
    omega
  · intro i hi
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ham, Nat.add_zero]
  · intro k hk
    simp only [apSet, mem_filter, mem_range] at hk
    have := Nat.mod_add_div k m
    omega
  · intro i hi
    rfl

private theorem ap_bounds (m a h : ℕ) (ha : 0 < a) (ham : a < m) (hh : 0 < h) :
    |apLog m a h - (h * Real.log (m * h : ℕ) - h)| ≤
      2 * Real.log (m * h : ℕ) + 1 := by
  have hm : 0 < m := by omega
  have up (i : ℕ) : Real.log (m * i + a : ℕ) ≤ Real.log m + Real.log (i+1 : ℕ) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (by rw [Nat.mul_add, Nat.mul_one]; omega : m*i+a ≤ m*(i+1))
  have low (i : ℕ) : Real.log m + Real.log (i+1 : ℕ) ≤ Real.log (m * (i+1) + a : ℕ) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_add_right (m*(i+1)) a
  have fac (j : ℕ) : ∑ i ∈ range j, Real.log (i+1 : ℕ) = T j := by
    induction j with
    | zero => simp [T]
    | succ j ih =>
      rw [sum_range_succ, ih]
      simp only [T, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      rw [Real.log_mul (by positivity) (by positivity), add_comm]
  have upsum := Finset.sum_le_sum (s := range h) (fun i _ ↦ up i)
  have losum := Finset.sum_le_sum (s := range (h-1)) (fun i _ ↦ low i)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, fac] at upsum losum
  have split : apLog m a h = Real.log a + ∑ i ∈ range (h-1), Real.log (m*(i+1)+a : ℕ) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    simp [apLog, sum_range_succ', add_comm]
  change apLog m a h ≤ _ at upsum
  have tf : T h = T (h-1) + Real.log h := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    simp only [T, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [Real.log_mul (by positivity) (by positivity), add_comm]
  have hu := T_le h hh
  have hl := T_ge h
  unfold g at hu hl
  have b := Real.log_natCast_nonneg m
  have b' := Real.log_natCast_nonneg h
  have a' := Real.log_natCast_nonneg a
  rw [abs_le, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  rw [Nat.cast_sub hh, Nat.cast_one, sub_mul] at losum
  constructor <;> nlinarith

private def cnt (m a r y : ℕ) : ℕ := ((range (y+1)).filter (fun k ↦ (r*k)%m = a)).card

private theorem ap_count (m a N d : ℕ) (hd : 0 < d) :
    ((apSet m a N).filter (fun k ↦ d ∣ k)).card = cnt m a (d%m) (N/d) := by
  unfold apSet cnt
  rw [filter_filter, oma_cnt_mul _ _ _ hd]
  congr 1
  apply filter_congr
  intro k hk
  rw [Nat.mod_mul_mod]

private theorem ap_decomp (m a h X : ℕ) (ha : 0 < a) (ham : a < m) (hu : m*h ≤ X) :
    apLog m a h = ∑ d ∈ Icc 1 X, Λ d * (cnt m a (d%m) (m*h/d) : ℝ) := by
  rw [← ap_sum m a h ha ham, oma_sum_log X]
  · apply sum_congr rfl
    intro d hd
    rw [ap_count _ _ _ _ (mem_Icc.mp hd).1]
  · intro k hk
    simp only [apSet, mem_filter, mem_range] at hk
    constructor
    · by_contra! e
      have : k = 0 := by omega
      simp_all
    · omega

private theorem cnt_add_period (m a r y k : ℕ) :
    cnt m a r (m*k+y) =
    k * Nat.count (fun v ↦ (r*v)%m = a) m + cnt m a r y := by
  let P := fun v ↦ (r*v)%m = a
  have per (v : ℕ) : P (m+v) = P v := by
    simp [P, Nat.mul_add, Nat.mul_comm r m]
  unfold cnt
  simp only [← Nat.count_eq_card_filter_range]
  change Nat.count P (m*k+y+1) = k * Nat.count P m + Nat.count P (y+1)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show m*k+m+y+1 = m+(m*k+y+1) by omega, Nat.count_add]
    simp only [per, ih, Nat.succ_mul]
    omega

private structure Term where
  s : ℕ
  a : ℕ
  c : ℤ
  deriving DecidableEq

private def isum (w : List Term) (f : Term → ℤ) := (w.map (fun t ↦ t.c * f t)).sum
private noncomputable def rsum (w : List Term) (f : Term → ℝ) :=
  (w.map (fun t ↦ (t.c : ℝ) * f t)).sum

private def weight (m : ℕ) (w : List Term) (r y : ℕ) : ℤ :=
  isum w (fun t ↦ cnt m t.a r (y/t.s))
private def drift (m T : ℕ) (w : List Term) (r : ℕ) : ℤ :=
  isum w (fun t ↦ (T/t.s : ℕ) * Nat.count (fun v ↦ (r*v)%m = t.a) m)

private theorem wt_period {m T : ℕ} {w : List Term}
    (valid : ∀ t ∈ w, 0 < t.s ∧ t.s ∣ T) (r k y : ℕ) :
    weight m w r (m*T*k + y) = k * drift m T w r + weight m w r y := by
  induction w with
  | nil => simp [weight, drift, isum]
  | cons t w ih =>
    obtain ⟨pos, dvd⟩ := valid t (by simp)
    have mult := Nat.div_mul_cancel dvd
    have div : (m*T*k+y)/t.s = m*((T/t.s)*k)+y/t.s := by
      rw [show m*T*k = (m*((T/t.s)*k))*t.s by rw [show m*((T/t.s)*k)*t.s =
        m*((T/t.s)*t.s)*k by ring, mult], Nat.mul_comm _ t.s, Nat.mul_add_div pos]
    have step := cnt_add_period m t.a r (y/t.s) ((T/t.s)*k)
    have ihw := ih (fun u hu ↦ valid u (by simp [hu]))
    simp only [weight, drift, isum, List.map_cons, List.sum_cons] at ihw ⊢
    rw [div, step, ihw]
    push_cast
    ring

private theorem ap_weight_sum {m T x : ℕ} {w : List Term}
    (valid : ∀ t ∈ w, 0 < t.s ∧ t.s ∣ T ∧ 0 < t.a ∧ t.a < m) :
    rsum w (fun t ↦ apLog m t.a (T/t.s*x)) =
    ∑ d ∈ Icc 1 (m*T*x), Λ d * (weight m w (d%m) (m*T*x/d) : ℝ) := by
  induction w with
  | nil => simp [rsum, weight, isum]
  | cons t w ih =>
    obtain ⟨hs,hd,ha,ham⟩ := valid t (by simp)
    have ihw := ih (fun u hu ↦ valid u (by simp [hu]))
    have mult := Nat.div_mul_cancel hd
    have eqn : m*T*x = (m*(T/t.s*x))*t.s := by
      rw [show m*(T/t.s*x)*t.s = m*(T/t.s*t.s)*x by ring, mult]
    have le : m*(T/t.s*x) ≤ m*T*x := by
      rw [eqn]
      exact Nat.le_mul_of_pos_right _ hs
    have hlog := ap_decomp m t.a (T/t.s*x) (m*T*x) ha ham le
    have hdv (d : ℕ) : m*(T/t.s*x)/d = (m*T*x/d)/t.s := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm d t.s, ← Nat.div_div_eq_div_mul, eqn,
        Nat.mul_div_cancel _ hs]
    simp_rw [hdv] at hlog
    change (t.c : ℝ) * apLog m t.a (T/t.s*x) + rsum w _ = _
    rw [hlog, ihw, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    simp [weight, isum, mul_add]
    ring

private theorem rsum_error (w : List Term) (f g : Term → ℝ) (E : ℝ)
    (h : ∀ t ∈ w, |f t - g t| ≤ E) :
    |rsum w f - rsum w g| ≤ ((w.map (fun t ↦ t.c.natAbs)).sum : ℕ) * E := by
  induction w with
  | nil => simp [rsum]
  | cons t w ih =>
    have hb := mul_le_mul_of_nonneg_left (h t (by simp)) (abs_nonneg (t.c : ℝ))
    have hi := ih (fun u hu ↦ h u (by simp [hu]))
    change |(t.c : ℝ)*f t + rsum w f - ((t.c : ℝ)*g t + rsum w g)| ≤ _
    rw [show (t.c : ℝ)*f t + rsum w f - ((t.c : ℝ)*g t + rsum w g) =
      (t.c : ℝ)*(f t-g t) + (rsum w f-rsum w g) by ring]
    apply (abs_add_le ..).trans
    simp only [abs_mul, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    have ab : (t.c.natAbs : ℝ) = |(t.c : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [ab]
    exact add_le_add hb hi

private theorem rsum_main {m T x : ℕ} {w : List Term} (hm : 0 < m) (hx : 0 < x)
    (valid : ∀ t ∈ w, 0 < T/t.s) :
    rsum w (fun t ↦ (T/t.s*x : ℕ) * Real.log (m*(T/t.s*x) : ℕ) - (T/t.s*x : ℕ)) =
    (x : ℝ) * (Real.log (m*x : ℕ) - 1) * (isum w (fun t ↦ (T/t.s : ℕ)) : ℝ) +
    (x : ℝ) * rsum w (fun t ↦ (T/t.s : ℕ) * Real.log (T/t.s : ℕ)) := by
  induction w with
  | nil => simp [isum, rsum]
  | cons t w ih =>
    have hp := valid t (by simp)
    have ihw := ih (fun u hu ↦ valid u (by simp [hu]))
    change (t.c : ℝ)*_ + rsum w _ = _
    rw [ihw]
    dsimp only
    rw [show m*(T/t.s*x) = m*x*(T/t.s) by ring, Nat.cast_mul (m*x),
      Real.log_mul (by positivity) (by positivity)]
    simp only [isum, rsum, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      Nat.cast_mul, Int.cast_natCast]
    ring

private def fastCount (a r y : ℕ) : ℕ :=
  if r % 3 = 0 then 0 else (y + (9 - (a * r^5) % 9))/9

private theorem cnt_fast {a r : ℕ} (ha : a < 9) (unit : a % 3 ≠ 0) (hr : r < 9) (y : ℕ) :
    cnt 9 a r y = fastCount a r y := by
  have table : ∀ i j k : Fin 9, i.val % 3 ≠ 0 →
      Nat.count (fun v ↦ (j.val*v)%9 = i.val) 9 = (if j.val % 3 = 0 then 0 else 1) ∧
      cnt 9 i.val j.val k.val = fastCount i.val j.val k.val := by decide +kernel
  obtain ⟨h1,h2⟩ := table ⟨a,ha⟩ ⟨r,hr⟩ ⟨y%9, by omega⟩ unit
  change Nat.count (fun v ↦ (r*v)%9 = a) 9 = _ at h1
  change cnt 9 a r (y%9) = fastCount a r (y%9) at h2
  have e := cnt_add_period 9 a r (y%9) (y/9)
  rw [Nat.div_add_mod, h1, h2] at e
  unfold fastCount at *
  split_ifs at * <;> simp_all; omega

private def fastWeight (w : List Term) (r y : ℕ) : ℤ :=
  isum w (fun t ↦ fastCount t.a r (y/t.s))

private theorem weight_fast {w : List Term} (h : ∀ t ∈ w, t.a < 9 ∧ t.a % 3 ≠ 0)
    {r : ℕ} (hr : r < 9) (y : ℕ) : weight 9 w r y = fastWeight w r y := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨ha,hu⟩ := h t (by simp)
    have ihw := ih (fun u hu ↦ h u (by simp [hu]))
    simp only [weight, fastWeight, isum, List.map_cons, List.sum_cons] at ihw ⊢
    rw [cnt_fast ha hu hr, ihw]

-- Each triple (s,a,c) adds c times the sum of log integers congruent to a
-- modulo 9 up to N/s, where N = 3240*x. Their log-N terms cancel.
-- After expanding log integers into von Mangoldt sums, the coefficient
-- of Λ(d) depends on d modulo 9 and on the quotient N/d modulo 3240.
private def ws : List Term := [
  ⟨2, 2, 306453⟩,
  ⟨2, 5, 306453⟩,
  ⟨3, 2, -306453⟩,
  ⟨3, 5, -306453⟩,
  ⟨4, 1, -306453⟩,
  ⟨4, 7, -306453⟩,
  ⟨6, 1, 306453⟩,
  ⟨6, 7, 306453⟩,
  ⟨9, 4, -66353⟩,
  ⟨10, 1, -306453⟩,
  ⟨10, 2, -159458⟩,
  ⟨10, 4, -240100⟩,
  ⟨12, 2, -146994⟩,
  ⟨12, 8, -306453⟩,
  ⟨15, 1, 101670⟩,
  ⟨15, 4, 306453⟩,
  ⟨18, 1, -4807⟩,
  ⟨18, 2, 66353⟩,
  ⟨20, 1, 62596⟩,
  ⟨20, 2, 240100⟩,
  ⟨20, 5, 188562⟩,
  ⟨20, 7, -306453⟩,
  ⟨24, 1, 146994⟩,
  ⟨24, 2, 115345⟩,
  ⟨24, 4, 306453⟩,
  ⟨24, 5, -188562⟩,
  ⟨30, 2, -204783⟩,
  ⟨30, 4, -306453⟩,
  ⟨30, 5, -101670⟩,
  ⟨36, 1, -140748⟩,
  ⟨36, 2, -217015⟩,
  ⟨36, 5, -301646⟩,
  ⟨40, 1, -789⟩,
  ⟨40, 2, -9918⟩,
  ⟨40, 4, -53067⟩,
  ⟨40, 5, 287971⟩,
  ⟨40, 7, 117891⟩,
  ⟨40, 8, 313545⟩,
  ⟨45, 1, -280261⟩,
  ⟨45, 2, 9918⟩,
  ⟨45, 4, -253386⟩,
  ⟨45, 5, 115345⟩,
  ⟨45, 8, 186505⟩,
  ⟨60, 1, -101670⟩,
  ⟨60, 2, 257851⟩,
  ⟨60, 4, 246123⟩,
  ⟨60, 5, -160247⟩,
  ⟨60, 7, -46878⟩,
  ⟨60, 8, -193597⟩,
  ⟨72, 1, 226933⟩,
  ⟨72, 4, 110799⟩,
  ⟨72, 5, -5458⟩,
  ⟨72, 7, 306453⟩,
  ⟨90, 1, -9918⟩,
  ⟨90, 2, 258193⟩,
  ⟨90, 4, -345736⟩,
  ⟨90, 5, 472158⟩,
  ⟨90, 7, -71013⟩,
  ⟨90, 8, -77820⟩,
  ⟨120, 1, 274414⟩,
  ⟨120, 2, -149260⟩,
  ⟨120, 4, 78252⟩,
  ⟨120, 5, 149540⟩,
  ⟨120, 7, 160247⟩,
  ⟨120, 8, 6807⟩,
  ⟨180, 1, 915169⟩,
  ⟨180, 2, 1035882⟩,
  ⟨180, 4, 905075⟩,
  ⟨180, 5, 712381⟩,
  ⟨180, 7, 583997⟩,
  ⟨180, 8, 936487⟩,
  ⟨360, 1, -293254⟩,
  ⟨360, 2, -636556⟩,
  ⟨360, 4, -323962⟩,
  ⟨360, 5, -868685⟩,
  ⟨360, 7, 43221⟩,
  ⟨360, 8, -711098⟩]
private theorem ws_valid : ∀ t ∈ ws, 0 < t.s ∧ t.s ∣ 360 ∧ 0 < t.a ∧ t.a < 9 := by decide +kernel
private theorem ws_units : ∀ t ∈ ws, t.a < 9 ∧ t.a % 3 ≠ 0 := by decide +kernel

private theorem ws_zero : isum ws (fun t ↦ (360/t.s : ℕ)) = 0 := by decide +kernel
private theorem ws_abs : (ws.map (fun t ↦ t.c.natAbs)).sum ≤ 20300000 := by decide +kernel
private theorem log_1 : Real.log (1 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 := by
  simp
private theorem log_2 : Real.log (2 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 := by
  simp
private theorem log_3 : Real.log (3 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 := by
  simp
private theorem log_4 : Real.log (4 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 := by
  conv_lhs => rw [show (4 : ℝ) = 2^2*3^0*5^0 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_5 : Real.log (5 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 := by
  simp
private theorem log_6 : Real.log (6 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 := by
  conv_lhs => rw [show (6 : ℝ) = 2^1*3^1*5^0 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_8 : Real.log (8 : ℝ) = 3 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 := by
  conv_lhs => rw [show (8 : ℝ) = 2^3*3^0*5^0 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_9 : Real.log (9 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 := by
  conv_lhs => rw [show (9 : ℝ) = 2^0*3^2*5^0 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_10 : Real.log (10 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 := by
  conv_lhs => rw [show (10 : ℝ) = 2^1*3^0*5^1 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_12 : Real.log (12 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 := by
  conv_lhs => rw [show (12 : ℝ) = 2^2*3^1*5^0 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_15 : Real.log (15 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 := by
  conv_lhs => rw [show (15 : ℝ) = 2^0*3^1*5^1 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_18 : Real.log (18 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 := by
  conv_lhs => rw [show (18 : ℝ) = 2^1*3^2*5^0 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_20 : Real.log (20 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 := by
  conv_lhs => rw [show (20 : ℝ) = 2^2*3^0*5^1 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_24 : Real.log (24 : ℝ) = 3 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 := by
  conv_lhs => rw [show (24 : ℝ) = 2^3*3^1*5^0 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_30 : Real.log (30 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 := by
  conv_lhs => rw [show (30 : ℝ) = 2^1*3^1*5^1 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_36 : Real.log (36 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 := by
  conv_lhs => rw [show (36 : ℝ) = 2^2*3^2*5^0 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_40 : Real.log (40 : ℝ) = 3 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 := by
  conv_lhs => rw [show (40 : ℝ) = 2^3*3^0*5^1 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_60 : Real.log (60 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 := by
  conv_lhs => rw [show (60 : ℝ) = 2^2*3^1*5^1 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_90 : Real.log (90 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 := by
  conv_lhs => rw [show (90 : ℝ) = 2^1*3^2*5^1 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_120 : Real.log (120 : ℝ) = 3 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 := by
  conv_lhs => rw [show (120 : ℝ) = 2^3*3^1*5^1 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem log_180 : Real.log (180 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 := by
  conv_lhs => rw [show (180 : ℝ) = 2^2*3^2*5^1 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring

private theorem ws_main : (8290 : ℝ)*3240 ≤
    rsum ws (fun t ↦ (360/t.s : ℕ) * Real.log (360/t.s : ℕ)) := by
  simp only [ws, rsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num1
  rw [log_180, log_120, log_90, log_60, log_40, log_36, log_30, log_24, log_20, log_18, log_15, log_12, log_10, log_9, log_8, log_6, log_4]
  ring_nf
  simp only [Real.log_one, zero_mul]
  linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private theorem analytic_lower (x : ℕ) (hx : 0 < x) :
    8290 * (3240*x : ℕ) - 20300000 * (2 * Real.log (3240*x : ℕ) + 1) ≤
    rsum ws (fun t ↦ apLog 9 t.a (360/t.s*x)) := by
  have vpos (t) (ht : t ∈ ws) : 0 < 360/t.s := by
    have v := ws_valid t ht
    exact Nat.div_pos (Nat.le_of_dvd (by decide) v.2.1) v.1
  have err := rsum_error ws (fun t ↦ apLog 9 t.a (360/t.s*x))
    (fun t ↦ (360/t.s*x : ℕ) * Real.log (9*(360/t.s*x) : ℕ) - (360/t.s*x : ℕ))
    (2 * Real.log (3240*x : ℕ) + 1) (by
      intro t ht
      have v := ws_valid t ht
      apply (ap_bounds _ _ _ v.2.2.1 v.2.2.2 (Nat.mul_pos (vpos t ht) hx)).trans
      have h := Nat.mul_le_mul_right x (Nat.div_le_self 360 t.s)
      have hlog := Real.log_le_log (by have := Nat.mul_pos (vpos t ht) hx; positivity :
          (0 : ℝ) < (9*(360/t.s*x) : ℕ))
        (by exact_mod_cast (by nlinarith : 9*(360/t.s*x) ≤ 3240*x) :
          ((9*(360/t.s*x) : ℕ) : ℝ) ≤ (3240*x : ℕ))
      linarith)
  rw [rsum_main (by decide) hx vpos, ws_zero] at err
  simp only [Int.cast_zero, mul_zero, zero_add] at err
  have hf := (abs_le.mp err).1
  have cf := mul_le_mul_of_nonneg_right (by exact_mod_cast ws_abs :
      (((ws.map (fun t ↦ t.c.natAbs)).sum : ℕ) : ℝ) ≤ 20300000)
    (show 0 ≤ 2 * Real.log (3240*x : ℕ) + 1 by have := Real.log_natCast_nonneg (3240*x); linarith)
  have main := mul_le_mul_of_nonneg_left ws_main (Nat.cast_nonneg (α := ℝ) x)
  push_cast at hf cf ⊢
  linarith

private def quota (r y : ℕ) : ℤ :=
  if 180 ≤ y then 1000100 else if y = 2 ∧ (r = 2 ∨ r = 5) then 310000 else 3


private theorem fastCount_mono (a r : ℕ) : Monotone (fastCount a r) := by
  intro i j hij
  unfold fastCount
  split_ifs
  · rfl
  omega

private def capSum (w : List Term) (r lo hi : ℕ) : ℤ :=
  isum w (fun t ↦ fastCount t.a r ((if t.c < 0 then lo else hi)/t.s))

private theorem capSum_leq (w : List Term) (r : ℕ) {lo y hi : ℕ} (hl : lo ≤ y) (hh : y ≤ hi) :
    fastWeight w r y ≤ capSum w r lo hi := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change t.c * _ + fastWeight w r y ≤ t.c * _ + capSum w r lo hi
    apply add_le_add _ ih
    dsimp only
    split_ifs with hc
    · apply mul_le_mul_of_nonpos_left _ hc.le
      exact_mod_cast fastCount_mono t.a r (Nat.div_le_div_right hl)
    · apply mul_le_mul_of_nonneg_left _ (by omega)
      exact_mod_cast fastCount_mono t.a r (Nat.div_le_div_right hh)

-- On each certified interval of quotients the sign of each coefficient
-- selects the endpoint giving the larger contribution. This checks a
-- common upper bound for every integer quotient inside the interval.
private def bandQuota (r lo hi : ℕ) : ℤ :=
  if 180 ≤ lo then 1000100 else
    if lo = 2 ∧ hi = 2 ∧ (r = 2 ∨ r = 5) then 310000 else 3

private def checkBands (stop r lo : ℕ) : List ℕ → Bool
  | [] => decide (stop ≤ lo)
  | hi :: rest =>
    decide (capSum ws r lo hi ≤ bandQuota r lo hi) && checkBands stop r (hi+1) rest

private theorem bands_sound {stop r y lo : ℕ} {bounds : List ℕ} (ok : checkBands stop r lo bounds = true)
    (low : lo ≤ y) (high : y < stop) : fastWeight ws r y ≤ quota r y := by
  induction bounds generalizing lo with
  | nil =>
    simp only [checkBands, decide_eq_true_eq] at ok
    omega
  | cons hi rest ih =>
    simp only [checkBands, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : y ≤ hi
    · apply ((capSum_leq ws r low h).trans ok.1).trans
      unfold bandQuota quota
      split_ifs <;> omega
    · exact ih ok.2 (by omega)

private def ends_0_0 : List ℕ := [1,2,179,3239]

private def ends_1_0 : List ℕ := [1,2,3,5,9,14,21,23,27,35,39,45,59,63,71,75,81,89,95,99,111,113,117,119,129,135,149,171,179,199,219,237,243,257,275,279,284,291,309,311,319,329,345,351,359,363,365,369,381,383,387,399,419,437,453,459,471,479,491,503,525,531,549,561,579,599,615,635,651,669,687,711]

private def ends_1_72 : List ℕ := [719,734,743,759,765,777,783,795,801,815,819,831,849,867,891,905,921,923,927,939,959,975,981,989,999,1011,1029,1035,1047,1071,1101,1121,1143,1161,1175,1193,1215,1245,1259,1274,1283,1299,1317,1319,1323,1335,1353,1355,1359,1364,1367,1371,1389,1391,1399,1409,1425,1439,1445,1459,1463,1467,1479,1499,1521,1539,1557,1574,1587,1607,1625,1641]

private def ends_1_144 : List ℕ := [1659,1679,1709,1731,1755,1785,1799,1823,1845,1863,1893,1899,1919,1935,1965,1979,1991,2003,2015,2037,2039,2057,2069,2079,2091,2109,2115,2127,2151,2181,2201,2223,2253,2259,2279,2307,2339,2359,2379,2397,2403,2417,2435,2439,2444,2447,2451,2465,2471,2479,2489,2511,2519,2523,2525,2529,2541,2543,2547,2559,2579,2597,2613,2619,2631,2649,2655,2667,2687,2705,2719,2739]

private def ends_1_216 : List ℕ := [2759,2775,2795,2813,2835,2853,2879,2901,2907,2921,2939,2955,2975,2979,2997,3015,3047,3065,3081,3087,3099,3119,3137,3159,3173,3194,3207,3231,3239]

private def ends_2_0 : List ℕ := [1,2,13,17,19,23,29,31,37,44,47,49,55,59,73,74,83,89,91,99,101,103,109,119,127,137,139,155,159,163,164,175,179,191,199,209,217,229,245,263,283,299,319,337,353,359,379,407,433,461,481,515,553,575,599,631,659,679,697,715,719,731,739,749,757,767,775,787,805,823,839,859]

private def ends_2_72 : List ℕ := [883,899,911,919,937,949,965,974,985,989,991,999,1001,1003,1009,1019,1027,1039,1063,1093,1109,1127,1139,1165,1183,1207,1223,1243,1259,1271,1279,1291,1309,1325,1343,1363,1379,1397,1405,1417,1433,1439,1459,1487,1513,1541,1561,1597,1631,1651,1679,1719,1741,1759,1783,1799,1813,1829,1837,1849,1867,1891,1919,1957,1979,1993,2011,2035,2053,2071,2081,2089]

private def ends_2_144 : List ℕ := [2101,2119,2143,2179,2204,2219,2249,2269,2297,2317,2335,2351,2359,2369,2377,2389,2399,2413,2423,2431,2439,2443,2449,2459,2477,2479,2495,2504,2519,2533,2551,2575,2594,2621,2641,2675,2713,2737,2759,2799,2827,2845,2864,2891,2909,2927,2945,2965,2999,3025,3053,3071,3091,3109,3127,3145,3151,3159,3163,3169,3179,3199,3223,3239]

private def ends_3_0 : List ℕ := [1,2,179,3239]

private def ends_4_0 : List ℕ := [1,2,9,14,15,23,27,33,41,45,51,63,71,79,87,89,99,117,119,123,135,149,159,171,179,195,213,239,261,285,303,321,347,359,374,387,405,419,439,455,473,494,503,519,537,554,563,581,599,621,657,679,711,725,753,783,819,843,879,899,914,933,951,963,983,999,1035,1059,1089,1103,1125,1151]

private def ends_4_72 : List ℕ := [1179,1215,1239,1259,1283,1311,1329,1359,1383,1399,1419,1437,1445,1449,1454,1455,1467,1473,1481,1491,1499,1509,1527,1535,1545,1557,1563,1581,1589,1599,1611,1629,1634,1635,1643,1653,1665,1679,1697,1715,1743,1769,1791,1799,1823,1851,1877,1904,1923,1959,1979,1989,1995,2013,2031,2039,2049,2067,2079,2103,2121,2133,2147,2174,2183,2201,2223,2239,2259,2283,2309,2327]

private def ends_4_144 : List ℕ := [2339,2345,2349,2355,2367,2385,2391,2399,2409,2421,2439,2453,2463,2475,2493,2499,2511,2519,2525,2529,2534,2535,2547,2553,2561,2571,2583,2601,2615,2633,2643,2663,2679,2691,2709,2715,2727,2745,2759,2781,2805,2839,2859,2879,2913,2943,2979,3003,3033,3047,3065,3074,3087,3101,3119,3129,3147,3159,3183,3201,3213,3227,3239]

private def ends_5_0 : List ℕ := [1,2,7,11,19,25,29,37,39,43,47,55,61,65,73,79,83,89,91,97,109,119,133,143,151,164,179,191,205,223,239,253,254,259,263,271,277,279,281,289,295,299,313,325,331,343,353,359,367,379,389,399,403,407,415,421,434,439,443,451,457,461,475,493,515,547,569,599,623,649,667,703]

private def ends_5_72 : List ℕ := [719,743,775,794,817,839,875,899,919,937,947,973,983,999,1007,1015,1037,1055,1081,1099,1119,1141,1159,1171,1199,1231,1259,1267,1271,1279,1285,1297,1299,1307,1319,1333,1339,1351,1359,1367,1375,1387,1411,1433,1439,1459,1477,1483,1487,1501,1519,1529,1541,1559,1585,1604,1639,1663,1693,1709,1729,1747,1783,1807,1823,1847,1865,1879,1897,1909,1919,1945]

private def ends_5_144 : List ℕ := [1955,1973,1979,1987,1999,2009,2017,2023,2027,2041,2059,2069,2077,2079,2081,2087,2089,2095,2107,2117,2135,2149,2171,2185,2199,2215,2225,2239,2251,2275,2293,2311,2339,2351,2359,2377,2379,2387,2399,2413,2414,2419,2431,2437,2439,2441,2449,2455,2459,2473,2491,2503,2519,2527,2539,2549,2559,2563,2567,2575,2581,2593,2594,2599,2603,2611,2617,2621,2635,2657,2683,2711]

private def ends_5_216 : List ℕ := [2735,2755,2779,2789,2799,2819,2845,2869,2881,2891,2905,2923,2935,2951,2959,2977,2989,2999,3031,3053,3067,3079,3089,3103,3115,3133,3139,3151,3161,3175,3193,3211,3224,3239]

private def ends_6_0 : List ℕ := [1,2,179,3239]

private def ends_7_0 : List ℕ := [1,2,3,5,15,21,23,33,39,51,59,71,77,87,104,111,113,119,123,129,131,141,143,147,159,167,177,179,183,185,195,201,213,219,231,239,249,255,267,285,293,309,329,357,374,381,383,399,411,429,437,447,455,465,467,471,479,483,491,507,509,519,527,537,543,545,555,559,563,573,579,591]

private def ends_7_72 : List ℕ := [599,615,627,645,663,681,699,719,741,761,795,825,849,879,899,915,923,939,953,969,987,995,1005,1019,1029,1034,1047,1049,1059,1083,1101,1115,1131,1157,1184,1203,1227,1247,1259,1263,1265,1275,1279,1293,1299,1311,1319,1329,1335,1347,1365,1373,1391,1419,1439,1455,1463,1479,1491,1509,1517,1527,1533,1535,1545,1551,1559,1563,1571,1587,1589,1599]

private def ends_7_144 : List ℕ := [1607,1617,1625,1639,1643,1653,1659,1671,1679,1689,1695,1707,1725,1733,1749,1761,1779,1799,1815,1839,1859,1879,1895,1919,1941,1965,1979,1995,2003,2019,2037,2055,2073,2087,2109,2127,2139,2163,2181,2199,2219,2247,2273,2307,2327,2339,2351,2359,2379,2399,2415,2435,2469,2499,2519,2541,2559,2577,2595,2607,2613,2615,2625,2631,2639,2643,2651,2663,2667,2669,2679,2697]

private def ends_7_216 : List ℕ := [2705,2719,2723,2733,2735,2739,2751,2759,2775,2787,2805,2813,2829,2841,2859,2879,2895,2919,2939,2959,2975,2993,3021,3047,3059,3075,3093,3101,3119,3135,3149,3165,3183,3201,3209,3225,3239]

private def ends_8_0 : List ℕ := [1,2,7,11,25,31,39,43,47,49,61,65,67,74,79,85,97,101,103,115,119,125,133,139,143,151,159,169,173,175,179,187,193,205,209,211,223,229,254,281,301,319,337,355,359,373,391,403,421,439,449,479,511,533,553,583,607,625,655,679,713,745,763,781,805,839,859,879,895,899,907,913]

private def ends_8_72 : List ℕ := [925,929,931,935,943,959,979,997,1019,1037,1039,1057,1073,1091,1119,1145,1165,1183,1201,1223,1239,1259,1267,1285,1289,1291,1303,1309,1334,1357,1375,1397,1411,1417,1424,1435,1439,1451,1469,1471,1479,1487,1499,1507,1519,1525,1543,1559,1579,1597,1613,1631,1663,1685,1699,1723,1741,1771,1799,1829,1847,1879,1915,1939,1964,1979,1991,2009,2011,2023,2039,2059]

private def ends_8_144 : List ℕ := [2069,2095,2113,2119,2137,2153,2171,2199,2225,2239,2263,2293,2315,2339,2351,2369,2383,2399,2425,2461,2479,2504,2519,2543,2551,2563,2581,2599,2623,2641,2659,2679,2695,2717,2743,2767,2789,2815,2839,2869,2879,2909,2929,2963,2999,3019,3039,3055,3059,3067,3073,3085,3089,3091,3103,3119,3139,3157,3175,3191,3197,3203,3217,3233,3239]

set_option maxRecDepth 4096 in
private theorem tables (r y : ℕ) (hr : r < 9) (hy : y < 3240) : fastWeight ws r y ≤ quota r y := by
  interval_cases r
  · by_cases e_0 : y < 3240
    · exact bands_sound (bounds := ends_0_0) (lo := 0) (by decide +kernel) (by omega) e_0
    omega
  · by_cases e_0 : y < 712
    · exact bands_sound (bounds := ends_1_0) (lo := 0) (by decide +kernel) (by omega) e_0
    by_cases e_72 : y < 1642
    · exact bands_sound (bounds := ends_1_72) (lo := 712) (by decide +kernel) (by omega) e_72
    by_cases e_144 : y < 2740
    · exact bands_sound (bounds := ends_1_144) (lo := 1642) (by decide +kernel) (by omega) e_144
    by_cases e_216 : y < 3240
    · exact bands_sound (bounds := ends_1_216) (lo := 2740) (by decide +kernel) (by omega) e_216
    omega
  · by_cases e_0 : y < 860
    · exact bands_sound (bounds := ends_2_0) (lo := 0) (by decide +kernel) (by omega) e_0
    by_cases e_72 : y < 2090
    · exact bands_sound (bounds := ends_2_72) (lo := 860) (by decide +kernel) (by omega) e_72
    by_cases e_144 : y < 3240
    · exact bands_sound (bounds := ends_2_144) (lo := 2090) (by decide +kernel) (by omega) e_144
    omega
  · by_cases e_0 : y < 3240
    · exact bands_sound (bounds := ends_3_0) (lo := 0) (by decide +kernel) (by omega) e_0
    omega
  · by_cases e_0 : y < 1152
    · exact bands_sound (bounds := ends_4_0) (lo := 0) (by decide +kernel) (by omega) e_0
    by_cases e_72 : y < 2328
    · exact bands_sound (bounds := ends_4_72) (lo := 1152) (by decide +kernel) (by omega) e_72
    by_cases e_144 : y < 3240
    · exact bands_sound (bounds := ends_4_144) (lo := 2328) (by decide +kernel) (by omega) e_144
    omega
  · by_cases e_0 : y < 704
    · exact bands_sound (bounds := ends_5_0) (lo := 0) (by decide +kernel) (by omega) e_0
    by_cases e_72 : y < 1946
    · exact bands_sound (bounds := ends_5_72) (lo := 704) (by decide +kernel) (by omega) e_72
    by_cases e_144 : y < 2712
    · exact bands_sound (bounds := ends_5_144) (lo := 1946) (by decide +kernel) (by omega) e_144
    by_cases e_216 : y < 3240
    · exact bands_sound (bounds := ends_5_216) (lo := 2712) (by decide +kernel) (by omega) e_216
    omega
  · by_cases e_0 : y < 3240
    · exact bands_sound (bounds := ends_6_0) (lo := 0) (by decide +kernel) (by omega) e_0
    omega
  · by_cases e_0 : y < 592
    · exact bands_sound (bounds := ends_7_0) (lo := 0) (by decide +kernel) (by omega) e_0
    by_cases e_72 : y < 1600
    · exact bands_sound (bounds := ends_7_72) (lo := 592) (by decide +kernel) (by omega) e_72
    by_cases e_144 : y < 2698
    · exact bands_sound (bounds := ends_7_144) (lo := 1600) (by decide +kernel) (by omega) e_144
    by_cases e_216 : y < 3240
    · exact bands_sound (bounds := ends_7_216) (lo := 2698) (by decide +kernel) (by omega) e_216
    omega
  · by_cases e_0 : y < 914
    · exact bands_sound (bounds := ends_8_0) (lo := 0) (by decide +kernel) (by omega) e_0
    by_cases e_72 : y < 2060
    · exact bands_sound (bounds := ends_8_72) (lo := 914) (by decide +kernel) (by omega) e_72
    by_cases e_144 : y < 3240
    · exact bands_sound (bounds := ends_8_144) (lo := 2060) (by decide +kernel) (by omega) e_144
    omega

private theorem weight_bound (tables : ∀ r y : ℕ, r < 9 → y < 3240 → fastWeight ws r y ≤ quota r y)
    {r : ℕ} (hr : r < 9) (y : ℕ) :
    weight 9 ws r y ≤ 3 + (if 180 ≤ y then 1000100 else 0) +
      (if y = 2 ∧ (r = 2 ∨ r = 5) then 310000 else 0) := by
  have z : ∀ i : Fin 9, drift 9 360 ws i.val = 0 := by decide +kernel
  have e := wt_period (T := 360) (m := 9)
    (fun t ht ↦ ⟨(ws_valid t ht).1,(ws_valid t ht).2.1⟩) r (y/3240) (y%3240)
  rw [show 9*360=3240 by decide, Nat.div_add_mod, z ⟨r,hr⟩, mul_zero, zero_add,
    weight_fast ws_units hr (y%3240)] at e
  rw [e]
  apply (tables r _ hr (by omega)).trans
  unfold quota
  by_cases hi : 3240 ≤ y
  · split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

private theorem analytic_upper {N : ℕ} (_hn : 180 ≤ N)
    (bound : ∀ d ∈ Icc 1 N, weight 9 ws (d%9) (N/d) ≤
      3 + (if 180 ≤ N/d then 1000100 else 0) +
        (if N/d = 2 ∧ (d%9 = 2 ∨ d%9 = 5) then 310000 else 0))
    (no : ∀ p : ℕ, p.Prime → N/p = 2 → p%9 = 2 ∨ p%9 = 5 → False) :
    ∑ d ∈ Icc 1 N, Λ d * (weight 9 ws (d%9) (N/d) : ℝ) ≤
      3 * Chebyshev.psi N + 1000100 * Chebyshev.psi (N/180 : ℕ) +
        310000 * (Chebyshev.psi N - Chebyshev.theta N) := by
  let A (d : ℕ) := 180 ≤ N/d
  let B (d : ℕ) := N/d = 2 ∧ (d%9 = 2 ∨ d%9 = 5)
  have le : ∑ d ∈ Icc 1 N, Λ d * (weight 9 ws (d%9) (N/d) : ℝ) ≤
      ∑ d ∈ Icc 1 N, (3 * Λ d + 1000100 * (if A d then Λ d else 0) +
        310000 * (if B d then Λ d else 0)) := by
    apply sum_le_sum
    intro d hd
    have h := bound d hd
    change _ ≤ 3 + (if A d then _ else _) + (if B d then _ else _) at h
    split_ifs at h ⊢ <;> apply le_trans (mul_le_mul_of_nonneg_left (Int.cast_le.mpr h) vonMangoldt_nonneg) <;>
      push_cast <;> ring_nf <;> rfl
  have allsum : ∑ d ∈ Icc 1 N, Λ d = Chebyshev.psi N := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    congr 1
  have sA : ∑ d ∈ Icc 1 N, (if A d then Λ d else 0) ≤ Chebyshev.psi (N/180 : ℕ) := by
    rw [← sum_filter, Chebyshev.psi, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨h,hA⟩ := mem_filter.mp hd
      obtain ⟨h1,h2⟩ := mem_Icc.mp h
      have hmul := (Nat.le_div_iff_mul_le h1).mp hA
      exact mem_Ioc.mpr ⟨h1,(Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using hmul)⟩
    · intro _ _ _; exact vonMangoldt_nonneg
  have sB : ∑ d ∈ Icc 1 N, (if B d then Λ d else 0) ≤ Chebyshev.psi N - Chebyshev.theta N := by
    rw [← sum_filter, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨h,hB⟩ := mem_filter.mp hd
      have hd := mem_Icc.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr hd, fun hp ↦ no d hp hB.1 hB.2⟩
    · intro _ _ _; exact vonMangoldt_nonneg
  simp only [sum_add_distrib, ← mul_sum, allsum] at le
  linarith

private theorem psi_linear {u : ℕ} (hu : 2^40 ≤ u) :
    Chebyshev.psi u ≤ 1.40 * u ∧ Chebyshev.psi u - Chebyshev.theta u ≤ 0.001 * u ∧
      2 * Real.log u + 1 ≤ 0.000001 * u := by
  let s := Real.sqrt u
  have su : s*s = (u : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs : (1048576 : ℝ) ≤ s := by
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast hu)
  have hlog : Real.log u = 2*Real.log s := by
    rw [← su, Real.log_mul (by linarith) (by linarith)]; ring
  have lc : Real.log 1048576 = 20*Real.log 2 := by
    rw [show (1048576 : ℝ) = 2^20 by norm_num, Real.log_pow]; norm_num
  have logb := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < s/1048576)
  rw [Real.log_div (by linarith) (by norm_num), lc] at logb
  have logs : Real.log s ≤ 0.00002*s := by linarith [Real.log_two_lt_d9]
  have slog := mul_le_mul_of_nonneg_left logs (by linarith : 0 ≤ s)
  have scalar := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ s)
  have u1 : (1 : ℝ) ≤ u := by exact_mod_cast (by omega : 1 ≤ u)
  have ub := Chebyshev.psi_le u1
  have db := Chebyshev.psi_sub_theta_le u1
  have c4 : Real.log 4 ≤ 1.39 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
  have coeff := mul_le_mul_of_nonneg_right c4 (Nat.cast_nonneg (α := ℝ) u)
  change Chebyshev.psi u ≤ Real.log 4 * u + 2*s*Real.log u at ub
  change Chebyshev.psi u - Chebyshev.theta u ≤ 2*s*Real.log u at db
  rw [hlog] at ub db ⊢
  constructor
  · nlinarith only [ub,coeff,slog,su]
  constructor
  · nlinarith only [db,slog,su, Nat.cast_nonneg (α := ℝ) u]
  · nlinarith only [logs,scalar,hs,su]

private theorem tail_prime (tables : ∀ r y : ℕ, r < 9 → y < 3240 → fastWeight ws r y ≤ quota r y)
    {x : ℕ} (hx : 2^40 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ 3240*x/q = 2 ∧ (q%9 = 2 ∨ q%9 = 5) := by
  by_contra! h
  let N := 3240*x
  have Nlarge : 2^40 ≤ N := by dsimp [N]; omega
  have upper := analytic_upper (N := N) (by omega)
    (fun d _ ↦ weight_bound tables (by omega) _) (fun p hp hq hr ↦ hr.elim (h p hp hq).1 (h p hp hq).2)
  have eqn := ap_weight_sum (m := 9) (T := 360) (x := x) ws_valid
  change _ = ∑ d ∈ Icc 1 N, Λ d * (weight 9 ws (d%9) (N/d) : ℝ) at eqn
  rw [← eqn] at upper
  have low := analytic_lower x (by omega)
  change 8290 * (N : ℝ) - 20300000 * (2 * Real.log N + 1) ≤ _ at low
  have p := psi_linear Nlarge
  have psmall := (psi_linear (u := N/180) (by dsimp [N]; omega)).1
  have div : ((N/180 : ℕ) : ℝ) * 180 ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N 180
  have pos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  linarith only [low,upper,p.1,p.2.1,p.2.2,psmall,div,pos]

-- Pratt verifier adapted from main, proofs/oeis-a036229.R1.H1.lean (Apache-2.0).
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf 64 a (p - 1) p == 1 &&
    L.all (fun qk => pmf 64 a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

theorem prime_interval {x : ℕ} (hx : 2^40 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ 3240*x/q = 2 ∧ (q%9 = 2 ∨ q%9 = 5) :=
  tail_prime tables hx

end A349459Square

namespace A349459Square
open OMA.S_oeis_a349459

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/53bf711a4b57effd9b55e65033a669350c8a3fb5/proofs/oeis-a349459.R1.H1.lean#L840-L900 (via LTS Wiki)
-- Adapted from good_nine and cover_sound by AlexZander-666. The new bound
-- changes the endpoint estimate and both inequalities in the coverage test.
-- Only (n-1,n) exceeds the new cutoff. Its value is even, unlike 3*q.
private theorem good_nine {n q : ℕ} (hq : q.Prime) (hr : q%9 = 2 ∨ q%9 = 5)
    (hn : 4 ≤ n) (large : 2*n < q) (short : 2*n*(n-2)+3 < 3*q) : IsGoodPrime n q := by
  refine ⟨hq,large,?_⟩
  intro a b ha hab hb hd
  obtain ⟨k,hk⟩ := hd
  have b2 := Nat.pow_le_pow_left hb 2
  have pos := Nat.one_le_pow 2 a ha
  have pos2 := Nat.one_le_pow 2 b (by omega)
  have eqn : a^2+b^2 = q*k+1 := by omega
  have small : k < 3 := by
    by_contra! h
    have low := Nat.mul_le_mul_left q h
    have hcut : 2*n*(n-2)+4 = (n-2)^2+n^2 := by
      generalize he : n-2 = d
      have hh : n = d+2 := by omega
      rw [hh]
      ring
    by_cases hnear : a ≤ n-2
    · have ha2 := Nat.pow_le_pow_left hnear 2
      omega
    have ea : n = a+1 := by omega
    have eb : b = a+1 := by omega
    have bound : a^2+b^2+3 = (n-2)^2+n^2+2*n := by
      generalize hd : n-2 = d
      have ha' : a = d+1 := by omega
      rw [ea, eb, ha']
      ring
    have odd := hq.eq_two_or_odd.resolve_left (by omega)
    have hk3 : k = 3 := by
      by_contra hne
      have h4 := Nat.mul_le_mul_left q (show 4 ≤ k by omega)
      omega
    rw [hk3, eb] at eqn
    have eq : a^2+(a+1)^2 = 2*(a^2+a)+1 := by ring
    omega
  have tab : ∀ i j : Fin 9, (i.val^2+j.val^2)%9 ≠ 3 ∧ (i.val^2+j.val^2)%9 ≠ 6 := by decide
  have tab' : ∀ i j : Fin 4, (i.val^2+j.val^2)%4 ≠ 3 := by decide
  have res (m : ℕ) : ((a%m)^2+(b%m)^2)%m = (q*k+1)%m := by
    rw [← eqn]
    simp only [Nat.add_mod, Nat.pow_mod a 2, Nat.pow_mod b 2, Nat.mod_mod]
  interval_cases k
  · simp at eqn
    omega
  · have h := tab ⟨a%9, by omega⟩ ⟨b%9, by omega⟩
    change ((a%9)^2+(b%9)^2)%9 ≠ 3 ∧ ((a%9)^2+(b%9)^2)%9 ≠ 6 at h
    rw [res] at h
    omega
  · have h := tab' ⟨a%4, by omega⟩ ⟨b%4, by omega⟩
    change ((a%4)^2+(b%4)^2)%4 ≠ 3 at h
    rw [res] at h
    have neq : q ≠ 2 := by intro e; subst q; omega
    have odd := hq.eq_two_or_odd.resolve_left neq
    omega

private structure Link where
  q : ℕ
  u : ℕ
  g : ℕ
  factors : List (ℕ × ℕ)

private def cover (stop lo : ℕ) : List Link → Bool
  | [] => decide (stop ≤ lo)
  | t :: ts =>
    decide (1 < t.q ∧ (t.q % 9 = 2 ∨ t.q % 9 = 5) ∧ t.q < lo*(lo-1) ∧
        2*t.u < t.q ∧ 2*t.u*(t.u-2)+3 < 3*t.q) &&
      t.factors.all (fun v ↦ decide (v.1 ∈ ([2,5,7,11,13,17,19,23,29,31] : List ℕ))) && chk t.q t.g t.factors &&
      cover stop (t.u+1) ts

private theorem cover_sound {stop lo n : ℕ} {ts : List Link} (ok : cover stop lo ts = true)
    (lb : lo ≤ n) (ub : n < stop) (hn : 4 ≤ n) : ∃ q < n*(n-1), IsGoodPrime n q := by
  induction ts generalizing lo with
  | nil =>
    simp only [cover, decide_eq_true_eq] at ok
    omega
  | cons t ts ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨hq,hr,hs,hl,hu⟩,hfac⟩,hc⟩,ht⟩ := ok
    by_cases h : n ≤ t.u
    · have hsq := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (Nat.sub_le_sub_right h 2)
      exact ⟨t.q,hs.trans_le (Nat.mul_le_mul lb (Nat.sub_le_sub_right lb 1)),
        good_nine (pratt _ _ _ hc hq (fun v hv ↦ (show ∀ k ∈ ([2,5,7,11,13,17,19,23,29,31] : List ℕ), k.Prime by decide) _ (hfac v hv))) hr hn (by omega) (by omega)⟩
    · exact ih ht (by omega)


private theorem large_bound {n : ℕ} (h : 134217728 ≤ n) :
    ∃ q < n * (n-1), IsGoodPrime n q := by
  let x := (2*n*(n-2)+3)/3240 + 1
  have hx : 2^40 ≤ x := by
    have := Nat.mul_le_mul (show 2*134217728 ≤ 2*n by omega)
      (show 134217726 ≤ n-2 by omega)
    dsimp [x]
    omega
  obtain ⟨q,hq,hdiv,hr⟩ := prime_interval hx
  have hqpos := hq.pos
  have hi := Nat.mul_div_le (3240*x) q
  have lo := Nat.lt_mul_div_succ (3240*x) hqpos
  rw [hdiv] at hi lo
  have range : 2*n*(n-2)+3 < 3240*x ∧ 3240*x ≤ 2*n*(n-2)+3243 := by
    dsimp [x]
    omega
  have gap : 2*n*(n-1) = 2*n*(n-2) + 2*n := by
    rw [show n-1 = n-2+1 by omega, Nat.mul_add, mul_one]
  rw [Nat.mul_assoc] at gap
  have hbot := Nat.mul_le_mul_left (2*n) (show 3 ≤ n-2 by omega)
  exact ⟨q, by omega, good_nine hq hr (by omega) (by omega) (by omega)⟩

private theorem small_prime {n q : ℕ} (hp : q.Prime) (b : 2*n < q)
    (safe : ∀ i j : Fin (n+1), 1 ≤ i.val → i.val < j.val → ¬q ∣ i.val^2+j.val^2-1) :
    IsGoodPrime n q := by
  refine ⟨hp,b,?_⟩
  intro i j hi hij hj
  exact safe ⟨i,by omega⟩ ⟨j,by omega⟩ hi hij

-- The 85 certificates below cover [6, 134217728) with q < n*(n-1).
private def part0 : List Link := [
  ⟨29, 7, 2, [(2,2),(7,1)]⟩,
  ⟨47, 9, 5, [(2,1),(23,1)]⟩,
  ⟨59, 10, 2, [(2,1),(29,1)]⟩,
  ⟨101, 13, 2, [(2,2),(5,2)]⟩]

set_option maxRecDepth 4096 in
private theorem check0 : cover 14 6 part0 = true := by decide +kernel

private def part4 : List Link := [
  ⟨137, 15, 3, [(2,3),(17,1)]⟩,
  ⟨239, 19, 7, [(2,1),(7,1),(17,1)]⟩,
  ⟨353, 23, 3, [(2,5),(11,1)]⟩,
  ⟨491, 28, 2, [(2,1),(5,1),(7,2)]⟩]

set_option maxRecDepth 4096 in
private theorem check4 : cover 29 14 part4 = true := by decide +kernel

private def part8 : List Link := [
  ⟨761, 34, 6, [(2,3),(5,1),(19,1)]⟩,
  ⟨1103, 41, 5, [(2,1),(19,1),(29,1)]⟩,
  ⟨1667, 50, 2, [(2,1),(7,2),(17,1)]⟩,
  ⟨2549, 62, 2, [(2,2),(7,2),(13,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check8 : cover 63 29 part8 = true := by decide +kernel

private def part12 : List Link := [
  ⟨3719, 75, 7, [(2,1),(11,1),(13,2)]⟩,
  ⟨5501, 91, 2, [(2,2),(5,3),(11,1)]⟩,
  ⟨8093, 111, 2, [(2,2),(7,1),(17,2)]⟩,
  ⟨12377, 137, 6, [(2,3),(7,1),(13,1),(17,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check12 : cover 138 63 part12 = true := by decide +kernel

private def part16 : List Link := [
  ⟨18401, 167, 3, [(2,5),(5,2),(23,1)]⟩,
  ⟨28001, 205, 3, [(2,5),(5,3),(7,1)]⟩,
  ⟨41801, 251, 3, [(2,3),(5,2),(11,1),(19,1)]⟩,
  ⟨63113, 308, 3, [(2,3),(7,3),(23,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check16 : cover 309 138 part16 = true := by decide +kernel

private def part20 : List Link := [
  ⟨93497, 375, 3, [(2,3),(13,1),(29,1),(31,1)]⟩,
  ⟨137633, 455, 5, [(2,5),(11,1),(17,1),(23,1)]⟩,
  ⟨207329, 558, 3, [(2,5),(11,1),(19,1),(31,1)]⟩,
  ⟨308309, 681, 2, [(2,2),(7,2),(11,2),(13,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check20 : cover 682 309 part20 = true := by decide +kernel

private def part24 : List Link := [
  ⟨463451, 834, 10, [(2,1),(5,2),(13,1),(23,1),(31,1)]⟩,
  ⟨686687, 1015, 15, [(2,1),(7,4),(11,1),(13,1)]⟩,
  ⟨1029953, 1243, 5, [(2,6),(7,1),(11,2),(19,1)]⟩,
  ⟨1545233, 1523, 3, [(2,4),(13,1),(17,1),(19,1),(23,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check24 : cover 1524 682 part24 = true := by decide +kernel

private def part28 : List Link := [
  ⟨2318801, 1865, 6, [(2,4),(5,2),(11,1),(17,1),(31,1)]⟩,
  ⟨3469313, 2282, 3, [(2,12),(7,1),(11,2)]⟩,
  ⟨5183201, 2789, 3, [(2,5),(5,2),(11,1),(19,1),(31,1)]⟩,
  ⟨7754891, 3411, 2, [(2,1),(5,1),(11,2),(13,1),(17,1),(29,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check28 : cover 3412 1524 part28 = true := by decide +kernel

private def part32 : List Link := [
  ⟨11638001, 4179, 13, [(2,4),(5,3),(11,1),(23,2)]⟩,
  ⟨17467841, 5119, 3, [(2,6),(5,1),(13,2),(17,1),(19,1)]⟩,
  ⟨26187617, 6268, 3, [(2,5),(7,1),(13,1),(17,1),(23,2)]⟩,
  ⟨39187721, 7667, 3, [(2,3),(5,1),(11,1),(13,2),(17,1),(31,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check32 : cover 7668 3412 part32 = true := by decide +kernel

private def part36 : List Link := [
  ⟨58676801, 9382, 6, [(2,6),(5,2),(7,1),(13,2),(31,1)]⟩,
  ⟨88001453, 11490, 2, [(2,2),(7,6),(11,1),(17,1)]⟩,
  ⟨132011951, 14072, 7, [(2,1),(5,2),(7,1),(23,3),(31,1)]⟩,
  ⟨197977781, 17233, 2, [(2,2),(5,1),(7,1),(11,2),(13,1),(29,1),(31,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check36 : cover 17234 7668 part36 = true := by decide +kernel

private def part40 : List Link := [
  ⟨296747777, 21098, 3, [(2,8),(13,2),(19,3)]⟩,
  ⟨445097381, 25839, 2, [(2,2),(5,1),(7,4),(13,1),(23,1),(31,1)]⟩,
  ⟨667000001, 31631, 6, [(2,6),(5,6),(23,1),(29,1)]⟩,
  ⟨1000361363, 38737, 2, [(2,1),(7,2),(11,1),(13,2),(17,2),(19,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check40 : cover 38738 17234 part40 = true := by decide +kernel

private def part44 : List Link := [
  ⟨1500408911, 47441, 7, [(2,1),(5,1),(7,4),(11,1),(13,1),(19,1),(23,1)]⟩,
  ⟨2250498251, 58102, 2, [(2,1),(5,3),(7,1),(11,1),(13,1),(17,1),(23,2)]⟩,
  ⟨3374389019, 71145, 2, [(2,1),(7,2),(11,1),(13,1),(19,2),(23,1),(29,1)]⟩,
  ⟨5058287237, 87106, 2, [(2,2),(17,3),(19,2),(23,1),(31,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check44 : cover 87107 38738 part44 = true := by decide +kernel

private def part48 : List Link := [
  ⟨7586742593, 106678, 5, [(2,6),(11,3),(13,2),(17,1),(31,1)]⟩,
  ⟨11372907521, 130612, 6, [(2,10),(5,1),(13,1),(17,1),(19,1),(23,2)]⟩,
  ⟨17056547201, 159953, 3, [(2,7),(5,2),(7,2),(11,2),(29,1),(31,1)]⟩,
  ⟨25575630851, 195866, 6, [(2,1),(5,2),(7,2),(11,4),(23,1),(31,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check48 : cover 195867 87107 part48 = true := by decide +kernel

private def part52 : List Link := [
  ⟨38345402369, 239830, 11, [(2,11),(7,3),(13,2),(17,1),(19,1)]⟩,
  ⟨57489250001, 293657, 3, [(2,4),(5,6),(7,2),(13,1),(19,2)]⟩,
  ⟨86223660953, 359633, 3, [(2,3),(11,1),(13,1),(17,3),(23,2),(29,1)]⟩,
  ⟨129299276261, 440397, 14, [(2,2),(5,1),(7,5),(11,3),(17,2)]⟩]

set_option maxRecDepth 4096 in
private theorem check52 : cover 440398 195867 part52 = true := by decide +kernel

private def part56 : List Link := [
  ⟨193936000001, 539356, 3, [(2,10),(5,6),(17,1),(23,1),(31,1)]⟩,
  ⟨290883980801, 660550, 3, [(2,9),(5,2),(7,1),(17,1),(19,2),(23,2)]⟩,
  ⟨436303249409, 808984, 6, [(2,14),(13,3),(17,1),(23,1),(31,1)]⟩,
  ⟨654261107501, 990653, 3, [(2,2),(5,4),(7,2),(11,1),(13,4),(17,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check56 : cover 990654 440398 part56 = true := by decide +kernel

private def part60 : List Link := [
  ⟨981366780521, 1213281, 3, [(2,3),(5,1),(7,7),(31,3)]⟩,
  ⟨1471553609681, 1485709, 6, [(2,4),(5,1),(7,3),(11,2),(17,1),(29,2),(31,1)]⟩,
  ⟨2207239804001, 1819577, 3, [(2,5),(5,3),(7,1),(11,1),(19,1),(23,3),(31,1)]⟩,
  ⟨3310786604687, 2228493, 5, [(2,1),(11,2),(23,1),(29,6)]⟩]

set_option maxRecDepth 4096 in
private theorem check60 : cover 2228494 990654 part60 = true := by decide +kernel

private def part64 : List Link := [
  ⟨4965034023041, 2729021, 12, [(2,7),(5,1),(7,2),(13,1),(19,1),(23,1),(29,1),(31,2)]⟩,
  ⟨7447213244417, 3342278, 3, [(2,23),(11,3),(23,1),(29,1)]⟩,
  ⟨11170788183941, 4093432, 3, [(2,2),(5,1),(7,3),(11,1),(23,6)]⟩,
  ⟨16756023008999, 5013386, 7, [(2,1),(7,1),(13,2),(17,1),(19,1),(29,4),(31,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check64 : cover 5013387 2228494 part64 = true := by decide +kernel

private def part68 : List Link := [
  ⟨25130992402433, 6139747, 5, [(2,21),(7,5),(23,1),(31,1)]⟩,
  ⟨37693636107401, 7519339, 21, [(2,3),(5,2),(7,1),(13,1),(17,2),(19,1),(23,3),(31,1)]⟩,
  ⟨56539680889343, 9209209, 5, [(2,1),(7,11),(17,1),(29,2)]⟩,
  ⟨84807224602241, 11278779, 3, [(2,7),(5,1),(7,4),(17,2),(19,2),(23,2)]⟩]

set_option maxRecDepth 4096 in
private theorem check68 : cover 11278780 5013387 part68 = true := by decide +kernel

private def part72 : List Link := [
  ⟨127203146455001, 13813209, 6, [(2,3),(5,4),(7,1),(11,1),(19,1),(23,1),(29,3),(31,1)]⟩,
  ⟨190785156250001, 16916789, 3, [(2,4),(5,12),(13,2),(17,2)]⟩,
  ⟨286174284246761, 20718626, 3, [(2,3),(5,1),(7,4),(13,4),(17,2),(19,2)]⟩,
  ⟨429256266611537, 25374878, 3, [(2,4),(7,7),(13,2),(17,2),(23,1),(29,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check72 : cover 25374879 11278780 part72 = true := by decide +kernel

private def part76 : List Link := [
  ⟨643880936538113, 31077668, 3, [(2,23),(7,2),(13,3),(23,1),(31,1)]⟩,
  ⟨965716495744001, 38060147, 6, [(2,10),(5,3),(7,1),(11,2),(13,1),(23,1),(31,3)]⟩,
  ⟨1448568126869051, 46613863, 2, [(2,1),(5,2),(11,1),(19,2),(23,4),(29,2),(31,1)]⟩,
  ⟨2172837755231417, 57089900, 3, [(2,3),(7,8),(13,2),(17,1),(23,2),(31,1)]⟩]

set_option maxRecDepth 4096 in
private theorem check76 : cover 57089901 25374879 part76 = true := by decide +kernel

private def part80 : List Link := [
  ⟨3259165000000001, 69919579, 12, [(2,9),(5,10),(7,1),(13,2),(19,1),(29,1)]⟩,
  ⟨4888733611461701, 85633524, 2, [(2,2),(5,2),(7,3),(11,1),(13,3),(17,1),(19,2),(31,2)]⟩,
  ⟨7332837594234881, 104877340, 3, [(2,26),(5,1),(7,3),(13,3),(29,1)]⟩,
  ⟨10998653446709501, 128444464, 2, [(2,2),(5,3),(11,5),(13,2),(29,2),(31,2)]⟩]

set_option maxRecDepth 4096 in
private theorem check80 : cover 128444465 57089901 part80 = true := by decide +kernel

private def part84 : List Link := [
  ⟨16497678340000001, 157310259, 6, [(2,8),(5,7),(11,1),(13,1),(19,3),(29,2)]⟩]

set_option maxRecDepth 4096 in
private theorem check84 : cover 157310260 128444465 part84 = true := by decide +kernel

private theorem middle {n : ℕ} (h : 6 ≤ n) (hl : n < 134217728) :
    ∃ q < n * (n-1), IsGoodPrime n q := by
  by_cases hu : n < 14
  · exact cover_sound check0 (by omega) hu (by omega)
  by_cases hu : n < 29
  · exact cover_sound check4 (by omega) hu (by omega)
  by_cases hu : n < 63
  · exact cover_sound check8 (by omega) hu (by omega)
  by_cases hu : n < 138
  · exact cover_sound check12 (by omega) hu (by omega)
  by_cases hu : n < 309
  · exact cover_sound check16 (by omega) hu (by omega)
  by_cases hu : n < 682
  · exact cover_sound check20 (by omega) hu (by omega)
  by_cases hu : n < 1524
  · exact cover_sound check24 (by omega) hu (by omega)
  by_cases hu : n < 3412
  · exact cover_sound check28 (by omega) hu (by omega)
  by_cases hu : n < 7668
  · exact cover_sound check32 (by omega) hu (by omega)
  by_cases hu : n < 17234
  · exact cover_sound check36 (by omega) hu (by omega)
  by_cases hu : n < 38738
  · exact cover_sound check40 (by omega) hu (by omega)
  by_cases hu : n < 87107
  · exact cover_sound check44 (by omega) hu (by omega)
  by_cases hu : n < 195867
  · exact cover_sound check48 (by omega) hu (by omega)
  by_cases hu : n < 440398
  · exact cover_sound check52 (by omega) hu (by omega)
  by_cases hu : n < 990654
  · exact cover_sound check56 (by omega) hu (by omega)
  by_cases hu : n < 2228494
  · exact cover_sound check60 (by omega) hu (by omega)
  by_cases hu : n < 5013387
  · exact cover_sound check64 (by omega) hu (by omega)
  by_cases hu : n < 11278780
  · exact cover_sound check68 (by omega) hu (by omega)
  by_cases hu : n < 25374879
  · exact cover_sound check72 (by omega) hu (by omega)
  by_cases hu : n < 57089901
  · exact cover_sound check76 (by omega) hu (by omega)
  by_cases hu : n < 128444465
  · exact cover_sound check80 (by omega) hu (by omega)
  by_cases hu : n < 157310260
  · exact cover_sound check84 (by omega) hu (by omega)
  omega

/-- Uniform good-prime bound, independent of the competing modulus. -/
theorem good_below_product (n : ℕ) (hn : 4 ≤ n) :
    ∃ q < n * (n-1), IsGoodPrime n q := by
  by_cases lo : n < 6
  · interval_cases n
    · exact ⟨11, by decide, small_prime (by decide) (by decide) (by decide)⟩
    · exact ⟨13, by decide, small_prime (by decide) (by decide) (by decide)⟩
  by_cases hi : n < 134217728
  · exact middle (by omega) hi
  · exact large_bound (by omega)

/-- This also applies to the upper range of both H2 and H3. -/
theorem better_than_composite {n m : ℕ} (hn : 1 < n) (hm : ¬ m.Prime)
    (wide : 2*n < m) (high : n*(n-1) ≤ m) : ∃ q < m, IsGoodPrime n q := by
  by_cases tiny : n < 4
  · interval_cases n
    · have h : m ≠ 5 := by rintro rfl; exact hm (by decide)
      exact ⟨5, by omega, small_prime (by decide) (by decide) (by decide)⟩
    · have h : m ≠ 7 := by rintro rfl; exact hm (by decide)
      exact ⟨7, by omega, small_prime (by decide) (by decide) (by decide)⟩
  obtain ⟨q,hq,hgood⟩ := good_below_product n (by omega)
  exact ⟨q,hq.trans_le high,hgood⟩

/-- All even exponents, with the size bound used in the prime power step. -/
theorem better_than_even_power {n p e : ℕ} (hn : 1 < n) (he : Even e)
    (hs : n < p ^ ((e+1)/2)) : ∃ q < p^e, IsGoodPrime n q := by
  obtain ⟨k, rfl⟩ := he
  rw [show (k+k+1)/2 = k by omega] at hs
  rw [pow_add]
  apply better_than_composite hn
  · intro hp
    have d := (Nat.dvd_prime hp).mp (dvd_mul_right (p^k) (p^k))
    have big := Nat.mul_lt_mul_of_pos_left (show 1 < p^k by omega) (show 0 < p^k by omega)
    rw [mul_one] at big
    omega
  · exact Nat.mul_lt_mul_of_pos_left hs (by decide : 0 < 2) |>.trans_le
      (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.mul_le_mul hs.le (by omega)

end A349459Square

theorem OMA.solution : OMA.R_oeis_a349459_R2.H1 := by
  intro n p hn _ hs _ _ _
  exact A349459Square.better_than_even_power hn (by decide : Even 2) (by simpa using hs)
