import OMAReductions.R_oeis_a000959_R2_H2_R2

-- Proof of oeis-a000959.R2.H2.R2.H1: sharp unconditional square-root lucky gap bound.
-- Credit: @dynamicwebpaige

/-!
# Sharp Unconditional Square-Root Lucky Gap Envelope (`lucky (i + 1) - lucky i ≤ 4 * √(lucky i) + 10`)

Proves `OMA.R_oeis_a000959_R2_H2_R2.H1` by pure rational arithmetic and strong induction:
1. Descending inverse-sieve gap invariant: `lift (r + 1) t (i + 1) - lift (r + 1) t i ≤ lift (r + 1) t i / d r + 1`.
2. Linear rational recurrence on lower stages (`P k = ∏_{j < k} p j / d j`, `T r = ∑_{j ≤ r} P j`):
   `lucky (i + 1) - lucky i ≤ 2 * (((lucky i - 1) / 2 + T r) / d r + P (r + 1) + T r)` for every `r ≤ i`.
3. Stage-1 lower bound `3 * j + 2 ≤ d j` and cubic telescoping product
   `(P (r + 1) / P m)^3 ≤ (3 * r + 4) / (3 * m + 1)`, yielding `P (r + 1) + T r ≤ (5 / 4) * d r`
   for all `r ≥ 4` (with `m = r / 4`).
4. Five explicit pivots (`r ∈ {1, 3, 6, 12, 22}`) cover every `lucky i ≤ 145923`, and strong
   induction closes all `lucky i ≥ 145924` cleanly with zero calculus or real analysis.
-/

namespace LuckyGapProof

open Finset OMA.S_oeis_a000959

/-- Normalized sieve rank `a k i`, satisfying `s k i = 2 * a k i + 1`. -/
def a : ℕ → ℕ → ℕ
  | 0, i => i
  | k + 1, i => a k (i + i / (2 * a k (k + 1)))

/-- Stage-`k` sieve denominator `d k = lucky (k + 1) - 1 = 2 * a k (k + 1)`. -/
def d (k : ℕ) : ℕ := 2 * a k (k + 1)

/-- Stage-`k` odd pivot `p k = lucky (k + 1) = d k + 1`. -/
def p (k : ℕ) : ℕ := d k + 1

lemma s_eq_two_mul_a (k : ℕ) : ∀ i, s k i = 2 * a k i + 1 := by
  induction k with
  | zero =>
    intro i
    simp [s, a]
  | succ k ih =>
    intro i
    simp only [s, a, ih (k + 1), Nat.add_sub_cancel]
    exact ih _

lemma a_strictMono (k : ℕ) : StrictMono (a k) := by
  intro i j hij
  have h := OMA.R_oeis_a000959_R2_H2_R2.s_strictMono k hij
  rw [s_eq_two_mul_a, s_eq_two_mul_a] at h
  omega

lemma a_ge (k i : ℕ) : i ≤ a k i := by
  have h := OMA.R_oeis_a000959_R2_H2_R2.s_ge_two_mul k i
  rw [s_eq_two_mul_a] at h
  omega

lemma a_le_stage {k m : ℕ} (hkm : k ≤ m) (i : ℕ) : a k i ≤ a m i := by
  have h := OMA.R_oeis_a000959_R2_H2_R2.s_le_stage_of_le hkm i
  rw [s_eq_two_mul_a, s_eq_two_mul_a] at h
  omega

lemma d_eq_lucky_sub_one (k : ℕ) : d k = lucky (k + 1) - 1 := by
  have h : lucky (k + 1) = s k (k + 1) := by
    apply OMA.R_oeis_a000959_R2_H2_R2.lucky_eq_s_of_lt k (k + 1)
    have := OMA.R_oeis_a000959_R2_H2_R2.s_ge_two_mul k (k + 1)
    omega
  rw [h, s_eq_two_mul_a, d]
  omega

lemma d_ge_three_mul (k : ℕ) : 3 * k + 2 ≤ d k := by
  cases k with
  | zero => decide
  | succ k =>
    have h1 : a 1 (k + 1 + 1) ≤ a (k + 1) (k + 1 + 1) := a_le_stage (by omega) (k + 1 + 1)
    have ha1 : a 1 (k + 1 + 1) = (k + 1 + 1) + (k + 1 + 1) / 2 := by simp [a]
    unfold d
    omega

lemma d_pos (k : ℕ) : 0 < d k := by
  have := d_ge_three_mul k
  omega

lemma d_step_ge_two (k : ℕ) : d k + 2 ≤ d (k + 1) := by
  have h1 : a k (k + 1) < a k (k + 1 + 1) := a_strictMono k (Nat.lt_succ_self _)
  have h2 : a k (k + 1 + 1) ≤ a (k + 1) (k + 1 + 1) := a_le_stage (Nat.le_succ k) (k + 1 + 1)
  unfold d
  omega

/-- Composition of inverse rank maps from stage `k + t` down to stage `k`. -/
def lift (k : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => lift k t (x + x / d (k + t))

lemma a_add (k t : ℕ) : ∀ x, a (k + t) x = a k (lift k t x) := by
  induction t with
  | zero =>
    intro x
    rfl
  | succ t ih =>
    intro x
    change a (k + t + 1) x = a k (lift k t (x + x / d (k + t)))
    rw [← ih (x + x / d (k + t))]
    rfl

lemma lift_step_left (r t : ℕ) :
    ∀ x, lift r (t + 1) x = lift (r + 1) t x + lift (r + 1) t x / d r := by
  induction t with
  | zero =>
    intro x
    simp [lift]
  | succ t ih =>
    intro x
    change lift r (t + 1) (x + x / d (r + (t + 1))) =
      lift (r + 1) t (x + x / d (r + 1 + t)) + lift (r + 1) t (x + x / d (r + 1 + t)) / d r
    rw [show r + (t + 1) = r + 1 + t by omega]
    exact ih _

lemma lift_mono (k t : ℕ) : Monotone (lift k t) := by
  induction t with
  | zero => exact monotone_id
  | succ t ih =>
    intro x y hxy
    simp only [lift]
    apply ih
    have hdiv : x / d (k + t) ≤ y / d (k + t) := Nat.div_le_div_right hxy
    omega

lemma gap_step_arith (D0 D1 u' v' : ℕ) (hD0 : 0 < D0) (hDstep : D0 + 2 ≤ D1)
    (huv : u' ≤ v') (hgap : v' - u' ≤ u' / D1 + 1) :
    v' + v' / D1 - (u' + u' / D1) ≤ (u' + u' / D1) / D0 + 1 := by
  have hD1 : 0 < D1 := by omega
  generalize hq : u' / D1 = q at hgap ⊢
  generalize hrem : u' % D1 = rem
  generalize he : v' - u' = e' at hgap
  have hu' : u' = D1 * q + rem := by rw [← hq, ← hrem]; exact (Nat.div_add_mod u' D1).symm
  have hv' : v' = D1 * q + (rem + e') := by omega
  generalize hjump : (rem + e') / D1 = jump
  have hvdiv : v' / D1 = q + jump := by rw [hv', Nat.mul_add_div hD1, hjump]
  have hdiff : v' + v' / D1 - (u' + q) = e' + jump := by rw [hvdiv]; omega
  rw [hdiff]
  have hq_le : q + jump ≤ (u' + q) / D0 := by
    rw [Nat.le_div_iff_mul_le hD0]
    by_cases hj : jump = 0
    · rw [hj, Nat.add_zero]
      have hmul : q * D0 ≤ q * D1 := Nat.mul_le_mul_left q (by omega)
      nlinarith
    · have hj1 : 1 ≤ jump := by omega
      have hrem_e : jump * D1 ≤ rem + e' := by rw [← hjump]; exact Nat.div_mul_le_self (rem + e') D1
      have hmul : (q + jump) * D0 + 2 * (q + jump) ≤ (q + jump) * D1 := by
        have := Nat.mul_le_mul_left (q + jump) hDstep
        linarith
      nlinarith
  omega

/-- Descending inverse-sieve gap invariant: `e_{r+1} ≤ u_{r+1} / d r + 1`. -/
lemma lift_gap_le (t : ℕ) : ∀ r i : ℕ,
    lift (r + 1) t (i + 1) - lift (r + 1) t i ≤ lift (r + 1) t i / d r + 1 := by
  induction t with
  | zero =>
    intro r i
    simp [lift]
  | succ t ih =>
    intro r i
    rw [lift_step_left (r + 1) t (i + 1), lift_step_left (r + 1) t i]
    exact gap_step_arith (d r) (d (r + 1)) (lift (r + 2) t i) (lift (r + 2) t (i + 1))
      (d_pos r) (d_step_ge_two r) (lift_mono (r + 2) t (Nat.le_succ i)) (ih (r + 1) i)

/-- Rational sieve expansion product `P k = ∏_{j < k} p j / d j`. -/
def P : ℕ → ℚ
  | 0 => 1
  | k + 1 => P k * (p k : ℚ) / (d k : ℚ)

/-- Cumulative product sum `T r = ∑_{k ≤ r} P k`. -/
def T (r : ℕ) : ℚ := ∑ k ∈ Finset.range (r + 1), P k

lemma P_pos (k : ℕ) : 0 < P k := by
  induction k with
  | zero => norm_num [P]
  | succ k ih =>
    simp only [P]
    have hd : (0 : ℚ) < d k := by exact_mod_cast d_pos k
    have hp : (0 : ℚ) < p k := by
      have : 0 < p k := by unfold p; have := d_pos k; omega
      exact_mod_cast this
    positivity

lemma P_le_succ (k : ℕ) : P k ≤ P (k + 1) := by
  simp only [P]
  have hd : (0 : ℚ) < d k := by exact_mod_cast d_pos k
  have hpd : (d k : ℚ) ≤ p k := by
    have : d k ≤ p k := by unfold p; omega
    exact_mod_cast this
  have hP := P_pos k
  rw [le_div_iff₀ hd]
  nlinarith

lemma P_mono : Monotone P := monotone_nat_of_le_succ P_le_succ

lemma div_sub_div_le_rat (u v D : ℕ) (huv : u ≤ v) (hD : 0 < D) :
    ((v / D - u / D : ℕ) : ℚ) ≤ ((v - u : ℕ) : ℚ) / (D : ℚ) + 1 := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have h1 : (v / D) * D ≤ v := Nat.div_mul_le_self v D
  have h2 : u < (u / D) * D + D := Nat.lt_div_mul_add hD
  have hdiv_le : u / D ≤ v / D := Nat.div_le_div_right huv
  have h3 : (v / D - u / D) * D < (v - u) + D := by
    have : (v / D - u / D) * D + (u / D) * D = (v / D) * D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hdiv_le]
    omega
  have h3q : ((v / D - u / D : ℕ) : ℚ) * (D : ℚ) < ((v - u : ℕ) : ℚ) + (D : ℚ) := by
    exact_mod_cast h3
  have hlt : ((v / D - u / D : ℕ) : ℚ) < (((v - u : ℕ) : ℚ) + (D : ℚ)) / (D : ℚ) :=
    (lt_div_iff₀ hDq).mpr h3q
  have hsplit : (((v - u : ℕ) : ℚ) + (D : ℚ)) / (D : ℚ) = ((v - u : ℕ) : ℚ) / (D : ℚ) + 1 := by
    field_simp [hDq.ne']
  linarith

lemma a_gap_le (k : ℕ) : ∀ u v : ℕ, u ≤ v →
    ((a k v - a k u : ℕ) : ℚ) ≤ P k * ((v - u : ℕ) : ℚ) + ∑ j ∈ Finset.range k, P j := by
  induction k with
  | zero =>
    intro u v _
    simp [a, P]
  | succ k ih =>
    intro u v huv
    have hdiv : u / d k ≤ v / d k := Nat.div_le_div_right huv
    have hstep : u + u / d k ≤ v + v / d k := by omega
    have hih := ih (u + u / d k) (v + v / d k) hstep
    change ((a (k + 1) v - a (k + 1) u : ℕ) : ℚ) ≤ _ at hih
    have hsub : v + v / d k - (u + u / d k) = (v - u) + (v / d k - u / d k) := by omega
    rw [hsub, Nat.cast_add] at hih
    have hdivq := div_sub_div_le_rat u v (d k) huv (d_pos k)
    have hPpos := P_pos k
    have hDq : (0 : ℚ) < d k := by exact_mod_cast d_pos k
    have hpq : (p k : ℚ) = (d k : ℚ) + 1 := by unfold p; push_cast; ring
    have hmul : P k * (((v - u : ℕ) : ℚ) + ((v / d k - u / d k : ℕ) : ℚ)) ≤
        P (k + 1) * ((v - u : ℕ) : ℚ) + P k := by
      have h1 : P k * (((v - u : ℕ) : ℚ) + ((v / d k - u / d k : ℕ) : ℚ)) ≤
          P k * (((v - u : ℕ) : ℚ) + (((v - u : ℕ) : ℚ) / (d k : ℚ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hPpos.le
      have h2 : P k * (((v - u : ℕ) : ℚ) + (((v - u : ℕ) : ℚ) / (d k : ℚ) + 1)) =
          P (k + 1) * ((v - u : ℕ) : ℚ) + P k := by
        simp only [P, hpq]
        field_simp [hDq.ne']
        ring
      linarith
    rw [Finset.sum_range_succ]
    linarith

lemma P_mul_le_a (k : ℕ) : ∀ u : ℕ,
    P k * (u : ℚ) ≤ (a k u : ℚ) + ∑ j ∈ Finset.range k, P j := by
  induction k with
  | zero =>
    intro u
    simp [a, P]
  | succ k ih =>
    intro u
    have hih := ih (u + u / d k)
    change P k * ((u + u / d k : ℕ) : ℚ) ≤ (a (k + 1) u : ℚ) + ∑ j ∈ Finset.range k, P j at hih
    have hD : 0 < d k := d_pos k
    have hDq : (0 : ℚ) < d k := by exact_mod_cast hD
    have hlt : u < (u / d k) * d k + d k := Nat.lt_div_mul_add hD
    have hltq : (u : ℚ) < ((u / d k : ℕ) : ℚ) * (d k : ℚ) + (d k : ℚ) := by
      exact_mod_cast hlt
    have hdiv_ge : (u : ℚ) / (d k : ℚ) - 1 ≤ ((u / d k : ℕ) : ℚ) := by
      have : (u : ℚ) / (d k : ℚ) < ((u / d k : ℕ) : ℚ) + 1 := by
        rw [div_lt_iff₀ hDq]; linarith
      linarith
    have hPpos := P_pos k
    have hpq : (p k : ℚ) = (d k : ℚ) + 1 := by unfold p; push_cast; ring
    have hstep : P (k + 1) * (u : ℚ) - P k ≤ P k * ((u + u / d k : ℕ) : ℚ) := by
      have h1 : P k * ((u : ℚ) + ((u : ℚ) / (d k : ℚ) - 1)) ≤
          P k * ((u : ℚ) + ((u / d k : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hPpos.le
      have h2 : P k * ((u : ℚ) + ((u : ℚ) / (d k : ℚ) - 1)) = P (k + 1) * (u : ℚ) - P k := by
        simp only [P, hpq]
        field_simp [hDq.ne']
        ring
      rw [Nat.cast_add]
      linarith
    rw [Finset.sum_range_succ]
    linarith

/-- Master gap inequality at any cutoff `r ≤ i`. -/
lemma master_gap_bound (i r : ℕ) (hri : r ≤ i) :
    ((lucky (i + 1) - lucky i : ℕ) : ℚ) ≤
      2 * ((((lucky i - 1) / 2 : ℕ) : ℚ) / (d r : ℚ) +
        T r / (d r : ℚ) + P (r + 1) + T r) := by
  have hli : lucky i = s (i + 1) i := by
    apply OMA.R_oeis_a000959_R2_H2_R2.lucky_eq_s_of_lt (i + 1) i
    have := OMA.R_oeis_a000959_R2_H2_R2.s_ge_two_mul (i + 1) (i + 1 + 1)
    omega
  have hli1 : lucky (i + 1) = s (i + 1) (i + 1) := rfl
  rw [s_eq_two_mul_a] at hli hli1
  have ha_lt : a (i + 1) i < a (i + 1) (i + 1) := a_strictMono (i + 1) (Nat.lt_succ_self i)
  have hdiff_nat : lucky (i + 1) - lucky i = 2 * (a (i + 1) (i + 1) - a (i + 1) i) := by omega
  have ha0 : a (i + 1) i = (lucky i - 1) / 2 := by omega
  have hsplit : r + 1 + (i - r) = i + 1 := by omega
  set u := lift (r + 1) (i - r) i
  set v := lift (r + 1) (i - r) (i + 1)
  have hau : a (i + 1) i = a (r + 1) u := by
    rw [← hsplit, a_add]
  have hav : a (i + 1) (i + 1) = a (r + 1) v := by
    conv_lhs => arg 1; rw [← hsplit]
    exact a_add (r + 1) (i - r) (i + 1)
  have huv : u ≤ v := lift_mono (r + 1) (i - r) (Nat.le_succ i)
  have hgap_uv := lift_gap_le (i - r) r i
  have hlow := a_gap_le (r + 1) u v huv
  have hfwd := P_mul_le_a (r + 1) u
  have hDq : (0 : ℚ) < d r := by exact_mod_cast d_pos r
  have hPpos := P_pos (r + 1)
  have hvu_q : ((v - u : ℕ) : ℚ) ≤ (u : ℚ) / (d r : ℚ) + 1 := by
    have hdiv_le : ((u / d r : ℕ) : ℚ) ≤ (u : ℚ) / (d r : ℚ) := by
      rw [le_div_iff₀ hDq]
      exact_mod_cast Nat.div_mul_le_self u (d r)
    have hgap_q : ((v - u : ℕ) : ℚ) ≤ ((u / d r : ℕ) : ℚ) + 1 := by exact_mod_cast hgap_uv
    linarith
  have h1 : P (r + 1) * ((v - u : ℕ) : ℚ) ≤
      (P (r + 1) * (u : ℚ)) / (d r : ℚ) + P (r + 1) := by
    have := mul_le_mul_of_nonneg_left hvu_q hPpos.le
    calc
      P (r + 1) * ((v - u : ℕ) : ℚ) ≤ P (r + 1) * ((u : ℚ) / (d r : ℚ) + 1) := this
      _ = (P (r + 1) * (u : ℚ)) / (d r : ℚ) + P (r + 1) := by ring
  have h2 : (P (r + 1) * (u : ℚ)) / (d r : ℚ) ≤
      ((a (r + 1) u : ℚ) + T r) / (d r : ℚ) := by
    apply div_le_div_of_nonneg_right _ hDq.le
    simpa [T] using hfwd
  have h3 : (((a (i + 1) (i + 1) - a (i + 1) i : ℕ) : ℚ)) ≤
      (((lucky i - 1) / 2 : ℕ) : ℚ) / (d r : ℚ) + T r / (d r : ℚ) + P (r + 1) + T r := by
    rw [hau, hav]
    rw [← hau, ha0] at h2
    change ((a (r + 1) v - a (r + 1) u : ℕ) : ℚ) ≤ P (r + 1) * ((v - u : ℕ) : ℚ) + T r at hlow
    have hsplit_div : ((((lucky i - 1) / 2 : ℕ) : ℚ) + T r) / (d r : ℚ) =
        (((lucky i - 1) / 2 : ℕ) : ℚ) / (d r : ℚ) + T r / (d r : ℚ) := add_div _ _ _
    linarith
  rw [hdiff_nat, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Cubic telescoping ratio bound `(P (m + t) / P m)^3 ≤ (3 * (m + t) + 1) / (3 * m + 1)`. -/
lemma P_ratio_cube_le (m t : ℕ) :
    (P (m + t) / P m) ^ 3 ≤ ((3 * (m + t) + 1 : ℕ) : ℚ) / ((3 * m + 1 : ℕ) : ℚ) := by
  induction t with
  | zero =>
    have hPm : P m ≠ 0 := (P_pos m).ne'
    have hm : ((3 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.add_zero, div_self hPm, div_self hm]
    norm_num
  | succ t ih =>
    set j := m + t
    have hj_step : (P (j + 1) / P m) ^ 3 = (P j / P m) ^ 3 * ((p j : ℚ) / (d j : ℚ)) ^ 3 := by
      simp only [P]
      ring
    have hdj : (3 * j + 2 : ℚ) ≤ (d j : ℚ) := by exact_mod_cast d_ge_three_mul j
    have hDpos : (0 : ℚ) < d j := by exact_mod_cast d_pos j
    have hpj : (p j : ℚ) = (d j : ℚ) + 1 := by unfold p; push_cast; ring
    have hfrac : (p j : ℚ) / (d j : ℚ) ≤ (3 * j + 3 : ℚ) / (3 * j + 2 : ℚ) := by
      rw [hpj, div_le_div_iff₀ hDpos (by positivity)]
      nlinarith
    have hcube_step : ((p j : ℚ) / (d j : ℚ)) ^ 3 ≤ (3 * j + 4 : ℚ) / (3 * j + 1 : ℚ) := by
      have hnonneg : (0 : ℚ) ≤ (p j : ℚ) / (d j : ℚ) := by positivity
      have h1 : ((p j : ℚ) / (d j : ℚ)) ^ 3 ≤ ((3 * j + 3 : ℚ) / (3 * j + 2 : ℚ)) ^ 3 :=
        pow_le_pow_left₀ hnonneg hfrac 3
      have h2 : ((3 * j + 3 : ℚ) / (3 * j + 2 : ℚ)) ^ 3 ≤ (3 * j + 4 : ℚ) / (3 * j + 1 : ℚ) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hjq : (0 : ℚ) ≤ j := Nat.cast_nonneg j
        nlinarith [sq_nonneg (j : ℚ), sq_nonneg ((j : ℚ) ^ 2)]
      exact h1.trans h2
    have hmul := mul_le_mul ih hcube_step (by positivity) (by positivity)
    have htel :
        (((3 * j + 1 : ℕ) : ℚ) / ((3 * m + 1 : ℕ) : ℚ)) * ((3 * j + 4 : ℚ) / (3 * j + 1 : ℚ)) =
          ((3 * (j + 1) + 1 : ℕ) : ℚ) / ((3 * m + 1 : ℕ) : ℚ) := by
      have hne : ((3 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring
    rw [show m + (t + 1) = j + 1 by omega, hj_step]
    exact hmul.trans_eq htel

/-- For every `r ≥ 4`, `P (r + 1) + T r ≤ (5 / 4) * d r`. -/
lemma PT_le_five_fourths_d (r : ℕ) (hr : 4 ≤ r) :
    P (r + 1) + T r ≤ (5 / 4 : ℚ) * (d r : ℚ) := by
  set m := r / 4
  have hm1 : 1 ≤ m := by omega
  have hmr : m ≤ r := by omega
  have hfwd := P_mul_le_a m (r + 1)
  have hsum_m : ∑ j ∈ Finset.range m, P j ≤ (m : ℚ) * P m := by
    calc
      ∑ j ∈ Finset.range m, P j ≤ ∑ _j ∈ Finset.range m, P m :=
        Finset.sum_le_sum (fun j hj => P_mono (Nat.le_of_lt (Finset.mem_range.mp hj)))
      _ = (m : ℚ) * P m := by simp
  have ha_le : (a m (r + 1) : ℚ) ≤ (a r (r + 1) : ℚ) := by
    exact_mod_cast a_le_stage hmr (r + 1)
  have hdr_eq : (d r : ℚ) = 2 * (a r (r + 1) : ℚ) := by unfold d; push_cast; ring
  have hd_lb : (2 * (r + 1 - m : ℕ) : ℚ) * P m ≤ (d r : ℚ) := by
    have hsub : ((r + 1 - m : ℕ) : ℚ) = (r : ℚ) + 1 - (m : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hfwd' : P m * ((r : ℚ) + 1) ≤ (a m (r + 1) : ℚ) + ∑ j ∈ Finset.range m, P j := by
      simpa using hfwd
    rw [hsub, hdr_eq]
    nlinarith
  have hPT_ub : P (r + 1) + T r ≤ ((r + 2 : ℕ) : ℚ) * P (r + 1) := by
    have hT : T r ≤ ((r + 1 : ℕ) : ℚ) * P (r + 1) := by
      unfold T
      calc
        ∑ j ∈ Finset.range (r + 1), P j ≤ ∑ _j ∈ Finset.range (r + 1), P (r + 1) :=
          Finset.sum_le_sum (fun j hj => P_mono (by have := Finset.mem_range.mp hj; omega))
        _ = ((r + 1 : ℕ) : ℚ) * P (r + 1) := by simp
    push_cast at hT ⊢
    linarith
  have hcube := P_ratio_cube_le m (r + 1 - m)
  rw [show m + (r + 1 - m) = r + 1 by omega] at hcube
  have hPm : 0 < P m := P_pos m
  have hPr : 0 < P (r + 1) := P_pos (r + 1)
  have hDpos : (0 : ℚ) < d r := by exact_mod_cast d_pos r
  have hnum_pos : (0 : ℚ) < (2 * (r + 1 - m : ℕ) : ℚ) := by
    have : 0 < r + 1 - m := by omega
    positivity
  have hpoly :
      (((r + 2 : ℕ) : ℚ) / (2 * (r + 1 - m : ℕ) : ℚ)) ^ 3 *
        (((3 * (r + 1) + 1 : ℕ) : ℚ) / ((3 * m + 1 : ℕ) : ℚ)) ≤ (5 / 4 : ℚ) ^ 3 := by
    rw [div_pow, div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsub : ((r + 1 - m : ℕ) : ℚ) = (r : ℚ) + 1 - (m : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub]
    push_cast
    set u : ℚ := (m : ℚ) - 1
    have hu : 0 ≤ u := by
      have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
      linarith
    have hm_eq : (m : ℚ) = u + 1 := by linarith
    have hcases : r = 4 * m ∨ r = 4 * m + 1 ∨ r = 4 * m + 2 ∨ r = 4 * m + 3 := by omega
    rcases hcases with h | h | h | h
    · have hrq' : (r : ℚ) = 4 * u + 4 := by
        have : (r : ℚ) = 4 * (m : ℚ) := by exact_mod_cast h
        linarith
      rw [hrq', hm_eq]
      have hpos : 0 ≤ (34816 : ℚ) + 159744 * u + 237312 * u ^ 2 + 145280 * u ^ 3 + 31848 * u ^ 4 := by
        positivity
      linarith [show 5 ^ 3 * ((2 * (4 * u + 4 + 1 - (u + 1))) ^ 3 * (3 * (u + 1) + 1)) -
          (4 * u + 4 + 2) ^ 3 * (3 * (4 * u + 4 + 1) + 1) * 4 ^ 3 =
          34816 + 159744 * u + 237312 * u ^ 2 + 145280 * u ^ 3 + 31848 * u ^ 4 by ring]
    · have hrq' : (r : ℚ) = 4 * u + 5 := by
        have : (r : ℚ) = 4 * (m : ℚ) + 1 := by exact_mod_cast h
        linarith
      rw [hrq', hm_eq]
      have hpos : 0 ≤ (82912 : ℚ) + 296568 * u + 354840 * u ^ 2 + 177128 * u ^ 3 + 31848 * u ^ 4 := by
        positivity
      linarith [show 5 ^ 3 * ((2 * (4 * u + 5 + 1 - (u + 1))) ^ 3 * (3 * (u + 1) + 1)) -
          (4 * u + 5 + 2) ^ 3 * (3 * (4 * u + 5 + 1) + 1) * 4 ^ 3 =
          82912 + 296568 * u + 354840 * u ^ 2 + 177128 * u ^ 3 + 31848 * u ^ 4 by ring]
    · have hrq' : (r : ℚ) = 4 * u + 6 := by
        have : (r : ℚ) = 4 * (m : ℚ) + 2 := by exact_mod_cast h
        linarith
      rw [hrq', hm_eq]
      have hpos : 0 ≤ (143104 : ℚ) + 469440 * u + 489504 * u ^ 2 + 208976 * u ^ 3 + 31848 * u ^ 4 := by
        positivity
      linarith [show 5 ^ 3 * ((2 * (4 * u + 6 + 1 - (u + 1))) ^ 3 * (3 * (u + 1) + 1)) -
          (4 * u + 6 + 2) ^ 3 * (3 * (4 * u + 6 + 1) + 1) * 4 ^ 3 =
          143104 + 469440 * u + 489504 * u ^ 2 + 208976 * u ^ 3 + 31848 * u ^ 4 by ring]
    · have hrq' : (r : ℚ) = 4 * u + 7 := by
        have : (r : ℚ) = 4 * (m : ℚ) + 3 := by exact_mod_cast h
        linarith
      rw [hrq', hm_eq]
      have hpos : 0 ≤ (205600 : ℚ) + 677928 * u + 641304 * u ^ 2 + 240824 * u ^ 3 + 31848 * u ^ 4 := by
        positivity
      linarith [show 5 ^ 3 * ((2 * (4 * u + 7 + 1 - (u + 1))) ^ 3 * (3 * (u + 1) + 1)) -
          (4 * u + 7 + 2) ^ 3 * (3 * (4 * u + 7 + 1) + 1) * 4 ^ 3 =
          205600 + 677928 * u + 641304 * u ^ 2 + 240824 * u ^ 3 + 31848 * u ^ 4 by ring]
  have hrat_le : (P (r + 1) + T r) / (d r : ℚ) ≤
      (((r + 2 : ℕ) : ℚ) / (2 * (r + 1 - m : ℕ) : ℚ)) * (P (r + 1) / P m) := by
    have h1 : (P (r + 1) + T r) / (d r : ℚ) ≤
        (((r + 2 : ℕ) : ℚ) * P (r + 1)) / ((2 * (r + 1 - m : ℕ) : ℚ) * P m) := by
      rw [div_le_div_iff₀ hDpos (by positivity)]
      have hPT0 : 0 ≤ P (r + 1) + T r := by
        have hT0 : 0 ≤ T r := Finset.sum_nonneg (fun j _ => (P_pos j).le)
        linarith
      nlinarith
    exact h1.trans_eq (by ring)
  have hrat_nonneg : 0 ≤ (P (r + 1) + T r) / (d r : ℚ) := by
    have hT0 : 0 ≤ T r := Finset.sum_nonneg (fun j _ => (P_pos j).le)
    positivity
  have hcube_final : ((P (r + 1) + T r) / (d r : ℚ)) ^ 3 ≤ (5 / 4 : ℚ) ^ 3 := by
    calc
      ((P (r + 1) + T r) / (d r : ℚ)) ^ 3
          ≤ ((((r + 2 : ℕ) : ℚ) / (2 * (r + 1 - m : ℕ) : ℚ)) * (P (r + 1) / P m)) ^ 3 :=
        pow_le_pow_left₀ hrat_nonneg hrat_le 3
      _ = (((r + 2 : ℕ) : ℚ) / (2 * (r + 1 - m : ℕ) : ℚ)) ^ 3 * (P (r + 1) / P m) ^ 3 := by
        ring
      _ ≤ (((r + 2 : ℕ) : ℚ) / (2 * (r + 1 - m : ℕ) : ℚ)) ^ 3 *
            (((3 * (r + 1) + 1 : ℕ) : ℚ) / ((3 * m + 1 : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
      _ ≤ (5 / 4 : ℚ) ^ 3 := hpoly
  have hlin : (P (r + 1) + T r) / (d r : ℚ) ≤ 5 / 4 := by
    by_contra! hgt
    have : (5 / 4 : ℚ) ^ 3 < ((P (r + 1) + T r) / (d r : ℚ)) ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith
  exact (div_le_iff₀ hDpos).mp hlin

/-- Linear sieve helper to evaluate the first 24 lucky numbers and `d 0 .. d 22` rapidly. -/
def dropLoop (D : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, _ :: xs => dropLoop D D xs
  | c + 1, x :: xs => x :: dropLoop D c xs

lemma dropLoop_getElem? (D : ℕ) (hD : 0 < D) (xs : List ℕ) :
    ∀ c ≤ D, ∀ idx, (dropLoop D c xs)[idx]? = xs[idx + (idx + (D - c)) / D]? := by
  induction xs with
  | nil =>
    intro c _ idx
    cases c <;> simp [dropLoop]
  | cons x xs ih =>
    intro c hc idx
    cases c with
    | zero =>
      simp only [dropLoop, Nat.sub_zero]
      rw [ih D le_rfl idx, Nat.sub_self, Nat.add_zero]
      have heq : idx + (idx + D) / D = (idx + idx / D) + 1 := by
        rw [Nat.add_div_right _ hD]; omega
      rw [heq]; rfl
    | succ c =>
      simp only [dropLoop]
      cases idx with
      | zero =>
        have hdiv : (D - (c + 1)) / D = 0 := Nat.div_eq_of_lt (by omega)
        simp only [Nat.zero_add, hdiv, List.getElem?_cons_zero]
      | succ j =>
        simp only [List.getElem?_cons_succ]
        rw [ih c (by omega) j]
        have heq : j + 1 + (j + 1 + (D - (c + 1))) / D = (j + (j + (D - c)) / D) + 1 := by
          have : j + 1 + (D - (c + 1)) = j + (D - c) := by omega
          rw [this]; omega
        rw [heq]; rfl

def runSieve : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | k + 1, xs =>
    let prev := runSieve k xs
    match prev[k + 1]? with
    | some pv => dropLoop (pv - 1) (pv - 1) prev
    | none => []

def initSmall : List ℕ := (List.range 65).map (fun n => 2 * n + 1)

lemma runSieve_ok : ∀ k idx v, (runSieve k initSmall)[idx]? = some v → s k idx = v := by
  intro k
  induction k with
  | zero =>
    intro idx v hv
    simp only [runSieve, initSmall] at hv
    by_cases hlt : idx < 65
    · rw [List.getElem?_map, List.getElem?_range hlt] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      simp [s, hv]
    · rw [List.getElem?_eq_none (by simp; omega)] at hv
      simp at hv
  | succ k ih =>
    intro idx v hv
    simp only [runSieve] at hv
    cases hp : (runSieve k initSmall)[k + 1]? with
    | none => rw [hp] at hv; simp at hv
    | some pv =>
      rw [hp] at hv
      have hsk : s k (k + 1) = pv := ih (k + 1) pv hp
      have hpos : 0 < pv - 1 := by
        have := OMA.R_oeis_a000959_R2_H2_R2.s_ge_two_mul k (k + 1)
        omega
      rw [dropLoop_getElem? (pv - 1) hpos _ (pv - 1) le_rfl idx, Nat.sub_self, Nat.add_zero] at hv
      have hprev := ih (idx + idx / (pv - 1)) v hv
      simp only [s, hsk]
      exact hprev

def smallLucky : List ℕ :=
  [1, 3, 7, 9, 13, 15, 21, 25, 31, 33, 37, 43, 49, 51, 63, 67, 69, 73, 75, 79, 87, 93, 99, 105]

lemma smallLucky_eq : ∀ n < 24, lucky n = smallLucky.getD n 0 := by
  have htake : (runSieve 24 initSmall).take 24 = smallLucky := by decide
  have h25 : (runSieve 24 initSmall)[25]? = some 115 := by decide
  have hs25 : s 24 (24 + 1) = 115 := runSieve_ok 24 25 115 h25
  intro n hn
  have hget : (runSieve 24 initSmall)[n]? = some (smallLucky.getD n 0) := by
    have h1 : ((runSieve 24 initSmall).take 24)[n]? = (runSieve 24 initSmall)[n]? :=
      List.getElem?_take_of_lt hn
    rw [← h1, htake]
    have hsm : n < smallLucky.length := by simpa [smallLucky] using hn
    simp [List.getElem?_eq_getElem hsm, List.getD_eq_getElem?_getD]
  have hs := runSieve_ok 24 n _ hget
  rw [OMA.R_oeis_a000959_R2_H2_R2.lucky_eq_s_of_lt 24 n (by omega), hs]

def dList : List ℕ :=
  [2, 6, 8, 12, 14, 20, 24, 30, 32, 36, 42, 48, 50, 62, 66, 68, 72, 74, 78, 86, 92, 98, 104]

lemma d_eq_dList (k : ℕ) (hk : k < 23) : d k = dList.getD k 0 := by
  rw [d_eq_lucky_sub_one, smallLucky_eq (k + 1) (by omega)]
  have : ∀ j < 23, smallLucky.getD (j + 1) 0 - 1 = dList.getD j 0 := by decide
  exact this k hk

def Pfast : ℕ → ℚ
  | 0 => 1
  | k + 1 => Pfast k * ((dList.getD k 0 + 1 : ℕ) : ℚ) / ((dList.getD k 0 : ℕ) : ℚ)

def Tfast : ℕ → ℚ
  | 0 => Pfast 0
  | r + 1 => Tfast r + Pfast (r + 1)

lemma P_eq_Pfast (k : ℕ) (hk : k ≤ 23) : P k = Pfast k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [P, Pfast, p, d_eq_dList k (by omega), ih (by omega)]

lemma T_eq_Tfast (r : ℕ) (hr : r ≤ 22) : T r = Tfast r := by
  induction r with
  | zero => simp [T, Tfast, P_eq_Pfast 0 (by decide)]
  | succ r ih =>
    unfold T
    rw [Finset.sum_range_succ]
    change T r + P (r + 1) = Tfast r + Pfast (r + 1)
    rw [ih (by omega), P_eq_Pfast (r + 1) (by omega)]

lemma hT1 : T 1 ≤ 3 := by rw [T_eq_Tfast 1 (by decide)]; norm_num [Tfast, Pfast, dList]
lemma hPT1 : P 2 + T 1 ≤ 5 := by
  rw [P_eq_Pfast 2 (by decide), T_eq_Tfast 1 (by decide)]; norm_num [Tfast, Pfast, dList]
lemma hT3 : T 3 ≤ 7 := by rw [T_eq_Tfast 3 (by decide)]; norm_num [Tfast, Pfast, dList]
lemma hPT3 : P 4 + T 3 ≤ 9 := by
  rw [P_eq_Pfast 4 (by decide), T_eq_Tfast 3 (by decide)]; norm_num [Tfast, Pfast, dList]
lemma hT6 : T 6 ≤ 14 := by rw [T_eq_Tfast 6 (by decide)]; norm_num [Tfast, Pfast, dList]
lemma hPT6 : P 7 + T 6 ≤ 16 := by
  rw [P_eq_Pfast 7 (by decide), T_eq_Tfast 6 (by decide)]; norm_num [Tfast, Pfast, dList]
lemma hT12 : T 12 ≤ 30 := by rw [T_eq_Tfast 12 (by decide)]; norm_num [Tfast, Pfast, dList]
lemma hPT12 : P 13 + T 12 ≤ 33 := by
  rw [P_eq_Pfast 13 (by decide), T_eq_Tfast 12 (by decide)]; norm_num [Tfast, Pfast, dList]
lemma hT22 : T 22 ≤ 61 := by rw [T_eq_Tfast 22 (by decide)]; norm_num [Tfast, Pfast, dList]
lemma hPT22 : P 23 + T 22 ≤ 64 := by
  rw [P_eq_Pfast 23 (by decide), T_eq_Tfast 22 (by decide)]; norm_num [Tfast, Pfast, dList]

lemma fixed_pivot_step (i r dr Tu PTu : ℕ) (hri : r ≤ i)
    (hdr : d r = dr) (hT : T r ≤ (Tu : ℚ)) (hPT : P (r + 1) + T r ≤ (PTu : ℚ))
    (hdr_pos : 0 < dr)
    (hquad : (lucky i).sqrt ^ 2 + 2 * (lucky i).sqrt + 2 * Tu + 2 * dr * PTu ≤
      dr * (4 * (lucky i).sqrt + 10)) :
    lucky (i + 1) - lucky i ≤ 4 * (lucky i).sqrt + 10 := by
  have hm := master_gap_bound i r hri
  rw [hdr] at hm
  have hdr_q : (0 : ℚ) < dr := by exact_mod_cast hdr_pos
  have ha0_le : 2 * ((lucky i - 1) / 2) ≤ (lucky i).sqrt ^ 2 + 2 * (lucky i).sqrt := by
    have hlt := Nat.lt_succ_sqrt (lucky i)
    rw [Nat.succ_eq_add_one] at hlt
    have hexp : ((lucky i).sqrt + 1) * ((lucky i).sqrt + 1) =
        (lucky i).sqrt ^ 2 + 2 * (lucky i).sqrt + 1 := by ring
    have hdiv : 2 * ((lucky i - 1) / 2) ≤ lucky i - 1 := Nat.mul_div_le (lucky i - 1) 2
    omega
  have h1 : (((lucky i - 1) / 2 : ℕ) : ℚ) / (dr : ℚ) + T r / (dr : ℚ) + P (r + 1) + T r ≤
      ((((lucky i - 1) / 2 : ℕ) : ℚ) + (Tu : ℚ)) / (dr : ℚ) + (PTu : ℚ) := by
    have hTdiv : T r / (dr : ℚ) ≤ (Tu : ℚ) / (dr : ℚ) := div_le_div_of_nonneg_right hT hdr_q.le
    rw [add_div]
    linarith
  have h2 : 2 * (((((lucky i - 1) / 2 : ℕ) : ℚ) + (Tu : ℚ)) / (dr : ℚ) + (PTu : ℚ)) ≤
      ((4 * (lucky i).sqrt + 10 : ℕ) : ℚ) := by
    have hnum : (2 * ((lucky i - 1) / 2) + 2 * Tu + 2 * dr * PTu : ℕ) ≤
        dr * (4 * (lucky i).sqrt + 10) := by omega
    have hnum_q : (2 : ℚ) * (((lucky i - 1) / 2 : ℕ) : ℚ) + 2 * (Tu : ℚ) +
        2 * (dr : ℚ) * (PTu : ℚ) ≤ (dr : ℚ) * ((4 * (lucky i).sqrt + 10 : ℕ) : ℚ) := by
      exact_mod_cast hnum
    have heq : 2 * (((((lucky i - 1) / 2 : ℕ) : ℚ) + (Tu : ℚ)) / (dr : ℚ) + (PTu : ℚ)) =
        (2 * (((lucky i - 1) / 2 : ℕ) : ℚ) + 2 * (Tu : ℚ) + 2 * (dr : ℚ) * (PTu : ℚ)) /
          (dr : ℚ) := by
      field_simp [hdr_q.ne']
    rw [heq]
    exact (div_le_iff₀ hdr_q).mpr (by linarith)
  have hfinal : ((lucky (i + 1) - lucky i : ℕ) : ℚ) ≤ ((4 * (lucky i).sqrt + 10 : ℕ) : ℚ) := by
    linarith
  exact_mod_cast hfinal

lemma lucky_strictMono_all : StrictMono lucky :=
  strictMono_nat_of_lt_succ OMA.R_oeis_a000959_R2_H2_R2.lucky_strictMono

lemma lucky_ge_pivot {i k : ℕ} (hsq : lucky k < (lucky i).sqrt * (lucky i).sqrt) : k ≤ i := by
  by_contra! hlt
  have h1 : lucky i ≤ lucky k := lucky_strictMono_all.monotone (Nat.le_of_lt hlt)
  have h2 : (lucky i).sqrt * (lucky i).sqrt ≤ lucky i := Nat.sqrt_le (lucky i)
  omega

lemma ten_gap_le_three_X (X : ℕ) (hX : 241 ≤ X) :
    10 * (4 * (X + 1).sqrt + 10) ≤ 3 * X := by
  set sX := (X + 1).sqrt
  have hsX2 : sX * sX ≤ X + 1 := Nat.sqrt_le _
  have hsX_ge : 15 ≤ sX := Nat.le_sqrt.mpr (by omega)
  nlinarith

lemma strong_ind_arith (a0 dr X sq : ℕ) (Tr Pr : ℚ)
    (hDr : 0 < dr) (hX : 241 ≤ X) (hsq : 382 ≤ sq)
    (hdr_le : dr ≤ X) (hdr_lb : 7 * X ≤ 10 * dr)
    (ha0_ub : 4 * a0 < 5 * ((X + 1) * (X + 1)))
    (hX2_ub : 5 * (X * X) < 2 * ((sq + 1) * (sq + 1)))
    (hPT : Pr + Tr ≤ (5 / 4 : ℚ) * (dr : ℚ)) (hPr : 0 < Pr) :
    2 * (((a0 : ℚ) / (dr : ℚ)) + Tr / (dr : ℚ) + Pr + Tr) ≤ ((4 * sq + 10 : ℕ) : ℚ) := by
  have hDr_pos : (0 : ℚ) < dr := by exact_mod_cast hDr
  have hXq : (241 : ℚ) ≤ (X : ℚ) := by exact_mod_cast hX
  have hsq_q : (382 : ℚ) ≤ (sq : ℚ) := by exact_mod_cast hsq
  have hdr_le_q : (dr : ℚ) ≤ (X : ℚ) := by exact_mod_cast hdr_le
  have hTr_div : Tr / (dr : ℚ) ≤ 5 / 4 := (div_le_iff₀ hDr_pos).mpr (by linarith)
  have ha0_div : (a0 : ℚ) / (dr : ℚ) ≤ (10 * (a0 : ℚ)) / (7 * (X : ℚ)) := by
    have hlb_q : (7 : ℚ) * (X : ℚ) ≤ 10 * (dr : ℚ) := by exact_mod_cast hdr_lb
    rw [div_le_div_iff₀ hDr_pos (by positivity)]
    nlinarith
  have ha0_ub_X : (4 : ℚ) * (a0 : ℚ) ≤ 5 * ((X : ℚ) + 1) ^ 2 := by
    have hq : (4 : ℚ) * (a0 : ℚ) < 5 * (((X + 1) * (X + 1) : ℕ) : ℚ) := by exact_mod_cast ha0_ub
    push_cast at hq
    linarith
  have hX2_ub_sq : (5 : ℚ) * (X : ℚ) ^ 2 ≤ 2 * ((sq : ℚ) + 1) ^ 2 := by
    have hq : (5 : ℚ) * ((X * X : ℕ) : ℚ) < 2 * (((sq + 1) * (sq + 1) : ℕ) : ℚ) := by
      exact_mod_cast hX2_ub
    push_cast at hq
    linarith
  have hterm1 : (10 * (a0 : ℚ)) / (7 * (X : ℚ)) ≤ (25 / 14 : ℚ) * (X : ℚ) + 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlin_X : 2 * (((a0 : ℚ) / (dr : ℚ)) + Tr / (dr : ℚ) + Pr + Tr) ≤
      (85 / 14 : ℚ) * (X : ℚ) + 21 / 2 := by
    linarith
  have hX_vs_sq : (85 / 14 : ℚ) * (X : ℚ) + 21 / 2 ≤ 4 * (sq : ℚ) + 10 := by
    have hsq_ineq : (85 * (X : ℚ)) ^ 2 ≤ (56 * (sq : ℚ) - 7) ^ 2 := by nlinarith
    nlinarith
  push_cast
  linarith

lemma lucky_gap_bound_all : ∀ i : ℕ, lucky (i + 1) - lucky i ≤ 4 * (lucky i).sqrt + 10 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : lucky 0 = 1 := smallLucky_eq 0 (by decide)
      have h1 : lucky 1 = 3 := smallLucky_eq 1 (by decide)
      rw [h0, h1]; decide
    set sq := (lucky i).sqrt
    have hsq_pos : 1 ≤ sq := by
      have : 1 ≤ lucky i := by
        have := OMA.R_oeis_a000959_R2_H2_R2.s_ge_two_mul i i
        unfold lucky; omega
      exact Nat.le_sqrt.mpr (by omega)
    by_cases hs1 : sq ≤ 21
    · exact fixed_pivot_step i 1 6 3 5 (by omega) (d_eq_dList 1 (by decide)) hT1 hPT1
        (by decide) (by nlinarith)
    by_cases hs3 : sq ≤ 43
    · have h3i : 3 ≤ i := lucky_ge_pivot (by
        have hL3 : lucky 3 = 9 := smallLucky_eq 3 (by decide)
        change lucky 3 < sq * sq; rw [hL3]; nlinarith)
      exact fixed_pivot_step i 3 12 7 9 h3i (d_eq_dList 3 (by decide)) hT3 hPT3
        (by decide) (by nlinarith)
    by_cases hs6 : sq ≤ 87
    · have h6i : 6 ≤ i := lucky_ge_pivot (by
        have hL6 : lucky 6 = 21 := smallLucky_eq 6 (by decide)
        change lucky 6 < sq * sq; rw [hL6]; nlinarith)
      exact fixed_pivot_step i 6 24 14 16 h6i (d_eq_dList 6 (by decide)) hT6 hPT6
        (by decide) (by nlinarith)
    by_cases hs12 : sq ≤ 182
    · have h12i : 12 ≤ i := lucky_ge_pivot (by
        have hL12 : lucky 12 = 49 := smallLucky_eq 12 (by decide)
        change lucky 12 < sq * sq; rw [hL12]; nlinarith)
      exact fixed_pivot_step i 12 50 30 33 h12i (d_eq_dList 12 (by decide)) hT12 hPT12
        (by decide) (by nlinarith)
    by_cases hs22 : sq ≤ 381
    · have h22i : 22 ≤ i := lucky_ge_pivot (by
        have hL22 : lucky 22 = 99 := smallLucky_eq 22 (by decide)
        change lucky 22 < sq * sq; rw [hL22]; nlinarith)
      exact fixed_pivot_step i 22 104 61 64 h22i (d_eq_dList 22 (by decide)) hT22 hPT22
        (by decide) (by nlinarith)
    -- Strong induction regime: sq ≥ 382, so lucky i ≥ 382^2 = 145924.
    have hsq_big : 382 ≤ sq := by omega
    have hsq2_le : sq * sq ≤ lucky i := Nat.sqrt_le (lucky i)
    have hlt_sq : lucky i < (sq + 1) * (sq + 1) := by
      have := Nat.lt_succ_sqrt (lucky i); rwa [Nat.succ_eq_add_one] at this
    set a0 := (lucky i - 1) / 2
    have hodd : lucky i % 2 = 1 := by
      unfold lucky; rw [s_eq_two_mul_a]; omega
    have ha0_eq : 2 * a0 + 1 = lucky i := by omega
    have ha0_big : 72961 ≤ a0 := by nlinarith
    set X := (4 * a0 / 5).sqrt
    have hX2_le : X * X ≤ 4 * a0 / 5 := Nat.sqrt_le _
    have hX2_lt : 4 * a0 / 5 < (X + 1) * (X + 1) := by
      have := Nat.lt_succ_sqrt (4 * a0 / 5); rwa [Nat.succ_eq_add_one] at this
    have hX_big : 241 ≤ X := Nat.le_sqrt.mpr (by omega)
    have hd22 : d 22 = 104 := d_eq_dList 22 (by decide)
    have h22_le_X : d 22 ≤ X := by omega
    have h22_lt_i : 22 < i := by
      have hL22 : lucky 22 = 99 := smallLucky_eq 22 (by decide)
      by_contra! hle
      have := lucky_strictMono_all.monotone hle
      nlinarith
    have hX_le_a0 : X ≤ 4 * a0 / 5 := (Nat.le_mul_self X).trans hX2_le
    have hdi_gt_X : X < d i := by
      rw [d_eq_lucky_sub_one]
      have hlt : lucky i < lucky (i + 1) := lucky_strictMono_all (Nat.lt_succ_self i)
      omega
    have hex : ∃ r, 22 ≤ r ∧ r < i ∧ d r ≤ X ∧ X < d (r + 1) := by
      have h22mem : 22 ∈ (Finset.range i).filter (fun k => d k ≤ X) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h22_lt_i, h22_le_X⟩
      have hset : ((Finset.range i).filter (fun k => d k ≤ X)).Nonempty := ⟨22, h22mem⟩
      let r := ((Finset.range i).filter (fun k => d k ≤ X)).max' hset
      have hrmem := Finset.max'_mem _ hset
      have hr_lt : r < i := Finset.mem_range.mp (Finset.mem_filter.mp hrmem).1
      have hdr_le : d r ≤ X := (Finset.mem_filter.mp hrmem).2
      have h22_le_r : 22 ≤ r := Finset.le_max' _ 22 h22mem
      have hdr1_gt : X < d (r + 1) := by
        by_cases hlast : r + 1 = i
        · rw [hlast]; exact hdi_gt_X
        · by_contra! hle
          have hmem' : r + 1 ∈ (Finset.range i).filter (fun k => d k ≤ X) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
          have := Finset.le_max' _ (r + 1) hmem'
          omega
      exact ⟨r, h22_le_r, hr_lt, hdr_le, hdr1_gt⟩
    obtain ⟨r, hr22, hri, hdr_le, hdr1_gt⟩ := hex
    have hr1_lt : r + 1 < i := by
      by_contra! hge
      have heq : r + 1 = i := by omega
      have h1 : d r = lucky i - 1 := by rw [d_eq_lucky_sub_one, heq]
      omega
    have hih_r : lucky (r + 2) - lucky (r + 1) ≤ 4 * (lucky (r + 1)).sqrt + 10 :=
      ih (r + 1) hr1_lt
    have hgap_d : d (r + 1) - d r ≤ 4 * (X + 1).sqrt + 10 := by
      have h1 : d r = lucky (r + 1) - 1 := d_eq_lucky_sub_one r
      have h2 : d (r + 1) = lucky (r + 2) - 1 := d_eq_lucky_sub_one (r + 1)
      have hlr1 : lucky (r + 1) ≤ X + 1 := by omega
      have hsq_le : (lucky (r + 1)).sqrt ≤ (X + 1).sqrt := Nat.sqrt_le_sqrt hlr1
      omega
    have hsqX : 10 * (4 * (X + 1).sqrt + 10) ≤ 3 * X := ten_gap_le_three_X X hX_big
    have hdr_lb : 7 * X ≤ 10 * d r := by omega
    have hm := master_gap_bound i r (by omega)
    have hPT := PT_le_five_fourths_d r (by omega)
    have harith := strong_ind_arith a0 (d r) X sq (T r) (P (r + 1))
      (d_pos r) hX_big hsq_big hdr_le hdr_lb
      (by omega) (by omega) hPT (P_pos (r + 1))
    have hfinal : ((lucky (i + 1) - lucky i : ℕ) : ℚ) ≤ ((4 * sq + 10 : ℕ) : ℚ) :=
      hm.trans harith
    exact_mod_cast hfinal

end LuckyGapProof

theorem OMA.solution : OMA.R_oeis_a000959_R2_H2_R2.H1 :=
  LuckyGapProof.lucky_gap_bound_all
