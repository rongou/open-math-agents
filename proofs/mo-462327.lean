import OMAStatements.S_mo_462327

-- Elementary proof of Ramanujan's continued fraction for Hurwitz zeta(3, x + 1) (mo-462327)
-- via the exact 2x2 intertwining matrix for x -> x + 1 and telescoping.

open OMA.S_mo_462327 Filter Topology Finset

namespace OMA.Proof_mo_462327

private def vOf (x : ℝ) : ℝ := 2 * x * (x + 1)

private def P (v : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => b v (n + 1) * P v (n + 1) - ((n : ℝ) + 1) ^ 6 * P v n

private def Q (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => b v 0
  | n + 2 => b v (n + 1) * Q v (n + 1) - ((n : ℝ) + 1) ^ 6 * Q v n

private lemma b_decomp (v : ℝ) (n : ℕ) :
    b v n = (2 * (n : ℝ) + 1) * v + ((n : ℝ) + 1) ^ 3 + (n : ℝ) ^ 3 := by
  unfold b
  ring

-- 1. Strict lower bound T v n m > n^3 >= 0 for all v >= 0

private lemma T_gt_cube {v : ℝ} (hv : 0 ≤ v) :
    ∀ m n : ℕ, (n : ℝ) ^ 3 < T v n m := by
  intro m
  induction m with
  | zero =>
    intro n
    simp only [T, b_decomp]
    have h1 : 0 ≤ (2 * (n : ℝ) + 1) * v := by positivity
    have h2 : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
    linarith
  | succ m ih =>
    intro n
    simp only [T, b_decomp]
    have hnext : ((n + 1 : ℕ) : ℝ) ^ 3 < T v (n + 1) m := ih (n + 1)
    push_cast at hnext
    have hcpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
    have htpos : 0 < T v (n + 1) m := lt_trans hcpos hnext
    have hdiv : ((n : ℝ) + 1) ^ 6 / T v (n + 1) m < ((n : ℝ) + 1) ^ 3 := by
      rw [div_lt_iff₀ htpos]
      have hpow : ((n : ℝ) + 1) ^ 6 = ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 3 := by ring
      rw [hpow]
      exact mul_lt_mul_of_pos_left hnext hcpos
    have h1 : 0 ≤ (2 * (n : ℝ) + 1) * v := by positivity
    linarith

private lemma T_pos {v : ℝ} (hv : 0 ≤ v) (n m : ℕ) : 0 < T v n m := by
  have h1 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  exact lt_of_le_of_lt h1 (T_gt_cube hv m n)

-- 2. Positivity and growth bounds for Q v n

private lemma Q_step_ge {v : ℝ} (hv : 0 ≤ v) :
    ∀ n : ℕ, 0 < Q v n ∧ (((n : ℝ) + 1) ^ 3 + v) * Q v n ≤ Q v (n + 1) := by
  intro n
  induction n with
  | zero =>
    constructor
    · simp [Q]
    · simp [Q, b]
      linarith
  | succ n ih =>
    rcases ih with ⟨hqn, hstep⟩
    have hpos_fac : 0 < ((n : ℝ) + 1) ^ 3 + v := by positivity
    have hqn1 : 0 < Q v (n + 1) := lt_of_lt_of_le (mul_pos hpos_fac hqn) hstep
    refine ⟨hqn1, ?_⟩
    have hstep_weak : ((n : ℝ) + 1) ^ 3 * Q v n ≤ Q v (n + 1) := by nlinarith
    have hmul : ((n : ℝ) + 1) ^ 6 * Q v n ≤ ((n : ℝ) + 1) ^ 3 * Q v (n + 1) := by
      have hpow : ((n : ℝ) + 1) ^ 6 = ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 3 := by ring
      have hc : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by positivity
      rw [hpow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hstep_weak hc
    change (((n + 1 : ℕ) : ℝ) + 1) ^ 3 + v |> fun c => c * Q v (n + 1) ≤ Q v (n + 2)
    simp only [Q, b_decomp]
    push_cast
    have h2v : 0 ≤ (2 * (n : ℝ) + 2) * v * Q v (n + 1) := by positivity
    nlinarith

private lemma Q_pos {v : ℝ} (hv : 0 ≤ v) (n : ℕ) : 0 < Q v n :=
  (Q_step_ge hv n).1

private lemma Q_ge_fact_cube {v : ℝ} (hv : 0 ≤ v) :
    ∀ n : ℕ, (n.factorial : ℝ) ^ 3 ≤ Q v n := by
  intro n
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    have hstep := (Q_step_ge hv n).2
    have hqn := (Q_step_ge hv n).1
    have hfac : ((n + 1).factorial : ℝ) ^ 3 = ((n : ℝ) + 1) ^ 3 * (n.factorial : ℝ) ^ 3 := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have h1 : ((n : ℝ) + 1) ^ 3 * (n.factorial : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 * Q v n :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have h2 : ((n : ℝ) + 1) ^ 3 * Q v n ≤ (((n : ℝ) + 1) ^ 3 + v) * Q v n := by nlinarith
    linarith

private lemma Q_ge_one_add_v_fact_cube {v : ℝ} (hv : 0 ≤ v) :
    ∀ n : ℕ, 1 ≤ n → (1 + v) * (n.factorial : ℝ) ^ 3 ≤ Q v n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp [Q, b]
      linarith
    | succ k =>
      have hk := ih (by omega)
      have hstep := (Q_step_ge hv (k + 1)).2
      have hqk := (Q_step_ge hv (k + 1)).1
      have hfac : ((k + 2).factorial : ℝ) ^ 3 = ((k + 1 : ℕ) + 1 : ℝ) ^ 3 * ((k + 1).factorial : ℝ) ^ 3 := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hfac]
      have h1 : (1 + v) * (((k + 1 : ℕ) + 1 : ℝ) ^ 3 * ((k + 1).factorial : ℝ) ^ 3) =
          ((k + 1 : ℕ) + 1 : ℝ) ^ 3 * ((1 + v) * ((k + 1).factorial : ℝ) ^ 3) := by ring
      rw [h1]
      have h2 : ((k + 1 : ℕ) + 1 : ℝ) ^ 3 * ((1 + v) * ((k + 1).factorial : ℝ) ^ 3) ≤
          ((k + 1 : ℕ) + 1 : ℝ) ^ 3 * Q v (k + 1) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      have h3 : ((k + 1 : ℕ) + 1 : ℝ) ^ 3 * Q v (k + 1) ≤
          ((((k + 1 : ℕ) : ℝ) + 1) ^ 3 + v) * Q v (k + 1) := by nlinarith
      linarith

private def wPoly (n : ℕ) : ℝ := 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1

private lemma wPoly_pos (n : ℕ) : 0 < wPoly n := by
  unfold wPoly
  positivity

private lemma Q_step_ge_four {v : ℝ} (hv : 4 ≤ v) :
    ∀ n : ℕ, ((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * Q v n ≤ wPoly n * Q v (n + 1) := by
  have hv0 : 0 ≤ v := by linarith
  intro n
  induction n with
  | zero =>
    simp only [Q, b, wPoly]
    norm_num
    linarith
  | succ n ih =>
    have hqn1 : 0 < Q v (n + 1) := Q_pos hv0 (n + 1)
    have hbge : b 4 (n + 1) ≤ b v (n + 1) := by
      unfold b
      have hpos : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      nlinarith
    have hid :
        wPoly (n + 1) * b 4 (n + 1) - ((n : ℝ) + 1) ^ 3 * wPoly n =
          ((n : ℝ) + 2) ^ 3 * wPoly (n + 2) := by
      unfold wPoly b
      push_cast
      ring
    have hmul_lhs :
        ((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * Q v (n + 2) =
          ((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * b v (n + 1) * Q v (n + 1) -
            ((n : ℝ) + 1) ^ 6 * (((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * Q v n) := by
      simp only [Q]
      ring
    have hsub :
        ((n : ℝ) + 1) ^ 6 * (((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * Q v n) ≤
          ((n : ℝ) + 1) ^ 6 * (wPoly n * Q v (n + 1)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hge1 :
        ((n : ℝ) + 1) ^ 3 * (wPoly (n + 1) * b 4 (n + 1) - ((n : ℝ) + 1) ^ 3 * wPoly n) * Q v (n + 1) ≤
          ((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * Q v (n + 2) := by
      have hw1 : 0 < wPoly (n + 1) := wPoly_pos (n + 1)
      have hpos : 0 ≤ ((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * Q v (n + 1) := by positivity
      have hbw1 : b 4 (n + 1) * (((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * Q v (n + 1)) ≤
          b v (n + 1) * (((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * Q v (n + 1)) :=
        mul_le_mul_of_nonneg_right hbge hpos
      have hpow : ((n : ℝ) + 1) ^ 6 * (wPoly n * Q v (n + 1)) =
          ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) ^ 3 * wPoly n) * Q v (n + 1) := by ring
      linarith
    rw [hid] at hge1
    have hcpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
    have hfinal :
        ((n : ℝ) + 2) ^ 3 * wPoly (n + 2) * Q v (n + 1) ≤ wPoly (n + 1) * Q v (n + 2) := by
      nlinarith
    push_cast
    linarith

private lemma Q_ge_wPoly_fact_cube {v : ℝ} (hv : 4 ≤ v) :
    ∀ n : ℕ, wPoly n * (n.factorial : ℝ) ^ 3 ≤ Q v n := by
  intro n
  induction n with
  | zero =>
    simp [Q, wPoly]
  | succ n ih =>
    have hstep := Q_step_ge_four hv n
    have hw : 0 < wPoly n := wPoly_pos n
    have hfac : ((n + 1).factorial : ℝ) ^ 3 = ((n : ℝ) + 1) ^ 3 * (n.factorial : ℝ) ^ 3 := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have h1 :
        wPoly n * (wPoly (n + 1) * (((n : ℝ) + 1) ^ 3 * (n.factorial : ℝ) ^ 3)) =
          ((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * (wPoly n * (n.factorial : ℝ) ^ 3) := by ring
    have h2 :
        ((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * (wPoly n * (n.factorial : ℝ) ^ 3) ≤
          ((n : ℝ) + 1) ^ 3 * wPoly (n + 1) * Q v n := by
      have hw1 : 0 < wPoly (n + 1) := wPoly_pos (n + 1)
      exact mul_le_mul_of_nonneg_left ih (by positivity)
    have h3 : wPoly n * (wPoly (n + 1) * (((n : ℝ) + 1) ^ 3 * (n.factorial : ℝ) ^ 3)) ≤
        wPoly n * Q v (n + 1) := by linarith
    exact le_of_mul_le_mul_left h3 hw

-- 3. Continued fraction evaluation: 1 / T v 0 m = P v (m + 1) / Q v (m + 1)

private lemma tail_eval {v : ℝ} (hv : 0 ≤ v) :
    ∀ d k : ℕ, ∃ c : ℝ, 0 < c ∧
      P v (k + 1) * T v (k + 1) d - ((k : ℝ) + 1) ^ 6 * P v k = c * P v (k + d + 2) ∧
      Q v (k + 1) * T v (k + 1) d - ((k : ℝ) + 1) ^ 6 * Q v k = c * Q v (k + d + 2) := by
  intro d
  induction d with
  | zero =>
    intro k
    refine ⟨1, by norm_num, ?_, ?_⟩
    · simp only [T, P, one_mul]
      ring
    · simp only [T, Q, one_mul]
      ring
  | succ d ih =>
    intro k
    rcases ih (k + 1) with ⟨c', hc', hP', hQ'⟩
    have htpos : 0 < T v (k + 2) d := T_pos hv (k + 2) d
    have htne : T v (k + 2) d ≠ 0 := ne_of_gt htpos
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    refine ⟨c' / T v (k + 2) d, div_pos hc' htpos, ?_, ?_⟩
    · have hidx : k + 1 + d + 2 = k + (d + 1) + 2 := by omega
      rw [hidx] at hP'
      have hT : T v (k + 1) (d + 1) = b v (k + 1) - ((k : ℝ) + 2) ^ 6 / T v (k + 2) d := by
        simp only [T]
        push_cast
        ring
      rw [hT]
      have hP2 : P v (k + 2) = b v (k + 1) * P v (k + 1) - ((k : ℝ) + 1) ^ 6 * P v k := rfl
      have hP'2 : P v (k + 2) * T v (k + 2) d - ((k : ℝ) + 2) ^ 6 * P v (k + 1) =
          c' * P v (k + (d + 1) + 2) := by
        simpa [add_assoc, h11] using hP'
      field_simp [htne]
      rw [← hP'2, hP2]
      ring
    · have hidx : k + 1 + d + 2 = k + (d + 1) + 2 := by omega
      rw [hidx] at hQ'
      have hT : T v (k + 1) (d + 1) = b v (k + 1) - ((k : ℝ) + 2) ^ 6 / T v (k + 2) d := by
        simp only [T]
        push_cast
        ring
      rw [hT]
      have hQ2 : Q v (k + 2) = b v (k + 1) * Q v (k + 1) - ((k : ℝ) + 1) ^ 6 * Q v k := rfl
      have hQ'2 : Q v (k + 2) * T v (k + 2) d - ((k : ℝ) + 2) ^ 6 * Q v (k + 1) =
          c' * Q v (k + (d + 1) + 2) := by
        simpa [add_assoc, h11] using hQ'
      field_simp [htne]
      rw [← hQ'2, hQ2]
      ring

private lemma inv_T_eq_div {v : ℝ} (hv : 0 ≤ v) (m : ℕ) :
    1 / T v 0 m = P v (m + 1) / Q v (m + 1) := by
  cases m with
  | zero =>
    simp [T, P, Q]
  | succ d =>
    rcases tail_eval hv d 0 with ⟨c, hc, hP, hQ⟩
    have hP1 : P v 1 = 1 := rfl
    have hP0 : P v 0 = 0 := rfl
    have hQ1 : Q v 1 = b v 0 := rfl
    have hQ0 : Q v 0 = 1 := rfl
    simp only [zero_add, Nat.cast_zero, one_pow, hP1, hP0, hQ1, hQ0, one_mul, mul_zero, sub_zero,
      mul_one] at hP hQ
    have ht1 : 0 < T v 1 d := T_pos hv 1 d
    have ht0 : 0 < T v 0 (d + 1) := T_pos hv 0 (d + 1)
    have hqpos : 0 < Q v (d + 2) := Q_pos hv (d + 2)
    have hT0 : T v 0 (d + 1) = b v 0 - 1 / T v 1 d := by
      simp [T]
    have hT0_mul : T v 0 (d + 1) * T v 1 d = b v 0 * T v 1 d - 1 := by
      rw [hT0]
      field_simp [ne_of_gt ht1]
    have hcne : c ≠ 0 := ne_of_gt hc
    have hqne : Q v (d + 2) ≠ 0 := ne_of_gt hqpos
    have ht0ne : T v 0 (d + 1) ≠ 0 := ne_of_gt ht0
    rw [div_eq_div_iff ht0ne hqne, one_mul]
    have hkey : c * Q v (d + 2) = T v 0 (d + 1) * (c * P v (d + 2)) := by
      rw [← hP, ← hQ, hT0_mul]
    exact mul_left_cancel₀ hcne (by linarith)

-- 4. Determinant identity, telescoping series, convergence, and O(1/(1+v)) bound

private lemma det_PQ (v : ℝ) :
    ∀ n : ℕ, P v (n + 1) * Q v n - P v n * Q v (n + 1) = (n.factorial : ℝ) ^ 6 := by
  intro n
  induction n with
  | zero =>
    simp [P, Q]
  | succ n ih =>
    simp only [P, Q]
    have hfac : ((n + 1).factorial : ℝ) ^ 6 = ((n : ℝ) + 1) ^ 6 * (n.factorial : ℝ) ^ 6 := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, ← ih]
    ring

private noncomputable def term (v : ℝ) (j : ℕ) : ℝ :=
  (j.factorial : ℝ) ^ 6 / (Q v j * Q v (j + 1))

private lemma div_eq_sum_term {v : ℝ} (hv : 0 ≤ v) (m : ℕ) :
    P v (m + 1) / Q v (m + 1) = ∑ j ∈ range (m + 1), term v j := by
  induction m with
  | zero =>
    simp [P, Q, term]
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    unfold term
    have hq1 : Q v (m + 1) ≠ 0 := ne_of_gt (Q_pos hv (m + 1))
    have hq2 : Q v (m + 2) ≠ 0 := ne_of_gt (Q_pos hv (m + 2))
    have hdet := det_PQ v (m + 1)
    field_simp [hq1, hq2]
    linarith

private lemma term_nonneg {v : ℝ} (hv : 0 ≤ v) (j : ℕ) : 0 ≤ term v j := by
  unfold term
  have h1 : 0 < Q v j := Q_pos hv j
  have h2 : 0 < Q v (j + 1) := Q_pos hv (j + 1)
  positivity

private lemma term_le {v : ℝ} (hv : 0 ≤ v) (j : ℕ) :
    term v j ≤ (1 / (1 + v)) * (1 / ((j : ℝ) + 1) ^ 3) := by
  unfold term
  have hq0 : (j.factorial : ℝ) ^ 3 ≤ Q v j := Q_ge_fact_cube hv j
  have hq1 : (1 + v) * ((j + 1).factorial : ℝ) ^ 3 ≤ Q v (j + 1) :=
    Q_ge_one_add_v_fact_cube hv (j + 1) (by omega)
  have hfpos : (0 : ℝ) < (j.factorial : ℝ) ^ 3 := by positivity
  have h1v : (0 : ℝ) < 1 + v := by linarith
  have hprod :
      (1 + v) * ((j : ℝ) + 1) ^ 3 * (j.factorial : ℝ) ^ 6 ≤ Q v j * Q v (j + 1) := by
    have hfac : ((j + 1).factorial : ℝ) ^ 3 = ((j : ℝ) + 1) ^ 3 * (j.factorial : ℝ) ^ 3 := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hm : (j.factorial : ℝ) ^ 3 * ((1 + v) * ((j + 1).factorial : ℝ) ^ 3) ≤
        Q v j * Q v (j + 1) :=
      mul_le_mul hq0 hq1 (by positivity) (le_of_lt (Q_pos hv j))
    rw [hfac] at hm
    linarith
  have hden : 0 < Q v j * Q v (j + 1) := mul_pos (Q_pos hv j) (Q_pos hv (j + 1))
  have hden2 : 0 < (1 + v) * ((j : ℝ) + 1) ^ 3 := by positivity
  rw [one_div_mul_one_div, div_le_div_iff₀ hden hden2]
  linarith

private lemma summable_inv_cube : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 3) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 3)).mpr (by decide)
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun j => ?_
  push_cast
  rw [one_div]

private lemma summable_term {v : ℝ} (hv : 0 ≤ v) : Summable (term v) :=
  Summable.of_nonneg_of_le (term_nonneg hv) (term_le hv) (summable_inv_cube.mul_left _)

private noncomputable def CVal (x : ℝ) : ℝ := ∑' j : ℕ, term (vOf x) j

private lemma tendsto_PQ_CVal {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => P (vOf x) n / Q (vOf x) n) atTop (nhds (CVal x)) := by
  have hv : 0 ≤ vOf x := by unfold vOf; positivity
  have hsum : HasSum (term (vOf x)) (CVal x) := (summable_term hv).hasSum
  have ht := hsum.tendsto_sum_nat
  have hshift : Tendsto (fun m : ℕ => ∑ j ∈ range (m + 1), term (vOf x) j) atTop (nhds (CVal x)) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hconv : Tendsto (fun m : ℕ => P (vOf x) (m + 1) / Q (vOf x) (m + 1)) atTop (nhds (CVal x)) := by
    refine hshift.congr fun m => (div_eq_sum_term hv m).symm
  exact (tendsto_add_atTop_iff_nat 1).mp hconv

private lemma tendsto_inv_T_CVal {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun m : ℕ => 1 / T (vOf x) 0 m) atTop (nhds (CVal x)) := by
  have hv : 0 ≤ vOf x := by unfold vOf; positivity
  have h := (tendsto_PQ_CVal hx).comp (tendsto_add_atTop_nat 1)
  exact h.congr fun m => (inv_T_eq_div hv m).symm

private lemma CVal_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ CVal x := by
  have hv : 0 ≤ vOf x := by unfold vOf; positivity
  exact tsum_nonneg (term_nonneg hv)

private lemma CVal_le {x : ℝ} (hx : 0 ≤ x) :
    CVal x ≤ (1 / (1 + vOf x)) * ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 3 := by
  have hv : 0 ≤ vOf x := by unfold vOf; positivity
  unfold CVal
  calc
    ∑' j : ℕ, term (vOf x) j
      ≤ ∑' j : ℕ, (1 / (1 + vOf x)) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 3) :=
        (summable_term hv).tsum_le_tsum (term_le hv) (summable_inv_cube.mul_left _)
    _ = (1 / (1 + vOf x)) * ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 3 := tsum_mul_left

private lemma tendsto_CVal_add_nat_zero {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ => CVal (x + (N : ℝ))) atTop (nhds 0) := by
  set Z : ℝ := ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 3
  have hZ : 0 ≤ Z := tsum_nonneg fun j => by positivity
  have hupper : Tendsto (fun N : ℕ => (1 / (1 + vOf (x + (N : ℝ)))) * Z) atTop (nhds 0) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hsq : Tendsto (fun N : ℕ => (1 / (1 + vOf (x + (N : ℝ))))) atTop (nhds 0) := by
      refine squeeze_zero (fun N => ?_) (fun N => ?_) hinv
      · unfold vOf; positivity
      · rw [div_le_div_iff₀ (by unfold vOf; positivity) (by positivity)]
        unfold vOf
        nlinarith
    simpa using hsq.mul_const Z
  exact squeeze_zero (fun N => CVal_nonneg (by positivity)) (fun N => CVal_le (by positivity)) hupper

-- 5. Exact 2x2 intertwining matrix V_n(x) for x -> x + 1

private def AEnt (x : ℝ) (n : ℕ) : ℝ :=
  (x + 1 + (n : ℝ)) * ((x + 1) ^ 2 + (x + 1) * (n : ℝ) + (n : ℝ) ^ 2)

private def DEnt (x : ℝ) (n : ℕ) : ℝ :=
  (x + 1 - (n : ℝ)) * ((x + 1) ^ 2 - (x + 1) * (n : ℝ) + (n : ℝ) ^ 2)

private lemma intertwine_seq (x : ℝ) (u u' : ℕ → ℝ)
    (hu : ∀ n : ℕ, u (n + 2) = b (vOf x) (n + 1) * u (n + 1) - ((n : ℝ) + 1) ^ 6 * u n)
    (hu' : ∀ n : ℕ, u' (n + 2) = b (vOf (x + 1)) (n + 1) * u' (n + 1) - ((n : ℝ) + 1) ^ 6 * u' n)
    (h0 : (x + 1) ^ 3 * u' 0 = u 1 + DEnt x 1 * u 0)
    (h1 : (x + 1) ^ 3 * u' 1 = AEnt x 1 * u 1 - 1 ^ 6 * u 0) :
    ∀ n : ℕ,
      (x + 1) ^ 3 * u' n = u (n + 1) + DEnt x (n + 1) * u n ∧
      (x + 1) ^ 3 * u' (n + 1) = AEnt x (n + 1) * u (n + 1) - ((n : ℝ) + 1) ^ 6 * u n := by
  intro n
  induction n with
  | zero =>
    simpa using And.intro h0 h1
  | succ n ih =>
    rcases ih with ⟨ih0, ih1⟩
    constructor
    · have hrec := hu n
      have hpoly : AEnt x (n + 1) = b (vOf x) (n + 1) + DEnt x (n + 2) := by
        unfold AEnt DEnt b vOf
        push_cast
        ring
      rw [ih1, hrec, hpoly]
      ring
    · have hrec := hu n
      have hrec' := hu' n
      have h1_id :
          b (vOf (x + 1)) (n + 1) * AEnt x (n + 1) - ((n : ℝ) + 1) ^ 6 =
            AEnt x (n + 2) * b (vOf x) (n + 1) - ((n : ℝ) + 2) ^ 6 := by
        unfold AEnt b vOf
        push_cast
        ring
      have h2_id :
          b (vOf (x + 1)) (n + 1) + DEnt x (n + 1) = AEnt x (n + 2) := by
        unfold AEnt DEnt b vOf
        push_cast
        ring
      calc
        (x + 1) ^ 3 * u' (n + 2)
          = b (vOf (x + 1)) (n + 1) * ((x + 1) ^ 3 * u' (n + 1)) -
              ((n : ℝ) + 1) ^ 6 * ((x + 1) ^ 3 * u' n) := by rw [hrec']; ring
        _ = b (vOf (x + 1)) (n + 1) * (AEnt x (n + 1) * u (n + 1) - ((n : ℝ) + 1) ^ 6 * u n) -
              ((n : ℝ) + 1) ^ 6 * (u (n + 1) + DEnt x (n + 1) * u n) := by rw [ih0, ih1]
        _ = (b (vOf (x + 1)) (n + 1) * AEnt x (n + 1) - ((n : ℝ) + 1) ^ 6) * u (n + 1) -
              ((n : ℝ) + 1) ^ 6 * (b (vOf (x + 1)) (n + 1) + DEnt x (n + 1)) * u n := by ring
        _ = (AEnt x (n + 2) * b (vOf x) (n + 1) - ((n : ℝ) + 2) ^ 6) * u (n + 1) -
              ((n : ℝ) + 1) ^ 6 * AEnt x (n + 2) * u n := by rw [h1_id, h2_id]
        _ = AEnt x (n + 2) * (b (vOf x) (n + 1) * u (n + 1) - ((n : ℝ) + 1) ^ 6 * u n) -
              ((n : ℝ) + 2) ^ 6 * u (n + 1) := by ring
        _ = AEnt x (n + 2) * u (n + 2) - (((n + 1 : ℕ) : ℝ) + 1) ^ 6 * u (n + 1) := by
              rw [← hrec]; push_cast; ring

private lemma intertwine_Q (x : ℝ) (n : ℕ) :
    (x + 1) ^ 3 * Q (vOf (x + 1)) (n + 1) =
      AEnt x (n + 1) * Q (vOf x) (n + 1) - ((n : ℝ) + 1) ^ 6 * Q (vOf x) n := by
  refine (intertwine_seq x (Q (vOf x)) (Q (vOf (x + 1))) (fun _ => rfl) (fun _ => rfl) ?_ ?_ n).2
  · simp only [Q, b, vOf, DEnt]
    push_cast
    ring
  · simp only [Q, b, vOf, AEnt]
    push_cast
    ring

private lemma intertwine_Ptilde {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x + 1) ^ 3 * P (vOf (x + 1)) (n + 1) =
      AEnt x (n + 1) * (P (vOf x) (n + 1) - Q (vOf x) (n + 1) / (x + 1) ^ 3) -
        ((n : ℝ) + 1) ^ 6 * (P (vOf x) n - Q (vOf x) n / (x + 1) ^ 3) := by
  have hy : (x + 1) ^ 3 ≠ 0 := by positivity
  let u : ℕ → ℝ := fun k => P (vOf x) k - Q (vOf x) k / (x + 1) ^ 3
  have hu : ∀ k : ℕ, u (k + 2) = b (vOf x) (k + 1) * u (k + 1) - ((k : ℝ) + 1) ^ 6 * u k := by
    intro k
    dsimp [u]
    simp only [P, Q]
    ring
  refine (intertwine_seq x u (P (vOf (x + 1))) hu (fun _ => rfl) ?_ ?_ n).2
  · dsimp [u]
    simp only [P, Q, b, vOf, DEnt]
    field_simp [hy]
    ring
  · dsimp [u]
    simp only [P, Q, b, vOf, AEnt]
    field_simp [hy]
    ring

private lemma CVal_diff {x : ℝ} (hx : 0 ≤ x) :
    CVal x - CVal (x + 1) = 1 / (x + 1) ^ 3 := by
  have hv0 : 0 ≤ vOf x := by unfold vOf; positivity
  have hv1 : 4 ≤ vOf (x + 1) := by unfold vOf; nlinarith
  have hv1_nonneg : 0 ≤ vOf (x + 1) := by linarith
  have hypos : (0 : ℝ) < (x + 1) ^ 3 := by positivity
  have hy1 : (1 : ℝ) ≤ (x + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hdiff_eq : ∀ n : ℕ,
      P (vOf (x + 1)) (n + 1) / Q (vOf (x + 1)) (n + 1) -
        (P (vOf x) (n + 1) / Q (vOf x) (n + 1) - 1 / (x + 1) ^ 3) =
      (((n + 1).factorial : ℝ) ^ 6) /
        ((x + 1) ^ 3 * Q (vOf x) (n + 1) * Q (vOf (x + 1)) (n + 1)) := by
    intro n
    have hq0 : Q (vOf x) (n + 1) ≠ 0 := ne_of_gt (Q_pos hv0 (n + 1))
    have hq1 : Q (vOf (x + 1)) (n + 1) ≠ 0 := ne_of_gt (Q_pos hv1_nonneg (n + 1))
    have hyne : (x + 1) ^ 3 ≠ 0 := ne_of_gt hypos
    have hIQ := intertwine_Q x n
    have hIP := intertwine_Ptilde hx n
    have hdet := det_PQ (vOf x) n
    have hfac : ((n + 1).factorial : ℝ) ^ 6 = ((n : ℝ) + 1) ^ 6 * (n.factorial : ℝ) ^ 6 := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    field_simp [hq0, hq1, hyne]
    calc
      (x + 1) ^ 3 * P (vOf (x + 1)) (n + 1) * Q (vOf x) (n + 1) -
          Q (vOf (x + 1)) (n + 1) * ((x + 1) ^ 3 * P (vOf x) (n + 1) - Q (vOf x) (n + 1))
        = ((x + 1) ^ 3 * P (vOf (x + 1)) (n + 1)) * Q (vOf x) (n + 1) -
            (P (vOf x) (n + 1) - Q (vOf x) (n + 1) / (x + 1) ^ 3) *
              ((x + 1) ^ 3 * Q (vOf (x + 1)) (n + 1)) := by
            field_simp [hyne]
      _ = (AEnt x (n + 1) * (P (vOf x) (n + 1) - Q (vOf x) (n + 1) / (x + 1) ^ 3) -
            ((n : ℝ) + 1) ^ 6 * (P (vOf x) n - Q (vOf x) n / (x + 1) ^ 3)) * Q (vOf x) (n + 1) -
          (P (vOf x) (n + 1) - Q (vOf x) (n + 1) / (x + 1) ^ 3) *
            (AEnt x (n + 1) * Q (vOf x) (n + 1) - ((n : ℝ) + 1) ^ 6 * Q (vOf x) n) := by
            rw [hIP, hIQ]
      _ = ((n : ℝ) + 1) ^ 6 * (P (vOf x) (n + 1) * Q (vOf x) n - P (vOf x) n * Q (vOf x) (n + 1)) := by
            ring
      _ = ((n + 1).factorial : ℝ) ^ 6 := by rw [hdet, hfac]
  have herr_tendsto :
      Tendsto (fun n : ℕ =>
        (((n + 1).factorial : ℝ) ^ 6) /
          ((x + 1) ^ 3 * Q (vOf x) (n + 1) * Q (vOf (x + 1)) (n + 1))) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hinv
    · have hq0 := Q_pos hv0 (n + 1)
      have hq1 := Q_pos hv1_nonneg (n + 1)
      positivity
    · have hq0 : ((n + 1).factorial : ℝ) ^ 3 ≤ Q (vOf x) (n + 1) := Q_ge_fact_cube hv0 (n + 1)
      have hq1 : wPoly (n + 1) * ((n + 1).factorial : ℝ) ^ 3 ≤ Q (vOf (x + 1)) (n + 1) :=
        Q_ge_wPoly_fact_cube hv1 (n + 1)
      have hwge : ((n : ℝ) + 1) ≤ wPoly (n + 1) := by
        unfold wPoly
        push_cast
        nlinarith
      have hden_pos : 0 < (x + 1) ^ 3 * Q (vOf x) (n + 1) * Q (vOf (x + 1)) (n + 1) :=
        mul_pos (mul_pos hypos (Q_pos hv0 (n + 1))) (Q_pos hv1_nonneg (n + 1))
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have hprod :
          ((n : ℝ) + 1) * ((n + 1).factorial : ℝ) ^ 6 ≤
            Q (vOf x) (n + 1) * Q (vOf (x + 1)) (n + 1) := by
        have h1 : ((n : ℝ) + 1) * ((n + 1).factorial : ℝ) ^ 3 ≤
            wPoly (n + 1) * ((n + 1).factorial : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hwge (by positivity)
        have h2 : ((n + 1).factorial : ℝ) ^ 3 * (((n : ℝ) + 1) * ((n + 1).factorial : ℝ) ^ 3) ≤
            Q (vOf x) (n + 1) * Q (vOf (x + 1)) (n + 1) :=
          mul_le_mul hq0 (le_trans h1 hq1) (by positivity) (le_of_lt (Q_pos hv0 (n + 1)))
        linarith
      have h3 : Q (vOf x) (n + 1) * Q (vOf (x + 1)) (n + 1) ≤
          (x + 1) ^ 3 * Q (vOf x) (n + 1) * Q (vOf (x + 1)) (n + 1) := by
        have hpos : 0 ≤ Q (vOf x) (n + 1) * Q (vOf (x + 1)) (n + 1) :=
          le_of_lt (mul_pos (Q_pos hv0 (n + 1)) (Q_pos hv1_nonneg (n + 1)))
        nlinarith
      linarith
  have hlhs_tendsto :
      Tendsto (fun n : ℕ =>
        P (vOf (x + 1)) (n + 1) / Q (vOf (x + 1)) (n + 1) -
          (P (vOf x) (n + 1) / Q (vOf x) (n + 1) - 1 / (x + 1) ^ 3))
        atTop (nhds (CVal (x + 1) - (CVal x - 1 / (x + 1) ^ 3))) := by
    have h1 := (tendsto_PQ_CVal (by linarith : 0 ≤ x + 1)).comp (tendsto_add_atTop_nat 1)
    have h0 := (tendsto_PQ_CVal hx).comp (tendsto_add_atTop_nat 1)
    exact h1.sub (h0.sub tendsto_const_nhds)
  have heq_lim : CVal (x + 1) - (CVal x - 1 / (x + 1) ^ 3) = 0 :=
    tendsto_nhds_unique hlhs_tendsto (herr_tendsto.congr fun n => (hdiff_eq n).symm)
  linarith

-- 6. Telescoping in x gives CVal x = tsum_k 1 / (x + k + 1)^3

private lemma CVal_eq_hurwitz {x : ℝ} (hx : 0 ≤ x) :
    CVal x = ∑' k : ℕ, 1 / (x + ((k : ℝ) + 1)) ^ 3 := by
  have hpart : ∀ N : ℕ,
      ∑ k ∈ range N, (1 : ℝ) / (x + ((k : ℝ) + 1)) ^ 3 = CVal x - CVal (x + (N : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      have hstep := CVal_diff (by positivity : 0 ≤ x + (N : ℝ))
      have hcast : x + ((N + 1 : ℕ) : ℝ) = x + (N : ℝ) + 1 := by push_cast; ring
      have hden : x + ((N : ℝ) + 1) = x + (N : ℝ) + 1 := by ring
      rw [hcast, hden]
      linarith
  have htend :
      Tendsto (fun N : ℕ => ∑ k ∈ range N, (1 : ℝ) / (x + ((k : ℝ) + 1)) ^ 3)
        atTop (nhds (CVal x)) := by
    have h0 : Tendsto (fun N : ℕ => CVal x - CVal (x + (N : ℝ))) atTop (nhds (CVal x - 0)) :=
      tendsto_const_nhds.sub (tendsto_CVal_add_nat_zero hx)
    rw [sub_zero] at h0
    exact h0.congr fun N => (hpart N).symm
  have hsumm : Summable (fun k : ℕ => (1 : ℝ) / (x + ((k : ℝ) + 1)) ^ 3) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_inv_cube
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (k : ℝ) + 1 ≤ x + ((k : ℝ) + 1) := by linarith
    have hpow : ((k : ℝ) + 1) ^ 3 ≤ (x + ((k : ℝ) + 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hle 3
    linarith
  exact (tendsto_nhds_unique htend hsumm.hasSum.tendsto_sum_nat)

private lemma main_proof :
    ∀ x : ℝ, 0 ≤ x →
      Filter.Tendsto (fun m : ℕ => 1 / T (2 * x * (x + 1)) 0 m) Filter.atTop
        (nhds (∑' k : ℕ, 1 / (x + ((k : ℝ) + 1)) ^ 3)) := by
  intro x hx
  rw [← CVal_eq_hurwitz hx]
  exact tendsto_inv_T_CVal hx

end OMA.Proof_mo_462327

theorem OMA.solution : type_of% @OMA.S_mo_462327.main :=
  OMA.Proof_mo_462327.main_proof
