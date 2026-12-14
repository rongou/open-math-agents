import OMAReductions.R_oeis_a076213_R1_H2_R1

-- Step oeis-a076213.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a076213.R1.H2.R1
-- Credit: @MatEE404
-- H1 := summation by parts for the Recaman direction count, with error at most 2.
-- Proof: each step changes R by +-(k+1), and 2 a k - 1 = (R (k+1) - R k) / (k+1), so the identity
-- follows by induction. A second induction gives S n - n W n = R (n+1)/(n+1) + 2 W n - n - 1,
-- and the trivial bound R i <= i (i+1) / 2 puts every term of W in [0, 1/2], so the error lies
-- in [-(n+1)/n, 1/2].

namespace OMA.A076213H1

open OMA.S_oeis_a076213

def R (n : ℕ) : ℕ := (history n).headD 0

noncomputable def W (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, (R i : ℝ) / ((i : ℝ) * (i + 1))

lemma R_step (n : ℕ) : R (n + 1) = R n + (n + 1) ∨ R (n + 1) + (n + 1) = R n := by
  unfold R
  simp only [history, List.headD_cons]
  split_ifs with h
  · right
    omega
  · left
    rfl

lemma R_one : R 1 = 1 := by decide

lemma R_le (n : ℕ) : 2 * R n ≤ n * (n + 1) := by
  induction n with
  | zero => simp [R, history]
  | succ k ih =>
    rcases R_step k with h | h
    · rw [h]
      nlinarith
    · nlinarith

lemma a_real (k : ℕ) : (2 * (a k : ℝ) - 1) * ((k : ℝ) + 1) = (R (k + 1) : ℝ) - R k := by
  rcases R_step k with h | h
  · have hlt : (history k).headD 0 < (history (k + 1)).headD 0 := by
      change R k < R (k + 1)
      omega
    have ha : a k = 1 := by
      unfold a
      rw [if_pos hlt]
    rw [ha, h]
    push_cast
    ring
  · have hlt : ¬ (history k).headD 0 < (history (k + 1)).headD 0 := by
      change ¬ R k < R (k + 1)
      omega
    have ha : a k = 0 := by
      unfold a
      rw [if_neg hlt]
    have h' : (R (k + 1) : ℝ) + ((k : ℝ) + 1) = R k := by exact_mod_cast h
    rw [ha]
    push_cast
    linarith

lemma v_succ (n : ℕ) : (v (n + 1) : ℝ) = v n + 2 * (a (n + 1) : ℝ) - 1 := by
  unfold v s
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  ring

lemma v_zero : v 0 = 0 := by
  simp [v, s]

lemma W_zero : W 0 = 0 := by
  simp [W]

lemma W_succ (n : ℕ) : W (n + 1) = W n + (R (n + 1) : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  unfold W
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  ring_nf

lemma part1 (n : ℕ) : (v n : ℝ) + 1 = (R (n + 1) : ℝ) / ((n : ℝ) + 1) + W n := by
  induction n with
  | zero =>
    rw [v_zero, W_zero, R_one]
    norm_num
  | succ k ih =>
    rw [v_succ, W_succ]
    have e := a_real (k + 1)
    push_cast at e ⊢
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hx : 2 * (a (k + 1) : ℝ) - 1 = ((R (k + 1 + 1) : ℝ) - R (k + 1)) / ((k : ℝ) + 1 + 1) := by
      rw [eq_div_iff hk2.ne']
      exact e
    have hw : W k = (v k : ℝ) + 1 - (R (k + 1) : ℝ) / ((k : ℝ) + 1) := by linarith
    rw [hw, show (v k : ℝ) + 2 * (a (k + 1) : ℝ) - 1 + 1 = (v k : ℝ) + 1 + (2 * (a (k + 1) : ℝ) - 1)
      by ring, hx]
    field_simp
    ring

lemma part2 (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, (v k : ℝ)) - n * W n =
    (R (n + 1) : ℝ) / ((n : ℝ) + 1) + 2 * W n - n - 1 := by
  induction n with
  | zero =>
    rw [W_zero, R_one]
    simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), W_succ]
    have p1 := part1 (k + 1)
    rw [W_succ] at p1
    push_cast at p1 ⊢
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hs : (∑ x ∈ Finset.Icc 1 k, (v x : ℝ)) =
        k * W k + (R (k + 1) : ℝ) / ((k : ℝ) + 1) + 2 * W k - k - 1 := by linarith
    rw [hs]
    have hv : (v (k + 1) : ℝ) = (R (k + 1 + 1) : ℝ) / ((k : ℝ) + 1 + 1) + W k +
        (R (k + 1) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) - 1 := by linarith
    rw [hv]
    field_simp
    ring

lemma term_bound (i : ℕ) (hi : 1 ≤ i) :
    0 ≤ (R i : ℝ) / ((i : ℝ) * (i + 1)) ∧ (R i : ℝ) / ((i : ℝ) * (i + 1)) ≤ 1 / 2 := by
  have hpos : (0 : ℝ) < (i : ℝ) * (i + 1) := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hpos]
  have h := R_le i
  have h' : (2 : ℝ) * (R i : ℝ) ≤ (i : ℝ) * ((i : ℝ) + 1) := by exact_mod_cast h
  linarith

lemma W_bounds (n : ℕ) : 0 ≤ W n ∧ W n ≤ n / 2 := by
  constructor
  · unfold W
    apply Finset.sum_nonneg
    intro i hi
    exact (term_bound i (Finset.mem_Icc.mp hi).1).1
  · unfold W
    calc (∑ i ∈ Finset.Icc 1 n, (R i : ℝ) / ((i : ℝ) * (i + 1)))
        ≤ ∑ i ∈ Finset.Icc 1 n, (1 / 2 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          exact (term_bound i (Finset.mem_Icc.mp hi).1).2
      _ = n / 2 := by simp; ring

end OMA.A076213H1

open OMA.A076213H1 OMA.S_oeis_a076213 in
theorem OMA.solution : OMA.R_oeis_a076213_R1_H2_R1.H1 := by
  refine ⟨fun n => part1 n, ?_⟩
  intro n hn
  change |(∑ k ∈ Finset.Icc 1 n, (v k : ℝ)) / (n : ℝ) - W n| ≤ 2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have e := part2 n
  have hd : (∑ k ∈ Finset.Icc 1 n, (v k : ℝ)) / (n : ℝ) - W n =
      ((R (n + 1) : ℝ) / ((n : ℝ) + 1) + 2 * W n - n - 1) / n := by
    rw [← e]
    field_simp
  rw [hd]
  obtain ⟨w0, w1⟩ := W_bounds n
  have hr0 : 0 ≤ (R (n + 1) : ℝ) / ((n : ℝ) + 1) := by positivity
  have hr1 : (R (n + 1) : ℝ) / ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h := R_le (n + 1)
    have h' : (2 : ℝ) * (R (n + 1) : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) := by
      exact_mod_cast h
    nlinarith
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hnpos]
    nlinarith
  · rw [div_le_iff₀ hnpos]
    nlinarith
