import OMAStatements.S_mo_484780

open OMA.S_mo_484780

namespace OMA.P_mo_484780

def ei (k : ℕ) : ℤ := if k.Prime then 5 else 1

noncomputable def e (k : ℕ) : ℝ := (ei k : ℝ)

lemma e_ge (k : ℕ) : 1 ≤ e k := by
  unfold e ei; split_ifs <;> norm_num

lemma e_le (k : ℕ) : e k ≤ 5 := by
  unfold e ei; split_ifs <;> norm_num

lemma geo_summ : Summable (fun j : ℕ => (1/8 : ℝ) ^ j) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma geo_sum : ∑' j : ℕ, (1/8 : ℝ) ^ j = 8/7 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma summ (n : ℕ) : Summable (fun j : ℕ => e (n + j) * (1/8 : ℝ) ^ j) := by
  apply Summable.of_nonneg_of_le (fun j => by
    have := e_ge (n + j); positivity) (fun j => ?_) (geo_summ.mul_left 5)
  have := e_le (n + j)
  have : (0:ℝ) ≤ (1/8) ^ j := by positivity
  nlinarith

noncomputable def S (n : ℕ) : ℝ := ∑' j : ℕ, e (n + j) * (1/8 : ℝ) ^ j

lemma S_rec (n : ℕ) : S n = e n + S (n + 1) / 8 := by
  unfold S
  have h : ∑' b : ℕ, e (n + (b + 1)) * (1/8 : ℝ) ^ (b + 1)
      = (∑' j : ℕ, e (n + 1 + j) * (1/8 : ℝ) ^ j) * (1/8) := by
    rw [← tsum_mul_right]
    congr 1
    ext j
    rw [show n + (j + 1) = n + 1 + j by ring, pow_succ]
    ring
  rw [(summ n).tsum_eq_zero_add, h, add_zero, pow_zero, mul_one]
  ring

lemma S_ge (n : ℕ) : 8/7 ≤ S n := by
  unfold S
  rw [← geo_sum]
  apply Summable.tsum_le_tsum _ geo_summ (summ n)
  intro j
  have := e_ge (n + j)
  have : (0:ℝ) ≤ (1/8) ^ j := by positivity
  nlinarith

lemma S_le (n : ℕ) : S n ≤ 40/7 := by
  unfold S
  have : (40/7 : ℝ) = ∑' j : ℕ, 5 * (1/8 : ℝ) ^ j := by
    rw [tsum_mul_left, geo_sum]; norm_num
  rw [this]
  apply Summable.tsum_le_tsum _ (summ n) (geo_summ.mul_left 5)
  intro j
  have := e_le (n + j)
  have : (0:ℝ) ≤ (1/8) ^ j := by positivity
  nlinarith

noncomputable def a : ℝ := S 0 / 8

lemma decomp (n : ℕ) : ∃ N : ℤ, (8 : ℝ) ^ n * a = N + S n / 8 := by
  induction n with
  | zero => exact ⟨0, by simp [a]⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨8 * N + ei n, ?_⟩
    have h := S_rec n
    rw [pow_succ, mul_comm _ (8:ℝ), mul_assoc, hN]
    push_cast
    rw [h]
    unfold e
    ring

lemma pp_eq_zero (x : ℝ) : positivePart x = 0 ↔ x ≤ 0 := by
  unfold positivePart
  rw [Real.sqrt_sq_eq_abs]
  constructor
  · intro h
    by_contra hx
    have hx := lt_of_not_ge hx
    rw [abs_of_pos hx] at h
    linarith
  · intro h
    rw [abs_of_nonpos h]
    ring

lemma pp_nonneg (x : ℝ) : 0 ≤ positivePart x := by
  unfold positivePart
  rw [Real.sqrt_sq_eq_abs]
  have := neg_abs_le x
  linarith

lemma sin_key (n : ℕ) :
    Real.sin (2 * Real.pi * (8 : ℝ) ^ n * a) ≤ 0 ↔ n.Prime := by
  obtain ⟨N, hN⟩ := decomp n
  have harg : 2 * Real.pi * (8 : ℝ) ^ n * a
      = 2 * Real.pi * (S n / 8) + N * (2 * Real.pi) := by
    rw [mul_assoc, hN]; ring
  rw [harg, Real.sin_add_int_mul_two_pi]
  have hr := S_rec n
  have h1 := S_ge (n + 1)
  have h2 := S_le (n + 1)
  have hpi := Real.pi_pos
  by_cases hp : n.Prime
  · have he : e n = 5 := by simp [e, ei, hp]
    simp only [hp, iff_true]
    have hs : Real.sin (2 * Real.pi * (S n / 8) - Real.pi) > 0 := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · rw [hr, he]; nlinarith
      · rw [hr, he]; nlinarith
    rw [Real.sin_sub_pi] at hs
    linarith
  · have he : e n = 1 := by simp [e, ei, hp]
    simp only [hp, iff_false, not_le]
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hr, he]; nlinarith
    · rw [hr, he]; nlinarith

end OMA.P_mo_484780

open OMA.P_mo_484780 in
theorem OMA.solution : type_of% @OMA.S_mo_484780.main := by
  refine ⟨a, fun z => ?_⟩
  unfold primeZero
  have h1 := pp_nonneg (Real.sin (2 * Real.pi * (8 : ℝ) ^ (z : ℝ) * a))
  have h2 := pp_nonneg (-(z : ℝ))
  rcases lt_or_ge z 0 with hz | hz
  · have hz' : (z : ℝ) < 0 := by exact_mod_cast hz
    have : positivePart (-(z : ℝ)) ≠ 0 := by
      rw [Ne, pp_eq_zero]; linarith
    constructor
    · intro h; exfalso; apply this; linarith
    · intro h; omega
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    have h0 : positivePart (-((n : ℤ) : ℝ)) = 0 := by
      rw [pp_eq_zero]; push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    rw [h0, add_zero, pp_eq_zero]
    have : ((n : ℤ) : ℝ) = (n : ℝ) := by push_cast; rfl
    rw [this, Real.rpow_natCast, sin_key]
    simp
