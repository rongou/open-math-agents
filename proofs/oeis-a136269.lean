import OMAStatements.S_oeis_a136269

/-!
The correction to the trapezoid estimate is bounded by a telescoping difference
of inverse squares. A bound of 1/4 on the total correction suffices for the floor.
-/

namespace A136269Proof

noncomputable def c (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)

noncomputable def S (N : ℕ) : ℝ := ∑ i ∈ Finset.Icc (1 : ℕ) N, (i : ℝ) ^ ((1 : ℝ) / 3)

lemma c_cube (N : ℕ) : c N ^ 3 = N := by
  unfold c
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

lemma c_nonneg (N : ℕ) : 0 ≤ c N := Real.rpow_nonneg (Nat.cast_nonneg N) _

lemma c_one_le (N : ℕ) (hN : 1 ≤ N) : 1 ≤ c N := by
  unfold c
  exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

lemma c_of_cube (M : ℕ) : c (M ^ 3) = M := by
  have h1 := c_cube (M ^ 3)
  have h2 := c_nonneg (M ^ 3)
  have h3 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  push_cast at h1
  exact (pow_left_inj₀ h2 h3 (by norm_num)).mp h1

lemma step (a b : ℝ) (hb : 1 ≤ b) (hab : a ^ 3 = b ^ 3 + 1) :
    0 ≤ 3 / 4 * (a ^ 4 - b ^ 4) + (a - b) / 2 - a ∧
    3 / 4 * (a ^ 4 - b ^ 4) + (a - b) / 2 - a ≤ 1 / 4 * (1 / b ^ 2 - 1 / a ^ 2) := by
  have hlt : b < a := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.1 (show b ^ 3 < a ^ 3 by linarith)
  have hb0 : 0 < b := by linarith
  have ha0 := hb0.trans hlt
  have hd := sub_nonneg.mpr hlt.le
  have key : 3 / 4 * (a ^ 4 - b ^ 4) + (a - b) / 2 - a = (a - b) ^ 3 * (a + b) / 4 := by
    linear_combination (a + b) / 2 * hab
  have h : (a - b) * (a * b) ≤ 1 := calc
    _ ≤ (a - b) * (a^2 + a*b + b^2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg a, sq_nonneg b]) hd
    _ = 1 := by linear_combination hab
  rw [key]
  refine ⟨by positivity, ?_⟩
  calc
    _ = ((a-b)*(a+b)/(a*b)^2/4) * ((a-b)*(a*b))^2 := by field_simp
    _ ≤ ((a-b)*(a+b)/(a*b)^2/4) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h) (by positivity)
    _ = _ := by field_simp; ring

lemma bounds (N : ℕ) (hN : 1 ≤ N) :
    3 / 4 * c N ^ 4 + c N / 2 - 1 / 4 - 1 / 4 * (1 - 1 / c N ^ 2) ≤ S N ∧
    S N ≤ 3 / 4 * c N ^ 4 + c N / 2 - 1 / 4 := by
  induction N, hN using Nat.le_induction with
  | base =>
    norm_num [c, S]
  | succ N hN ih =>
    have hS : S (N + 1) = S N + c (N + 1) := by
      unfold S c
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hab : c (N + 1) ^ 3 = c N ^ 3 + 1 := by
      rw [c_cube, c_cube]
      push_cast
      ring
    obtain ⟨s1, s2⟩ := step (c (N + 1)) (c N) (c_one_le N hN) hab
    obtain ⟨i1, i2⟩ := ih
    rw [hS]
    constructor <;> linarith

theorem floor_formula (j : ℕ) :
    ⌊S (10 ^ (3 * (j + 1)))⌋ = 7500 * 10 ^ (4 * j) + 5 * 10 ^ j - 1 := by
  have hN : (10 : ℕ) ^ (3 * (j + 1)) = (10 ^ (j + 1)) ^ 3 := by ring
  rw [hN]
  have hc : c ((10 ^ (j + 1)) ^ 3) = 10 * 10 ^ j := by
    rw [c_of_cube]
    push_cast
    ring
  have hpos : 1 ≤ (10 ^ (j + 1)) ^ 3 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num))
  obtain ⟨b1, b2⟩ := bounds _ hpos
  rw [hc] at b1 b2
  have hinv : 1 / (10 * (10 : ℝ) ^ j) ^ 2 ≥ 0 := by positivity
  have e4 : (10 * (10 : ℝ) ^ j) ^ 4 = 10000 * 10 ^ (4 * j) := by ring
  rw [e4] at b1 b2
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

end A136269Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a136269.main := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show OMA.S_oeis_a136269.a (3 * (j + 1)) = _ from A136269Proof.floor_formula j, Nat.add_sub_cancel]
  push_cast
  ring
