import OMAStatements.S_oeis_a005908

namespace OMA.P_oeis_a005908

open OMA.S_oeis_a005908 PowerSeries

private def A : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 4
  | n + 5 => 2 * A (n + 4) + A (n + 3) - A (n + 1) - A n

private def B : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 6
  | n + 5 => 2 * B (n + 4) + B (n + 3) - B (n + 1) - B n

private lemma AB_rel (n : ℕ) :
    A (n + 2) = B (n + 1) + B n ∧ B (n + 3) = B (n + 2) + B (n + 1) + A (n + 2) + A (n + 1) - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => exact ⟨rfl, rfl⟩
    | k + 5 =>
      have h4 := ih (k + 4) (by omega); have h3 := ih (k + 3) (by omega)
      have h1 := ih (k + 1) (by omega); have h0 := ih k (by omega)
      have hA3 : A (k + 7) = 2 * A (k + 6) + A (k + 5) - A (k + 3) - A (k + 2) := rfl
      have hA2 : A (k + 6) = 2 * A (k + 5) + A (k + 4) - A (k + 2) - A (k + 1) := rfl
      have hB3 : B (k + 8) = 2 * B (k + 7) + B (k + 6) - B (k + 4) - B (k + 3) := rfl
      have hB2 : B (k + 7) = 2 * B (k + 6) + B (k + 5) - B (k + 3) - B (k + 2) := rfl
      have hB1 : B (k + 6) = 2 * B (k + 5) + B (k + 4) - B (k + 2) - B (k + 1) := rfl
      have hB0 : B (k + 5) = 2 * B (k + 4) + B (k + 3) - B (k + 1) - B k := rfl
      exact ⟨by linarith, by linarith⟩

private noncomputable def d (n : ℕ) : ℝ := Real.goldenRatio * A n - B n - 1 / Real.sqrt 5
private noncomputable def Q (x y : ℝ) : ℝ := x ^ 2 + 3 / 2 * y ^ 2 + x * y

private lemma floor_A (n : ℕ) : ⌊Real.goldenRatio * (A n : ℝ)⌋ = B n := by
  cases n with
  | zero => simp [A, B]
  | succ k =>
    have hs1 : (21 / 10 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hsq]
    have hd_rec : ∀ m, d (m + 3) = Real.goldenConj * (d (m + 2) + d (m + 1)) := fun m => by
      have hA : (A (m + 3) : ℝ) = B (m + 2) + B (m + 1) := by exact_mod_cast (AB_rel (m + 1)).1
      have hB : (B (m + 3) : ℝ) = B (m + 2) + B (m + 1) + A (m + 2) + A (m + 1) - 1 := by exact_mod_cast (AB_rel m).2
      unfold d; rw [hA, hB, Real.goldenRatio, Real.goldenConj]
      field_simp [(by linarith : Real.sqrt 5 ≠ 0)]; ring_nf; rw [hsq, hsq3]; ring
    have hQ_step : ∀ x y, Q y (Real.goldenConj * (x + y)) ≤ Q x y := fun x y => by
      have hc2 : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
      have hcl : Real.goldenConj < -1 / 2 := by rw [Real.goldenConj]; linarith
      have hcg : -1 < Real.goldenConj := by rw [Real.goldenConj]; linarith
      have hid : Q x y - Q y (Real.goldenConj * (x + y)) =
          (1 / 2 + Real.goldenConj / 2) * x ^ 2 + (-Real.goldenConj / 2) * y ^ 2 +
          (-1 - 2 * Real.goldenConj) * (x + y) ^ 2 := by unfold Q; rw [mul_pow, hc2]; ring
      linarith [mul_nonneg (show 0 ≤ 1 / 2 + Real.goldenConj / 2 by linarith) (sq_nonneg x),
        mul_nonneg (show 0 ≤ -Real.goldenConj / 2 by linarith) (sq_nonneg y),
        mul_nonneg (show 0 ≤ -1 - 2 * Real.goldenConj by linarith) (sq_nonneg (x + y))]
    have hQ_le : ∀ m, Q (d (m + 1)) (d (m + 2)) ≤ Q (d 1) (d 2) := fun m => by
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [show m + 1 + 2 = m + 3 from rfl, hd_rec m, add_comm (d (m + 2)) (d (m + 1))]
        exact (hQ_step (d (m + 1)) (d (m + 2))).trans ih
    have hd1 : d 1 = (3 - Real.sqrt 5) / (2 * Real.sqrt 5) := by
      unfold d; simp only [A, B, Int.cast_one, mul_one, Real.goldenRatio]
      field_simp [(by linarith : Real.sqrt 5 ≠ 0)]; ring_nf; rw [hsq]; ring
    have hQ1 : Q (d 1) (d 2) = 7 / 2 * d 1 ^ 2 := by
      rw [show d 2 = d 1 by simp [d, A, B]]; unfold Q; ring
    have hlb : 5 / 6 * d (k + 1) ^ 2 ≤ Q (d (k + 1)) (d (k + 2)) := by
      unfold Q; nlinarith [sq_nonneg (d (k + 1) + 3 * d (k + 2))]
    have hdsq : d 1 ^ 2 = (3 - Real.sqrt 5) ^ 2 / 20 := by rw [hd1, div_pow, mul_pow, hsq]; ring
    have hlt : d (k + 1) ^ 2 < (1 / Real.sqrt 5) ^ 2 := by
      rw [div_pow, one_pow, hsq]; have := hQ_le k; nlinarith [show (3 - Real.sqrt 5) ^ 2 < (9 / 10 : ℝ) ^ 2 by nlinarith]
    have h2inv : 1 / Real.sqrt 5 + 1 / Real.sqrt 5 < 1 := by rw [← add_div, div_lt_one (by linarith)]; linarith
    have hdiff : Real.goldenRatio * (A (k + 1) : ℝ) - B (k + 1) = d (k + 1) + 1 / Real.sqrt 5 := by unfold d; ring
    rw [Int.floor_eq_iff]; constructor <;> nlinarith [show (0 : ℝ) < 1 / Real.sqrt 5 by positivity]

private lemma a_eq_A (n : ℕ) : a n = A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => rfl
    | k + 2 => rw [a, ih (k + 1) (by omega), ih k (by omega), floor_A (k + 1), floor_A k, (AB_rel k).1]

theorem main_proof : type_of% @OMA.S_oeis_a005908.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [a_eq_A, Nat.add_sub_cancel, show k + 5 - 1 = k + 4 by omega,
      show k + 5 - 2 = k + 3 by omega, show k + 5 - 4 = k + 1 by omega]; rfl
  · rw [show (X ^ 5 + X ^ 4 - X ^ 2 - 2 * X + 1) * PowerSeries.mk a =
        X ^ 5 * PowerSeries.mk a + X ^ 4 * PowerSeries.mk a - X ^ 2 * PowerSeries.mk a -
        X ^ 1 * PowerSeries.mk a - X ^ 1 * PowerSeries.mk a + PowerSeries.mk a by ring,
      show (X * (-X ^ 3 - X ^ 2 - X + 1) : PowerSeries ℤ) = -(X ^ 4) - X ^ 3 - X ^ 2 + X by ring]
    ext n
    simp only [map_add, map_sub, map_neg, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_mk, a_eq_A]
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | k + 5 =>
      have hrec : A (k + 5) = 2 * A (k + 4) + A (k + 3) - A (k + 1) - A k := rfl
      simp only [show ¬(k + 5 = 4) by omega, show ¬(k + 5 = 3) by omega,
        show ¬(k + 5 = 2) by omega, show ¬(k + 5 = 1) by omega,
        show 5 ≤ k + 5 by omega, show 4 ≤ k + 5 by omega, show 2 ≤ k + 5 by omega,
        show 1 ≤ k + 5 by omega, ite_true, ite_false,
        show k + 5 - 5 = k by omega, show k + 5 - 4 = k + 1 by omega,
        show k + 5 - 2 = k + 3 by omega, show k + 5 - 1 = k + 4 by omega]
      linarith

end OMA.P_oeis_a005908

theorem OMA.solution : type_of% @OMA.S_oeis_a005908.main := OMA.P_oeis_a005908.main_proof
