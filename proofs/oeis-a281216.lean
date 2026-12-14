import OMAStatements.S_oeis_a281216

/-!
Robert Price introduced the sequence, and Colin Barker conjectured its formulas.
Source: https://oeis.org/A281216
-/

namespace A281216Proof

open OMA.S_oeis_a281216 PowerSeries

private def q0 (x y : ℤ) : ℕ := x.natAbs + y.natAbs

private def q1 (n r : ℕ) : Prop :=
  r ≤ n ∧ if n % 2 = 0 then r % 4 = n % 4 else r % 2 = 1 ∨ r % 4 = (n - 1) % 4

private instance (n r : ℕ) : Decidable (q1 n r) := by
  unfold q1
  infer_instance

private theorem q2 (x y : ℤ) :
    q0 (x + 1) y = if 0 ≤ x then q0 x y + 1 else q0 x y - 1 := by
  unfold q0
  split_ifs with hx
  · have h := Int.natAbs_of_nonneg hx
    have h' := Int.natAbs_of_nonneg (show 0 ≤ x + 1 by omega)
    omega
  · have h := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have h' := Int.ofNat_natAbs_of_nonpos (show x + 1 ≤ 0 by omega)
    omega

private theorem q3 (x y : ℤ) :
    q0 (x - 1) y = if x ≤ 0 then q0 x y + 1 else q0 x y - 1 := by
  have h := q2 (-x) y
  rw [show -x + 1 = -(x - 1) by omega] at h
  simpa only [q0, Int.natAbs_neg, neg_nonneg] using h

private theorem q4 (x y : ℤ) :
    q0 x (y + 1) = if 0 ≤ y then q0 x y + 1 else q0 x y - 1 := by
  simpa [q0, Nat.add_comm] using q2 y x

private theorem q5 (x y : ℤ) :
    q0 x (y - 1) = if y ≤ 0 then q0 x y + 1 else q0 x y - 1 := by
  simpa [q0, Nat.add_comm] using q3 y x

private theorem q6 (n : ℕ) (x y : ℤ) :
    (decide (q1 n (q0 (x - 1) y)) || decide (q1 n (q0 (x + 1) y)) ||
      decide (q1 n (q0 x (y - 1))) || decide (q1 n (q0 x (y + 1)))) =
    decide (q1 n (q0 x y + 1) ∨ (0 < q0 x y ∧ q1 n (q0 x y - 1))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, q3, q2, q5, q4]
  by_cases hr : q0 x y = 0
  · have hz : x = 0 ∧ y = 0 := by simpa [q0] using hr
    obtain ⟨rfl, rfl⟩ := hz
    simp [q0]
  · have hp : 0 < q0 x y := by omega
    have hz : ¬ (x = 0 ∧ y = 0) := by
      intro h
      obtain ⟨rfl, rfl⟩ := h
      exact hr (by decide)
    simp only [hp, true_and]
    split_ifs <;> first | tauto | omega

private theorem q7 : ∀ c d e f g : Bool,
    (342 : ℕ).testBit (c.toNat + 2 * (d.toNat + e.toNat + f.toNat + g.toNat)) =
      Bool.xor c (d || e || f || g) := by decide

set_option maxHeartbeats 800000 in
private theorem q8 (n r : ℕ) :
    Bool.xor (decide (q1 n r))
      (decide (q1 n (r + 1) ∨ (0 < r ∧ q1 n (r - 1)))) =
      decide (q1 (n + 1) r) := by
  by_cases hc : q1 n r <;>
    by_cases hnear : q1 n (r + 1) ∨ (0 < r ∧ q1 n (r - 1)) <;>
    simp [hc, hnear, Bool.xor] <;> unfold q1 at * <;> split_ifs at * <;> omega

private theorem q9 (n : ℕ) (x y : ℤ) :
    state n x y = decide (q1 n (q0 x y)) := by
  induction n generalizing x y with
  | zero =>
      apply Bool.eq_iff_iff.mpr
      simp [state, q1, q0]
      intro hx hy
      simp [hx, hy]
  | succ n ih =>
      rw [state, q7]
      simp only [ih]
      rw [q6, q8]

private theorem q10 (n k : ℕ) : q1 (n + 2) (k + 2) ↔ q1 n k := by
  unfold q1
  split_ifs <;> omega

private theorem q11 (n k : ℕ) (hk : k ≤ 1) :
    q1 (n + 6) k ↔ q1 (n + 2) k := by
  unfold q1
  split_ifs <;> omega

private def q12 (n : ℕ) : ℕ :=
  (if q1 n 0 then 1 else 0) + (if q1 n 1 then 2 else 0)

private theorem q13 (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), if q1 n k then 2 ^ k else 0 := by
  unfold a
  have hr (k : ℕ) : q0 (-(k : ℤ)) 0 = k := by simp [q0]
  simp [q9, hr]

private theorem q14 (n : ℕ) : a (n + 2) = 4 * a n + q12 (n + 2) := by
  rw [q13 (n + 2), q13 n, Finset.sum_range_succ', Finset.sum_range_succ']
  have hterm (k : ℕ) :
      (if q1 (n + 2) (k + 1 + 1) then (2 : ℕ) ^ (k + 1 + 1) else 0) =
        4 * (if q1 n k then 2 ^ k else 0) := by
    rw [show k + 1 + 1 = k + 2 by omega]
    by_cases h : q1 n k
    · rw [if_pos ((q10 n k).2 h), if_pos h, pow_add]
      ring
    · have h' : ¬ q1 (n + 2) (k + 2) := fun hp => h ((q10 n k).1 hp)
      simp [h, h']
  simp only [hterm, ← Finset.mul_sum]
  norm_num [q12, Nat.add_assoc]
  exact Nat.add_comm _ _

private theorem q15 (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 4 * a (n - 2) + a (n - 4) - 4 * a (n - 6) := by
  let k := n - 6
  have hleft : (a (k + 6) : ℤ) = 4 * a (k + 4) + q12 (k + 6) := by
    exact_mod_cast q14 (k + 4)
  have hright : (a (k + 2) : ℤ) = 4 * a k + q12 (k + 2) := by
    exact_mod_cast q14 k
  have hlow : q12 (k + 6) = q12 (k + 2) := by
    simp [q12, q11 k 0 (by decide), q11 k 1 (by decide)]
  rw [hlow] at hleft
  have h : (a (k + 6) : ℤ) = 4 * a (k + 4) + a (k + 2) - 4 * a k := by
    linarith
  have hk₆ : k + 6 = n := by dsimp [k]; omega
  have hk₄ : k + 4 = n - 2 := by dsimp [k]; omega
  have hk₂ : k + 2 = n - 4 := by dsimp [k]; omega
  simpa only [hk₆, hk₄, hk₂] using h

private theorem q16 :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) *
      (1 + X ^ 2)) = 1 + 3 * X + 2 * X ^ 3 := by
  let A : ℤ⟦X⟧ := mk (fun n => (a n : ℤ))
  have hC (k : ℕ) : C (k : ℤ) = (k : ℤ⟦X⟧) := map_natCast C k
  have hc₂ : C (2 : ℤ) = (2 : ℤ⟦X⟧) := hC 2
  have hc₃ : C (3 : ℤ) = (3 : ℤ⟦X⟧) := hC 3
  have hc₄ : C (4 : ℤ) = (4 : ℤ⟦X⟧) := hC 4
  change A * _ = _
  have heq : A * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + X ^ 2)) =
      A - C 4 * (X ^ 2 * A) - X ^ 4 * A + C 4 * (X ^ 6 * A) := by
    rw [hc₄]
    ring
  rw [heq, ← hc₂, ← hc₃]
  ext n
  by_cases hn : 5 < n
  · have h₂ : 2 ≤ n := by omega
    have h₄ : 4 ≤ n := by omega
    have h₆ : 6 ≤ n := by omega
    have hn₀ : n ≠ 0 := by omega
    have hn₁ : n ≠ 1 := by omega
    have hn₃ : n ≠ 3 := by omega
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', if_pos h₂, if_pos h₄, if_pos h₆,
      coeff_X, coeff_one, coeff_X_pow, if_neg hn₀, if_neg hn₁, if_neg hn₃,
      mul_zero, add_zero, A, coeff_mk]
    linarith [q15 n hn]
  · have a₀ : a 0 = 1 := by decide
    have a₁ : a 1 = 3 := by decide
    have a₂ : a 2 = 4 := by decide
    have a₃ : a 3 = 14 := by decide
    have a₄ : a 4 = 17 := by
      have h := q14 2
      norm_num [a₂, q12, q1] at h
      exact h
    have a₅ : a 5 = 59 := by
      have h := q14 3
      norm_num [a₃, q12, q1] at h
      exact h
    interval_cases n <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow,
        coeff_one, A, coeff_mk] <;>
      norm_num [a₀, a₁, a₂, a₃, a₄, a₅]

end A281216Proof

open A281216Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a281216.main :=
  ⟨q15, q16⟩
