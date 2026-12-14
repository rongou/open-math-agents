import OMAStatements.S_mo_258499

open scoped BigOperators
open OMA.S_mo_258499

namespace OMA.Mo258499

lemma mass_sum (m : ℕ) (p : ℝ) :
    (∑ j ∈ Finset.range (m + 1), binomialMass m j p) = 1 := by
  have h := add_pow p (1 - p) m
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  unfold binomialMass
  ring

lemma first_moment (m : ℕ) (p : ℝ) :
    (∑ j ∈ Finset.range (m + 1), binomialMass m j p * (j : ℝ)) = (m : ℝ) * p := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    calc
      _ = ∑ j ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ) * p * binomialMass m j p := by
        apply Finset.sum_congr rfl
        intro j _
        have hchoose :
            ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
              ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
        simp only [binomialMass, Nat.succ_sub_succ_eq_sub, pow_succ]
        calc
          _ = (((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              p ^ j * p * (1 - p) ^ (m - j) := by ring
          _ = _ := by rw [hchoose]; ring
      _ = _ := by rw [← Finset.mul_sum, mass_sum, mul_one]

lemma binomial_affine (m : ℕ) (p a b : ℝ) :
    (∑ j ∈ Finset.range (m + 1), binomialMass m j p * (a + b * (j : ℝ))) =
      a + b * ((m : ℝ) * p) := by
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (binomialMass m _ p) b,
    ← Finset.sum_mul, ← Finset.mul_sum, mass_sum, first_moment, one_mul]

lemma training_affine (n k : ℕ) (p q a b c : ℝ) :
    trainingExpectation n k p q (fun j l => a + b * (j : ℝ) + c * (l : ℝ)) =
      a + b * ((k : ℝ) * p) + c * ((↑(n - k) : ℝ) * q) := by
  unfold trainingExpectation
  calc
    _ = ∑ j ∈ Finset.range (k + 1),
        binomialMass k j p * (a + b * (j : ℝ) + c * ((↑(n - k) : ℝ) * q)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [mul_assoc, ← Finset.mul_sum, binomial_affine]
    _ = _ := by
      simp_rw [add_right_comm (a : ℝ) (_ * _) (c * ((↑(n - k) : ℝ) * q))]
      rw [binomial_affine, add_right_comm]

lemma coin_loss_affine (p : ℝ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    coinLoss p x = p + (1 - 2 * p) * x := by
  rw [coinLoss, abs_of_nonpos (sub_nonpos.mpr hx₁), abs_of_nonneg hx₀]
  ring

lemma pooled_risk (n k : ℕ) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z =
      (z * p + (1 - z) * q) + (1 - 2 * (z * p + (1 - z) * q)) *
        (((k : ℝ) * p + (↑(n - k) : ℝ) * q) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hkn)
  unfold pooledRisk
  set r : ℝ := z * p + (1 - z) * q
  calc
    _ = trainingExpectation n k p q
          (fun j l => r + ((1 - 2 * r) / n) * (j : ℝ) + ((1 - 2 * r) / n) * (l : ℝ)) := by
      unfold trainingExpectation
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l hl
      have hsum : j + l ≤ n := by
        have hj' := Finset.mem_range.mp hj
        have hl' := Finset.mem_range.mp hl
        omega
      dsimp only
      rw [coin_loss_affine r (div_nonneg (Nat.cast_nonneg (j + l)) hn.le)
        ((div_le_one hn).mpr (by exact_mod_cast hsum)), Nat.cast_add]
      ring
    _ = _ := by rw [training_affine]; ring

lemma selector_risk (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    selectorRisk n k p q z = z * (p + (1 - 2 * p) * p) +
      (1 - z) * (q + (1 - 2 * q) * q) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk' : (0 : ℝ) < (↑(n - k) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hkn)
  unfold selectorRisk
  calc
    _ = trainingExpectation n k p q (fun j l =>
          (z * p + (1 - z) * q) + (z * (1 - 2 * p) / k) * (j : ℝ) +
            ((1 - z) * (1 - 2 * q) / (↑(n - k) : ℝ)) * (l : ℝ)) := by
      unfold trainingExpectation
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l hl
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hl' : l ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      dsimp only
      rw [coin_loss_affine p (div_nonneg (Nat.cast_nonneg j) hk'.le)
          ((div_le_one hk').mpr (by exact_mod_cast hj')),
        coin_loss_affine q (div_nonneg (Nat.cast_nonneg l) hnk'.le)
          ((div_le_one hnk').mpr (by exact_mod_cast hl'))]
      ring
    _ = _ := by
      rw [training_affine]
      field_simp [ne_of_gt hk', ne_of_gt hnk']
      ring

lemma risk_difference (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z - selectorRisk n k p q z =
      2 * z * (1 - z) * (p - q)^2 +
        ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hkn).ne'
  rw [pooled_risk n k hkn, selector_risk n k hk hkn, Nat.cast_sub hkn.le]
  field_simp [hn]
  ring

end OMA.Mo258499

open OMA.Mo258499

theorem OMA.solution : type_of% @OMA.S_mo_258499.main := by
  constructor
  · intro n k hk hkn p q z _ _ _
    exact risk_difference n k hk hkn p q z
  · intro n k hk hkn
    let d : ℝ := (k : ℝ) / n - 1 / 2
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
    have hn : (0 : ℝ) < n := hk'.trans hkn'
    have hd_lower : -(1 / 2 : ℝ) < d := by
      dsimp [d]
      linarith [div_pos hk' hn]
    have hd_upper : d < 1 / 2 := by
      dsimp [d]
      linarith [(div_lt_one hn).mpr hkn']
    have hd_zero : d = 0 ↔ 2 * k = n := by
      change (k : ℝ) / n - 1 / 2 = 0 ↔ 2 * k = n
      rw [sub_eq_zero, div_eq_iff (ne_of_gt hn)]
      constructor
      · intro h
        have h' : 2 * (k : ℝ) = (n : ℝ) := by linarith
        exact_mod_cast h'
      · intro h
        have h' : 2 * (k : ℝ) = (n : ℝ) := by exact_mod_cast h
        linarith
    have hdifference (p q : ℝ) :
        pooledRisk n k p q (1 / 2) - selectorRisk n k p q (1 / 2) =
          (p - q)^2 / 2 + d * (p - q) * (1 - p - q) := by
      rw [risk_difference n k hk hkn]
      dsimp [d]
      ring
    constructor
    · constructor
      · rintro ⟨p, _, q, _, hlt⟩ hbal
        have hdiff := hdifference p q
        rw [hd_zero.mpr hbal, zero_mul, zero_mul, add_zero] at hdiff
        have hnonneg : 0 ≤ pooledRisk n k p q (1 / 2) - selectorRisk n k p q (1 / 2) := by
          rw [hdiff]
          positivity
        exact (not_lt_of_ge hnonneg) (sub_neg.mpr hlt)
      · intro hne
        have hdne : d ≠ 0 := fun hd => hne (hd_zero.mp hd)
        rcases lt_or_gt_of_ne hdne with hd | hd
        · refine ⟨-d, ⟨by linarith, by linarith⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          apply sub_neg.mp
          rw [hdifference]
          calc
            _ = d^2 * (-d - 1 / 2) := by ring
            _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hdne) (by linarith)
        · refine ⟨0, ⟨le_rfl, zero_le_one⟩, d, ⟨by linarith, by linarith⟩, ?_⟩
          apply sub_neg.mp
          rw [hdifference]
          calc
            _ = d^2 * (d - 1 / 2) := by ring
            _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hdne) (by linarith)
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      apply sub_pos.mp
      rw [hdifference]
      norm_num
