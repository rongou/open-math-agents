import OMAStatements.S_oeis_a280849
import Mathlib

open OMA.S_oeis_a280849

theorem OMA.a280849_row (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧ 2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  have h1 := Nat.sqrt_le' (8 * j + 1)
  have h2 := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at h1 h2
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at h2
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have a1 : 2 * r + 1 ≤ s := by omega
  have a2 : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul a2 a2
  simp only [Nat.succ_eq_add_one] at h2
  constructor <;> nlinarith

theorem OMA.a280849_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a280849_row j
  constructor
  · intro h
    have := Nat.mul_le_mul h (Nat.succ_le_succ h)
    simp only [Nat.succ_eq_add_one] at this
    linarith
  · intro h
    by_contra hc
    have hc' : srsRowLen j + 1 ≤ i := by omega
    have := Nat.mul_le_mul hc' (Nat.succ_le_succ hc')
    simp at this
    linarith

theorem OMA.a280849_N (j : ℕ) (hj : 1 ≤ j) :
    ((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card =
      (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card := by
  apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a280849_le] at hi ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi
    obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
    have hh : 1 ≤ h := by omega
    rw [show 2 * h / 2 = h by omega] at h4 ⊢
    have hle : h ≤ j := by nlinarith
    obtain ⟨t, ht⟩ := h4
    have hj' : j = h * (2 * t + 1) := by
      have : j = (j - h) + h := by omega
      rw [this, ht]
      ring
    refine ⟨⟨Dvd.intro _ hj'.symm, by omega⟩, ?_, by nlinarith⟩
    rintro ⟨s, hs⟩
    have : h * (2 * t + 1) = h * (2 * s) := by rw [← hj', hs]; ring
    have := Nat.eq_of_mul_eq_mul_left hh this
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a280849_le] at hh ⊢
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩ := hh
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    have hc : 2 * h < c := by
      have : h * (2 * h) < h * c := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' c
    · exfalso
      apply h3
      exact ⟨t, by rw [ht]; ring⟩
    · refine ⟨⟨by omega, by nlinarith⟩, by omega, ?_⟩
      rw [show 2 * h / 2 = h by omega]
      refine ⟨t, ?_⟩
      rw [ht]
      have : h * (2 * t + 1) = 2 * h * t + h := by ring
      omega
  · intro i hi
    simp at hi
    show 2 * (i / 2) = i
    omega
  · intro h _
    show 2 * h / 2 = h
    omega


theorem OMA.a280849_O2 (j : ℕ) (hj : 1 ≤ j) :
    (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card =
      (j.divisors.filter (fun d => d % 2 = 1 ∧ 2 * j < d ^ 2)).card := by
  apply Finset.card_nbij' (fun h => j / h) (fun q => j / q)
  · intro h hh
    simp at hh ⊢
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩ := hh
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    rw [Nat.mul_div_cancel_left c hh1]
    have hc : 2 * h < c := by
      have : h * (2 * h) < h * c := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨⟨Dvd.intro_left h rfl, h0⟩, ?_, by rw [pow_two]; nlinarith⟩
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' c
    · exfalso
      apply h3
      exact ⟨t, by rw [ht]; ring⟩
    · omega
  · intro q hq
    simp at hq ⊢
    obtain ⟨⟨⟨h, rfl⟩, h0⟩, h3, h4⟩ := hq
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h' | h'
      · subst h'; simp at h0
      · exact h'
    rw [Nat.mul_div_cancel_left h hq1]
    rw [pow_two] at h4
    have hc : 2 * h < q := by
      have : q * (2 * h) < q * q := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨⟨Dvd.intro_left q rfl, h0⟩, ?_, by nlinarith⟩
    rintro ⟨s, hs⟩
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    have : h * q = h * (2 * s) := by rw [mul_comm h q, hs]; ring
    have := Nat.eq_of_mul_eq_mul_left hh1 this
    omega
  · intro h hh
    simp at hh
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, -, -⟩ := hh
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h' | h'
      · subst h'; simp at h0
      · exact h'
    show h * c / (h * c / h) = h
    rw [Nat.mul_div_cancel_left c hh1, Nat.mul_div_cancel h hc1]
  · intro q hq
    simp at hq
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, -, -⟩ := hq
    have hh1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h' | h'
      · subst h'; simp at h0
      · exact h'
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h' | h'
      · subst h'; simp at h0
      · exact h'
    show q * c / (q * c / q) = q
    rw [Nat.mul_div_cancel_left c hh1, Nat.mul_div_cancel q hc1]

theorem OMA.a280849_eq (k : ℕ) (hk : 1 ≤ k) : srsNumEquidistantSubpartPairs k = numOddDivisorsGtSqrt2 k := by
  unfold srsNumEquidistantSubpartPairs numOddDivisorsGtSqrt2
  rw [← OMA.a280849_O2 k hk, ← OMA.a280849_N k hk]
  congr 1
  apply Finset.filter_congr
  intro i _
  unfold a237048
  by_cases h1 : i % 2 = 1
  · have h0 : ¬ (i % 2 = 0) := by omega
    simp [h1, h0]
  · have h0 : i % 2 = 0 := by omega
    by_cases hd : i ∣ (k - i / 2) <;> simp [h1, h0, hd]

theorem OMA.solution : type_of% @OMA.S_oeis_a280849.main := by
  intro j k hj
  have hp : (fun n => 1 ≤ n ∧ numOddDivisorsGtSqrt2 n = k) =
      (fun n => 1 ≤ n ∧ srsNumEquidistantSubpartPairs n = k) := by
    funext n
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [OMA.a280849_eq n h1, h2]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [← OMA.a280849_eq n h1, h2]⟩
  unfold T T_srs
  rw [hp]
