import OMAReductions.R_oeis_a335250_R1

-- Step oeis-a335250.R1.H1: 2 * G (2 * 11749) = G (4 * 11749), i.e. 2 * 174 = 348.
-- A trial-division primality test, proved equivalent to Nat.Prime, lets the kernel count both sides.

namespace OMA_a335250_H1

open Finset

/-- `noDiv n k d`: no `m` with `d ≤ m`, `m * m ≤ n` divides `n` (with fuel `k`). -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if n < d * d then true else if n % d = 0 then false else noDiv n k (d + 1)

lemma noDiv_iff (n : ℕ) : ∀ k d : ℕ, n < (d + k) * (d + k) →
    (noDiv n k d = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) := by
  intro k
  induction k with
  | zero =>
    intro d hd
    simp only [noDiv, true_iff]
    intro m hm hmn
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ k ih =>
    intro d hd
    simp only [noDiv]
    by_cases h1 : n < d * d
    · simp only [h1, if_true, true_iff]
      intro m hm hmn
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true, Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d + 1) (by rw [show d + 1 + k = d + (k + 1) by omega]; exact hd)]
        constructor
        · intro h m hm hmn hdvd
          rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
          · exact h m hlt hmn hdvd
        · intro h m hm hmn
          exact h m (by omega) hmn

/-- Fast primality test. -/
def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms => ?_⟩
    exact (noDiv_iff n n 2 (by nlinarith)).mp h m hm (Nat.le_sqrt.mp hms)
  · rintro ⟨h2, h⟩
    refine ⟨h2, (noDiv_iff n n 2 (by nlinarith)).mpr fun m hm hmn => h m hm (Nat.le_sqrt.mpr hmn)⟩

/-- Bool indicator of a Goldbach pair (p, n - p) with p ≤ n - p, both odd primes. -/
def g (n p : ℕ) : ℕ :=
  if (decide (p ≤ n - p) && p != 2 && (n - p) != 2 && isPrimeB p && isPrimeB (n - p)) then 1 else 0

lemma G_eq_sum (n : ℕ) : OMA.S_oeis_a335250.G n = ∑ p ∈ Ico 0 (n + 1), g n p := by
  unfold OMA.S_oeis_a335250.G
  rw [← Finset.range_eq_Ico, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro p _
  unfold g
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, isPrimeB_iff]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)

lemma cA_0 : ∑ p ∈ Ico 0 2000, g 23498 p = 31 := by decide +kernel
lemma cA_1 : ∑ p ∈ Ico 2000 4000, g 23498 p = 33 := by decide +kernel
lemma cA_2 : ∑ p ∈ Ico 4000 6000, g 23498 p = 30 := by decide +kernel
lemma cA_3 : ∑ p ∈ Ico 6000 8000, g 23498 p = 25 := by decide +kernel
lemma cA_4 : ∑ p ∈ Ico 8000 10000, g 23498 p = 36 := by decide +kernel
lemma cA_5 : ∑ p ∈ Ico 10000 12000, g 23498 p = 19 := by decide +kernel
lemma cA_6 : ∑ p ∈ Ico 12000 14000, g 23498 p = 0 := by decide +kernel
lemma cA_7 : ∑ p ∈ Ico 14000 16000, g 23498 p = 0 := by decide +kernel
lemma cA_8 : ∑ p ∈ Ico 16000 18000, g 23498 p = 0 := by decide +kernel
lemma cA_9 : ∑ p ∈ Ico 18000 20000, g 23498 p = 0 := by decide +kernel
lemma cA_10 : ∑ p ∈ Ico 20000 22000, g 23498 p = 0 := by decide +kernel
lemma cA_11 : ∑ p ∈ Ico 22000 23499, g 23498 p = 0 := by decide +kernel
lemma totalA : ∑ p ∈ Ico 0 23499, g 23498 p = 174 := by
  rw [← Finset.sum_Ico_consecutive _ (show 0 ≤ 2000 by norm_num) (show 2000 ≤ 23499 by norm_num), cA_0, ← Finset.sum_Ico_consecutive _ (show 2000 ≤ 4000 by norm_num) (show 4000 ≤ 23499 by norm_num), cA_1, ← Finset.sum_Ico_consecutive _ (show 4000 ≤ 6000 by norm_num) (show 6000 ≤ 23499 by norm_num), cA_2, ← Finset.sum_Ico_consecutive _ (show 6000 ≤ 8000 by norm_num) (show 8000 ≤ 23499 by norm_num), cA_3, ← Finset.sum_Ico_consecutive _ (show 8000 ≤ 10000 by norm_num) (show 10000 ≤ 23499 by norm_num), cA_4, ← Finset.sum_Ico_consecutive _ (show 10000 ≤ 12000 by norm_num) (show 12000 ≤ 23499 by norm_num), cA_5, ← Finset.sum_Ico_consecutive _ (show 12000 ≤ 14000 by norm_num) (show 14000 ≤ 23499 by norm_num), cA_6, ← Finset.sum_Ico_consecutive _ (show 14000 ≤ 16000 by norm_num) (show 16000 ≤ 23499 by norm_num), cA_7, ← Finset.sum_Ico_consecutive _ (show 16000 ≤ 18000 by norm_num) (show 18000 ≤ 23499 by norm_num), cA_8, ← Finset.sum_Ico_consecutive _ (show 18000 ≤ 20000 by norm_num) (show 20000 ≤ 23499 by norm_num), cA_9, ← Finset.sum_Ico_consecutive _ (show 20000 ≤ 22000 by norm_num) (show 22000 ≤ 23499 by norm_num), cA_10, cA_11]
  norm_num

lemma cB_0 : ∑ p ∈ Ico 0 2000, g 46996 p = 38 := by decide +kernel
lemma cB_1 : ∑ p ∈ Ico 2000 4000, g 46996 p = 34 := by decide +kernel
lemma cB_2 : ∑ p ∈ Ico 4000 6000, g 46996 p = 34 := by decide +kernel
lemma cB_3 : ∑ p ∈ Ico 6000 8000, g 46996 p = 33 := by decide +kernel
lemma cB_4 : ∑ p ∈ Ico 8000 10000, g 46996 p = 24 := by decide +kernel
lemma cB_5 : ∑ p ∈ Ico 10000 12000, g 46996 p = 32 := by decide +kernel
lemma cB_6 : ∑ p ∈ Ico 12000 14000, g 46996 p = 29 := by decide +kernel
lemma cB_7 : ∑ p ∈ Ico 14000 16000, g 46996 p = 31 := by decide +kernel
lemma cB_8 : ∑ p ∈ Ico 16000 18000, g 46996 p = 28 := by decide +kernel
lemma cB_9 : ∑ p ∈ Ico 18000 20000, g 46996 p = 21 := by decide +kernel
lemma cB_10 : ∑ p ∈ Ico 20000 22000, g 46996 p = 25 := by decide +kernel
lemma cB_11 : ∑ p ∈ Ico 22000 24000, g 46996 p = 19 := by decide +kernel
lemma cB_12 : ∑ p ∈ Ico 24000 26000, g 46996 p = 0 := by decide +kernel
lemma cB_13 : ∑ p ∈ Ico 26000 28000, g 46996 p = 0 := by decide +kernel
lemma cB_14 : ∑ p ∈ Ico 28000 30000, g 46996 p = 0 := by decide +kernel
lemma cB_15 : ∑ p ∈ Ico 30000 32000, g 46996 p = 0 := by decide +kernel
lemma cB_16 : ∑ p ∈ Ico 32000 34000, g 46996 p = 0 := by decide +kernel
lemma cB_17 : ∑ p ∈ Ico 34000 36000, g 46996 p = 0 := by decide +kernel
lemma cB_18 : ∑ p ∈ Ico 36000 38000, g 46996 p = 0 := by decide +kernel
lemma cB_19 : ∑ p ∈ Ico 38000 40000, g 46996 p = 0 := by decide +kernel
lemma cB_20 : ∑ p ∈ Ico 40000 42000, g 46996 p = 0 := by decide +kernel
lemma cB_21 : ∑ p ∈ Ico 42000 44000, g 46996 p = 0 := by decide +kernel
lemma cB_22 : ∑ p ∈ Ico 44000 46000, g 46996 p = 0 := by decide +kernel
lemma cB_23 : ∑ p ∈ Ico 46000 46997, g 46996 p = 0 := by decide +kernel
lemma totalB : ∑ p ∈ Ico 0 46997, g 46996 p = 348 := by
  rw [← Finset.sum_Ico_consecutive _ (show 0 ≤ 2000 by norm_num) (show 2000 ≤ 46997 by norm_num), cB_0, ← Finset.sum_Ico_consecutive _ (show 2000 ≤ 4000 by norm_num) (show 4000 ≤ 46997 by norm_num), cB_1, ← Finset.sum_Ico_consecutive _ (show 4000 ≤ 6000 by norm_num) (show 6000 ≤ 46997 by norm_num), cB_2, ← Finset.sum_Ico_consecutive _ (show 6000 ≤ 8000 by norm_num) (show 8000 ≤ 46997 by norm_num), cB_3, ← Finset.sum_Ico_consecutive _ (show 8000 ≤ 10000 by norm_num) (show 10000 ≤ 46997 by norm_num), cB_4, ← Finset.sum_Ico_consecutive _ (show 10000 ≤ 12000 by norm_num) (show 12000 ≤ 46997 by norm_num), cB_5, ← Finset.sum_Ico_consecutive _ (show 12000 ≤ 14000 by norm_num) (show 14000 ≤ 46997 by norm_num), cB_6, ← Finset.sum_Ico_consecutive _ (show 14000 ≤ 16000 by norm_num) (show 16000 ≤ 46997 by norm_num), cB_7, ← Finset.sum_Ico_consecutive _ (show 16000 ≤ 18000 by norm_num) (show 18000 ≤ 46997 by norm_num), cB_8, ← Finset.sum_Ico_consecutive _ (show 18000 ≤ 20000 by norm_num) (show 20000 ≤ 46997 by norm_num), cB_9, ← Finset.sum_Ico_consecutive _ (show 20000 ≤ 22000 by norm_num) (show 22000 ≤ 46997 by norm_num), cB_10, ← Finset.sum_Ico_consecutive _ (show 22000 ≤ 24000 by norm_num) (show 24000 ≤ 46997 by norm_num), cB_11, ← Finset.sum_Ico_consecutive _ (show 24000 ≤ 26000 by norm_num) (show 26000 ≤ 46997 by norm_num), cB_12, ← Finset.sum_Ico_consecutive _ (show 26000 ≤ 28000 by norm_num) (show 28000 ≤ 46997 by norm_num), cB_13, ← Finset.sum_Ico_consecutive _ (show 28000 ≤ 30000 by norm_num) (show 30000 ≤ 46997 by norm_num), cB_14, ← Finset.sum_Ico_consecutive _ (show 30000 ≤ 32000 by norm_num) (show 32000 ≤ 46997 by norm_num), cB_15, ← Finset.sum_Ico_consecutive _ (show 32000 ≤ 34000 by norm_num) (show 34000 ≤ 46997 by norm_num), cB_16, ← Finset.sum_Ico_consecutive _ (show 34000 ≤ 36000 by norm_num) (show 36000 ≤ 46997 by norm_num), cB_17, ← Finset.sum_Ico_consecutive _ (show 36000 ≤ 38000 by norm_num) (show 38000 ≤ 46997 by norm_num), cB_18, ← Finset.sum_Ico_consecutive _ (show 38000 ≤ 40000 by norm_num) (show 40000 ≤ 46997 by norm_num), cB_19, ← Finset.sum_Ico_consecutive _ (show 40000 ≤ 42000 by norm_num) (show 42000 ≤ 46997 by norm_num), cB_20, ← Finset.sum_Ico_consecutive _ (show 42000 ≤ 44000 by norm_num) (show 44000 ≤ 46997 by norm_num), cB_21, ← Finset.sum_Ico_consecutive _ (show 44000 ≤ 46000 by norm_num) (show 46000 ≤ 46997 by norm_num), cB_22, cB_23]
  norm_num

end OMA_a335250_H1

theorem OMA.solution : OMA.R_oeis_a335250_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  show 2 * OMA.S_oeis_a335250.G (2 * 11749) = OMA.S_oeis_a335250.G (4 * 11749)
  rw [show 2 * 11749 = 23498 by norm_num, show 4 * 11749 = 46996 by norm_num,
    OMA_a335250_H1.G_eq_sum, OMA_a335250_H1.G_eq_sum, OMA_a335250_H1.totalA, OMA_a335250_H1.totalB]
