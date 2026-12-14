import OMAReductions.R_Erdos945_erdos_945_R1_H1_R2
import Mathlib

-- Step Erdos945.erdos_945.R1.H1.R2.H1: hypothesis H1 of reduction Erdos945.erdos_945.R1.H1.R2
-- Credit: reduction by @Alewawa

namespace E945H1

open Finset

/-- The multiples of `m` in `(n, n + L]` are `m * j` with `n / m < j ≤ (n + L) / m`. -/
lemma card_dvd_le (n L m : ℕ) (hm : 0 < m) :
    ((Ioc n (n + L)).filter fun q => m ∣ q).card ≤ (n + L) / m - n / m := by
  have hsub : ((Ioc n (n + L)).filter fun q => m ∣ q) ⊆
      (Ioc (n / m) ((n + L) / m)).image fun j => m * j := by
    intro q hq
    obtain ⟨hq, j, rfl⟩ := mem_filter.mp hq
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hq
    refine mem_image.mpr ⟨j, mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hm).2 (by rw [mul_comm] at hl; exact hl)
    · exact (Nat.le_div_iff_mul_le hm).2 (by rw [mul_comm] at hr; exact hr)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = _ := Nat.card_Ioc _ _

/-- A window of length `L` holds at most `L / m + 1` multiples of `m`. -/
lemma div_window (n L m : ℕ) (hm : 0 < m) : (n + L) / m - n / m ≤ L / m + 1 := by
  have h1 := Nat.lt_mul_div_succ n hm
  have h2 := Nat.lt_mul_div_succ L hm
  have h3 : (n + L) / m < n / m + L / m + 2 := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    nlinarith
  generalize (n + L) / m = c at h3 ⊢
  generalize n / m = a at h3 ⊢
  generalize L / m = b at h3 ⊢
  omega

/-- `∑_{d=2}^{k+1} 1/d² ≤ 2/3 - 2/(2k+3)`, by telescoping against `1/(d - 1/2) - 1/(d + 1/2)`. -/
lemma inv_sq_sum (k : ℕ) :
    ∑ i ∈ range k, (1 : ℚ) / ((i + 2 : ℕ) : ℚ) ^ 2 ≤ 2 / 3 - 2 / (2 * (k : ℚ) + 3) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ]
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have key : (1 : ℚ) / ((k + 2 : ℕ) : ℚ) ^ 2 ≤ 2 / (2 * (k : ℚ) + 3) - 2 / (2 * ((k + 1 : ℕ) : ℚ) + 3) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem small_square_bound : OMA.R_Erdos945_erdos_945_R1_H1_R2.H1 := by
  intro n L hL
  classical
  set k := L / 8 - 1 with hk
  let T : ℕ → Finset ℕ := fun i => (Ioc n (n + L)).filter fun q => (i + 2) ^ 2 ∣ q
  have cover : ((Ioc n (n + L)).filter fun q =>
      ∃ p : ℕ, p.Prime ∧ p ≤ L / 8 ∧ p * p ∣ q) ⊆ (range k).biUnion T := by
    intro q hq
    obtain ⟨hI, p, hp, hpL, hpq⟩ := mem_filter.mp hq
    have hp2 := hp.two_le
    refine mem_biUnion.mpr ⟨p - 2, mem_range.mpr (by omega), ?_⟩
    have : p - 2 + 2 = p := by omega
    exact mem_filter.mpr ⟨hI, by rw [this, sq]; exact hpq⟩
  have hcount : ∀ i ∈ range k, (T i).card ≤ L / (i + 2) ^ 2 + 1 := fun i _ =>
    (card_dvd_le n L _ (by positivity)).trans (div_window n L _ (by positivity))
  have hnat : ((Ioc n (n + L)).filter fun q =>
      ∃ p : ℕ, p.Prime ∧ p ≤ L / 8 ∧ p * p ∣ q).card ≤
        ∑ i ∈ range k, (L / (i + 2) ^ 2 + 1) :=
    (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum hcount))
  -- Pass to ℚ to sum `L / d²`.
  have hrat : ((∑ i ∈ range k, (L / (i + 2) ^ 2 + 1) : ℕ) : ℚ) ≤ 2 / 3 * L + k := by
    push_cast
    rw [sum_add_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    have hterm : ∀ i ∈ range k, (((L / (i + 2) ^ 2 : ℕ)) : ℚ) ≤
        (L : ℚ) * ((1 : ℚ) / ((i + 2 : ℕ) : ℚ) ^ 2) := by
      intro i _
      rw [mul_one_div]
      exact_mod_cast Nat.cast_div_le
    have hs := sum_le_sum hterm
    rw [← mul_sum] at hs
    have hb := inv_sq_sum k
    have hL0 : (0 : ℚ) ≤ L := Nat.cast_nonneg L
    have h2 : (0 : ℚ) ≤ 2 / (2 * (k : ℚ) + 3) := by positivity
    have : (L : ℚ) * ∑ i ∈ range k, (1 : ℚ) / ((i + 2 : ℕ) : ℚ) ^ 2 ≤ 2 / 3 * L := by
      nlinarith
    push_cast at hs this ⊢
    linarith
  have h3 : 3 * (∑ i ∈ range k, (L / (i + 2) ^ 2 + 1)) ≤ 2 * L + 3 * k := by
    have : (3 : ℚ) * ((∑ i ∈ range k, (L / (i + 2) ^ 2 + 1) : ℕ) : ℚ) ≤ 2 * L + 3 * k := by
      linarith
    exact_mod_cast this
  omega

end E945H1

theorem OMA.solution : OMA.R_Erdos945_erdos_945_R1_H1_R2.H1 := E945H1.small_square_bound
