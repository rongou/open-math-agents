import OMAReductions.R_OeisA197630_conjecture_R2
import Mathlib

/-! Lerch's formula. Write `k ^ (p - 1) = 1 + p q_k` (Fermat) and `(p - 1)! = p w - 1` (Wilson).
Then `∏ k ^ (p - 1) = ((p - 1)!) ^ (p - 1)` gives `1 + p Σ q_k ≡ (p w - 1) ^ (p - 1) ≡ 1 + p w`
modulo `p ^ 2` (as `p - 1` is even), so `p` divides `Σ q_k - w`; multiplying out gives
`p ^ 2 (Σ q_k - w) / p = Σ k ^ (p - 1) - p - (p - 1)!`, which is nonnegative. -/

namespace OMA.Helpers.A197630R2H1

open OeisA197630

theorem fermat_dvd (p k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) (hk : k < p) :
    (p : ℤ) ∣ (k : ℤ) ^ (p - 1) - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hk0 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  rw [ZMod.pow_card_sub_one_eq_one hk0, sub_self]

theorem wilson_dvd (p : ℕ) [Fact p.Prime] : (p : ℤ) ∣ ((p - 1).factorial : ℤ) + 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.wilsons_lemma]
  ring

theorem prod_one_add (p : ℤ) (s : Finset ℕ) (a : ℕ → ℤ) :
    ∃ B, ∏ i ∈ s, (1 + p * a i) = 1 + p * ∑ i ∈ s, a i + p ^ 2 * B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + a i * ∑ j ∈ s, a j + p * a i * B, ?_⟩
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hB]
    ring

theorem pow_one_add (p a b : ℤ) (m : ℕ) :
    ∃ C, (1 + p * a + p ^ 2 * b) ^ m = 1 + m * p * a + p ^ 2 * C := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨b + m * a ^ 2 + m * p * a * b + C + p * C * a + p ^ 2 * C * b, ?_⟩
    rw [pow_succ, hC]
    push_cast
    ring

theorem sum_lower (p : ℕ) (h7 : 7 ≤ p) :
    (p : ℤ) + ((p - 1).factorial : ℤ) ≤ ∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1) := by
  have hsub : ({2, p - 1} : Finset ℕ) ⊆ Finset.range p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => by positivity : ∀ k ∈ Finset.range p, k ∉ ({2, p - 1} : Finset ℕ) →
      (0 : ℤ) ≤ (k : ℤ) ^ (p - 1))
  rw [Finset.sum_pair (by omega)] at h1
  have h2 : (p - 1).factorial ≤ (p - 1) ^ (p - 1) := Nat.factorial_le_pow _
  have h3 : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
  have h2' : ((p - 1).factorial : ℤ) ≤ ((p - 1 : ℕ) : ℤ) ^ (p - 1) := by exact_mod_cast h2
  have h3' : (p : ℤ) ≤ (2 : ℤ) ^ (p - 1) := by
    have : p ≤ 2 ^ (p - 1) := by omega
    exact_mod_cast this
  push_cast at h1
  linarith

theorem lerch (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (lerchQuotient p : ℤ) * p ^ 2 =
      (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) - p - (p - 1).factorial := by
  have := Fact.mk hp
  have hF : ∀ k ∈ Finset.Ico 1 p, (p : ℤ) * fermatQuotient k p = (k : ℤ) ^ (p - 1) - 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    unfold fermatQuotient
    exact Int.mul_ediv_cancel' (fermat_dvd p k hk.1 hk.2)
  have hW : (p : ℤ) * wilsonQuotient p = ((p - 1).factorial : ℤ) + 1 := by
    unfold wilsonQuotient
    exact Int.mul_ediv_cancel' (wilson_dvd p)
  have hS : ∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1) =
      ∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ (p - 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, zero_add]
    rw [zero_pow (by omega), zero_add]
  have hsum : (p : ℤ) * (∑ k ∈ Finset.Ico 1 p, fermatQuotient k p) =
      (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) - (p - 1 : ℤ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hF, Finset.sum_sub_distrib, hS]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    ring
  have hprod : ∏ k ∈ Finset.Ico 1 p, (1 + (p : ℤ) * fermatQuotient k p) =
      (((p - 1).factorial : ℕ) : ℤ) ^ (p - 1) := by
    rw [Finset.prod_congr rfl (fun k hk => (by rw [hF k hk]; ring :
      (1 + (p : ℤ) * fermatQuotient k p) = (k : ℤ) ^ (p - 1))), Finset.prod_pow]
    congr 1
    have e : p = (p - 1) + 1 := by omega
    conv_rhs => rw [← Finset.prod_Ico_id_eq_factorial]
    rw [← e]
    push_cast
    rfl
  obtain ⟨B, hB⟩ := prod_one_add (p : ℤ) (Finset.Ico 1 p) (fun k => fermatQuotient k p)
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = 2 * m := by
    rcases hp.eq_two_or_odd' with h | ⟨t, ht⟩
    · omega
    · exact ⟨t, by omega⟩
  obtain ⟨C, hC⟩ := pow_one_add (p : ℤ) (-2 * wilsonQuotient p) (wilsonQuotient p ^ 2) m
  have e2 : (((p - 1).factorial : ℕ) : ℤ) = p * wilsonQuotient p - 1 := by linarith
  have e3 : ((p : ℤ) * wilsonQuotient p - 1) ^ (p - 1) =
      (1 + (p : ℤ) * (-2 * wilsonQuotient p) + (p : ℤ) ^ 2 * wilsonQuotient p ^ 2) ^ m := by
    rw [hm, pow_mul]
    ring
  have hm' : (m : ℤ) * 2 = p - 1 := by
    have : m * 2 = p - 1 := by omega
    have h' : ((m * 2 : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := by rw [this]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h'
    linarith
  -- combine
  have key : (p : ℤ) * ((∑ k ∈ Finset.Ico 1 p, fermatQuotient k p) - wilsonQuotient p) =
      (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) := by
    have h := hB
    rw [hprod, e2, e3, hC] at h
    have : (m : ℤ) * p * (-2 * wilsonQuotient p) = -((m : ℤ) * 2) * p * wilsonQuotient p := by ring
    rw [this, hm'] at h
    linear_combination -h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hX : (∑ k ∈ Finset.Ico 1 p, fermatQuotient k p) - wilsonQuotient p =
      (p : ℤ) * (C - B - wilsonQuotient p) := by
    apply mul_left_cancel₀ hp0
    rw [key]
    ring
  have hD : (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) =
      (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) - p - (p - 1).factorial := by
    rw [← key, mul_sub, hsum, hW]
    ring
  have hpos : 0 ≤ C - B - wilsonQuotient p := by
    have h1 := sum_lower p h7
    have h2 : 0 ≤ (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) := by rw [hD]; linarith
    by_contra hneg
    push_neg at hneg
    have h3 : (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  unfold lerchQuotient
  simp only []
  rw [hX, Int.mul_ediv_cancel_left _ hp0, Int.natAbs_of_nonneg hpos, ← hD]
  ring

end OMA.Helpers.A197630R2H1

theorem OMA.solution : OMA.R_OeisA197630_conjecture_R2.H1 :=
  fun p hp h7 => OMA.Helpers.A197630R2H1.lerch p hp h7
