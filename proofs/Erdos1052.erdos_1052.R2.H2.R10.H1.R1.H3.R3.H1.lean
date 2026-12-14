import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R10.H1.R1.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R10.H1.R1.H3.R3
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R10.H1.R1.H3.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H2.R10.H1.R1.H3.R2.H1.lean

namespace E1052R10H1
open Finset

noncomputable def x (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 + 1 / (p : ℝ))

theorem one_le_x (S : Finset ℕ) : 1 ≤ x S := by
  unfold x
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp]
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    nlinarith

theorem bern (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ∀ n : ℕ, (1 + t) ^ n ≤ 1 + (2 ^ n - 1) * t := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    have : 0 ≤ 1 + t := by linarith
    calc (1 + t) ^ n * (1 + t) ≤ (1 + (2 ^ n - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih this
      _ ≤ 1 + (2 ^ n * 2 - 1) * t := by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg ht0 (sub_nonneg.mpr ht1))]

theorem large_bound (S : Finset ℕ) (M K : ℕ) (hK : S.card ≤ K) (hS : ∀ p ∈ S, M < p) :
    x S ≤ 1 + (2 ^ K - 1) * (1 / ((M : ℝ) + 1)) := by
  have ht0 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
  have ht1 : 1 / ((M : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; linarith
  calc x S ≤ ∏ _p ∈ S, (1 + 1 / ((M : ℝ) + 1)) := by
        apply Finset.prod_le_prod
        · intro p _; positivity
        · intro p hp
          have hp' : (M : ℝ) + 1 ≤ p := by exact_mod_cast hS p hp
          have : 1 / (p : ℝ) ≤ 1 / ((M : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hp'
          linarith
    _ = (1 + 1 / ((M : ℝ) + 1)) ^ S.card := Finset.prod_const _
    _ ≤ (1 + 1 / ((M : ℝ) + 1)) ^ K := pow_le_pow_right₀ (by linarith) hK
    _ ≤ 1 + (2 ^ K - 1) * (1 / ((M : ℝ) + 1)) := bern _ ht0 ht1 K

theorem L (K : ℕ) : ∀ r : ℝ, ∃ ε > 0, ∀ S : Finset ℕ, S.card ≤ K → (∀ p ∈ S, 0 < p) →
    ¬ (r - ε < x S ∧ x S < r) := by
  induction K with
  | zero =>
    intro r
    by_cases hr : r ≤ 1
    · refine ⟨1, one_pos, fun S _ _ h => ?_⟩
      have := one_le_x S; linarith [h.2]
    · refine ⟨r - 1, by linarith, fun S hS _ h => ?_⟩
      have : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this
      simp [x] at h
  | succ K ih =>
    intro r
    by_cases hr : r ≤ 1
    · refine ⟨1, one_pos, fun S _ _ h => ?_⟩
      have := one_le_x S; linarith [h.2]
    push_neg at hr
    choose e he hP using fun p : ℕ => ih (r / (1 + 1 / (p : ℝ)))
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 ^ (K + 1) - 1) * 2 / (r - 1))
    have hrange : (Finset.range (M + 1)).Nonempty := ⟨0, by simp⟩
    set E := (Finset.range (M + 1)).inf' hrange e
    have hE : 0 < E := (Finset.lt_inf'_iff hrange).mpr (fun p _ => he p)
    refine ⟨min ((r - 1) / 2) E, lt_min (by linarith) hE, fun S hS hpos h => ?_⟩
    have hε1 : min ((r - 1) / 2) E ≤ (r - 1) / 2 := min_le_left _ _
    have hε2 : min ((r - 1) / 2) E ≤ E := min_le_right _ _
    by_cases hsmall : ∃ p ∈ S, p ≤ M
    · obtain ⟨p, hpS, hpM⟩ := hsmall
      have hp0 := hpos p hpS
      have hc : (1 : ℝ) ≤ 1 + 1 / (p : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
      have hc0 : (0 : ℝ) < 1 + 1 / (p : ℝ) := by linarith
      have hsplit : x S = (1 + 1 / (p : ℝ)) * x (S.erase p) := by
        unfold x; exact (Finset.mul_prod_erase S (fun q : ℕ => 1 + 1 / (q : ℝ)) hpS).symm
      have hcard : (S.erase p).card ≤ K := by
        rw [Finset.card_erase_of_mem hpS]; omega
      apply hP p (S.erase p) hcard (fun q hq => hpos q (Finset.mem_of_mem_erase hq))
      have hEp : E ≤ e p := Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
      rw [hsplit] at h
      obtain ⟨h1, h2⟩ := h
      constructor
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hc0]
        have hε0 : 0 < min ((r - 1) / 2) E := lt_min (by linarith) hE
        have hx0 : 0 ≤ x (S.erase p) := by linarith [one_le_x (S.erase p)]
        nlinarith
      · rw [lt_div_iff₀ hc0]; linarith
    · push_neg at hsmall
      have hb := large_bound S M (K + 1) hS hsmall
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hr1 : 0 < r - 1 := by linarith
      have hkey : (2 ^ (K + 1) - 1) * (1 / ((M : ℝ) + 1)) < (r - 1) / 2 := by
        rw [div_lt_iff₀ hr1] at hM
        rw [mul_one_div, div_lt_iff₀ hM1]
        nlinarith
      linarith [h.1]

end E1052R10H1

open E1052R10H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R3.H1 := by
  intro C D K hC hD
  set r : ℝ := 2 * (D : ℝ) / (C : ℝ)
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hr : 0 < r := by positivity
  obtain ⟨ε, hε, hL⟩ := L K r
  obtain ⟨a0, ha0⟩ := pow_unbounded_of_one_lt (r / ε) (by norm_num : (1 : ℝ) < 2)
  apply (Finset.range a0).finite_toSet.subset
  rintro a ⟨S, hS, hpos, heq⟩
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hge
  push_neg at hge
  have hxS : x S = 2 ^ (a + 1) * (D : ℝ) / ((2 ^ a + 1) * (C : ℝ)) := by
    have hprod : x S = (∏ p ∈ S, ((p : ℝ) + 1)) / ∏ p ∈ S, (p : ℝ) := by
      unfold x
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
      field_simp
    have hP0 : (∏ p ∈ S, (p : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (hpos p hp).ne')
    have heqR : ((2 : ℝ) ^ a + 1) * C * (∏ p ∈ S, ((p : ℝ) + 1)) =
        2 ^ (a + 1) * D * ∏ p ∈ S, (p : ℝ) := by
      have h' := congrArg (Nat.cast : ℕ → ℝ) heq
      push_cast at h'
      linarith
    rw [hprod, div_eq_div_iff hP0 (by positivity)]
    linarith
  have h2a : (2 : ℝ) ^ a0 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) hge
  have hpa : (0 : ℝ) < 2 ^ a := by positivity
  apply hL S hS hpos
  rw [hxS]
  constructor
  · -- r - ε < value  ⟺  r / (2^a+1) < ε
    have hval : 2 ^ (a + 1) * (D : ℝ) / ((2 ^ a + 1) * (C : ℝ)) = r - r / (2 ^ a + 1) := by
      simp only [r]; field_simp; ring
    rw [hval]
    have : r / (2 ^ a + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at ha0
      nlinarith
    linarith
  · simp only [r]
    rw [div_lt_div_iff₀ (by positivity) hC']
    have : (2 : ℝ) ^ (a + 1) = 2 * 2 ^ a := by ring
    rw [this]
    nlinarith
