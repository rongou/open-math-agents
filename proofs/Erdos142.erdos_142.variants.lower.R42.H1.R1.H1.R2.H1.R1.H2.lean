import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R42.H1.R1.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R42.H1.R1.H1.R2.H1.R1
-- Credit: @MatEE404
-- H2 := if each dyadic block [2^n, 2^(n+1)) holds at most C 2^n / (n+1)^2 elements of A,
-- then the sum of 1/x over A converges.
-- Proof: partial sums are sums over finite subsets of A; grouping by j = log2 x, block j
-- contributes at most C / (j+1)^2, and the sum of 1/(j+1)^2 is at most pi^2/6 < 2.

open Finset Real

lemma dyadic_sum (F : Finset ℕ) (w : ℕ → ℝ)
    (hblk : ∀ t, ((F ∩ Finset.Ico (2 ^ t) (2 ^ (t + 1))).card : ℝ) ≤ 2 ^ t * w t) :
    ∑ n ∈ F, ((n : ℝ))⁻¹ ≤ ∑ t ∈ Finset.range (F.sup id + 1), w t := by
  simp only [← one_div]
  rw [← Finset.sum_erase F (by simp : (1 : ℝ) / ((0 : ℕ) : ℝ) = 0)]
  set F' := F.erase 0 with hF'
  have hmaps : ∀ n ∈ F', Nat.log 2 n ∈ Finset.range (F.sup id + 1) := by
    intro n hn
    have h1 : n ≤ F.sup id := Finset.le_sup (f := id) (Finset.mem_of_mem_erase hn)
    have h2 := Nat.log_le_self 2 n
    exact mem_range.mpr (by omega)
  have hfib : ∀ t ∈ Finset.range (F.sup id + 1),
      ∑ n ∈ F' with Nat.log 2 n = t, (1 : ℝ) / n ≤ w t := by
    intro t _
    have hP : (0 : ℝ) < 2 ^ t := by positivity
    have hsub : (F'.filter fun n => Nat.log 2 n = t) ⊆ F ∩ Finset.Ico (2 ^ t) (2 ^ (t + 1)) := by
      intro n hn
      obtain ⟨hnA, hlog⟩ := mem_filter.mp hn
      have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hnA
      refine mem_inter.mpr ⟨Finset.mem_of_mem_erase hnA, mem_Ico.mpr ⟨?_, ?_⟩⟩
      · rw [← hlog]
        exact Nat.pow_log_le_self 2 hn0
      · rw [← hlog]
        exact Nat.lt_pow_succ_log_self (by norm_num) n
    have hcard : ((F'.filter fun n => Nat.log 2 n = t).card : ℝ) ≤ 2 ^ t * w t :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) (hblk t)
    calc ∑ n ∈ F' with Nat.log 2 n = t, (1 : ℝ) / n
        ≤ ∑ n ∈ F' with Nat.log 2 n = t, (1 : ℝ) / 2 ^ t := by
          apply Finset.sum_le_sum
          intro n hn
          have h1 := (mem_Ico.mp (mem_inter.mp (hsub hn)).2).1
          have h2 : (2 : ℝ) ^ t ≤ n := by exact_mod_cast h1
          exact one_div_le_one_div_of_le hP h2
      _ = ((F'.filter fun n => Nat.log 2 n = t).card : ℝ) * (1 / 2 ^ t) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ t * w t) * (1 / 2 ^ t) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = w t := by field_simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_le_sum hfib

lemma zeta_two_partial (T : ℕ) : ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 ≤ 2 := by
  have h1 := sum_le_hasSum (Finset.range (T + 1)) (fun i _ => by positivity) hasSum_zeta_two
  rw [Finset.sum_range_succ'] at h1
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
  rw [h0, add_zero] at h1
  push_cast at h1
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have : π ^ 2 / 6 ≤ 2 := by nlinarith
  linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2_H1_R1.H2 := by
  intro A C hC
  have hC0 : 0 ≤ C := by
    have h := le_trans (Nat.cast_nonneg _) (hC 0)
    simpa using h
  apply summable_of_sum_range_le (c := 2 * C)
  · intro x
    split_ifs <;> positivity
  · intro n
    rw [← Finset.sum_filter]
    refine (dyadic_sum _ (fun t => C / ((t : ℝ) + 1) ^ 2) ?_).trans ?_
    · intro t
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) ((hC t).trans_eq (by ring))
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_filter] at hx ⊢
      exact ⟨hx.2, hx.1.2⟩
    · calc ∑ t ∈ Finset.range _, C / ((t : ℝ) + 1) ^ 2
          = C * ∑ t ∈ Finset.range _, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
        _ ≤ C * 2 := mul_le_mul_of_nonneg_left (zeta_two_partial _) hC0
        _ = 2 * C := by ring
