import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R14.H2.R2.H1.R1.H2: Group by t = Nat.log 2 n: each block contributes at most card * t^3 / 2^t <= A / (t+1)^2, and the partial sums of 1/(t+1)^2 are below 2 by telescoping
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2_H1_R1.H2 := by
  intro A S h
  have hsum : ∀ M : ℕ, ∑ y ∈ Finset.range (M + 1), (1 : ℝ) / ((y : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero =>
      first
        | norm_num [Finset.sum_range_one]
        | simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (M : ℝ) + 1 := ⟨_, rfl⟩
      have ha0 : 0 < a := by rw [ha]; positivity
      have e : ((M + 1 : ℕ) : ℝ) + 1 = a + 1 := by rw [ha]; push_cast; ring
      rw [e]
      rw [← ha] at ih
      have h1 : (1:ℝ) / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
        have e2 : 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) := by
          field_simp <;> ring
        rw [e2]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n ∈ S, Nat.log 2 n < M + 1 :=
    ⟨S.sup (Nat.log 2), fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := Nat.log 2) hn)⟩
  have hfib : ∑ y ∈ Finset.range (M + 1), ∑ n ∈ S.filter (fun n => Nat.log 2 n = y), ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) = ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) :=
    Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_range.2 (hM n hn)) _
  have hterm : ∀ y ∈ Finset.range (M + 1), ∑ n ∈ S.filter (fun n => Nat.log 2 n = y), ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) ≤ (A : ℝ) * (1 / ((y : ℝ) + 1) ^ 2) := by
    intro y _
    have hy := h y
    have hb : ∀ n ∈ S.filter (fun n => Nat.log 2 n = y), ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) ≤ (y : ℝ) ^ 3 / (2 : ℝ) ^ y := by
      intro n hn
      have hny : Nat.log 2 n = y := (Finset.mem_filter.1 hn).2
      rw [hny]
      rcases Nat.eq_zero_or_pos y with hz | hz
      · rw [hz]; simp
      · have hn0 : n ≠ 0 := by
          intro h0
          rw [h0, Nat.log_zero_right] at hny
          omega
        have hpow : 2 ^ y ≤ n := by
          rw [← hny]
          exact Nat.pow_log_le_self 2 hn0
        have hpowR : (2 : ℝ) ^ y ≤ (n : ℝ) := by exact_mod_cast hpow
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpowR
    have hs := Finset.sum_le_card_nsmul _ _ _ hb
    rw [nsmul_eq_mul] at hs
    refine le_trans hs ?_
    have hyR : ((S.filter (fun n => Nat.log 2 n = y)).card : ℝ) * ((y : ℝ) + 1) ^ 5 ≤ (A : ℝ) * (2 : ℝ) ^ y := by exact_mod_cast hy
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((S.filter (fun n => Nat.log 2 n = y)).card : ℝ) := ⟨_, rfl⟩
    rw [← hc] at hyR ⊢
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have hyp : (0:ℝ) ≤ y := Nat.cast_nonneg y
    have h2 : (0:ℝ) < (2:ℝ) ^ y := by positivity
    rw [mul_div_assoc', mul_one_div, div_le_div_iff₀ h2 (by positivity)]
    have h4 : (y:ℝ)^3 ≤ ((y:ℝ)+1)^3 := pow_le_pow_left₀ hyp (by linarith) 3
    have h5 : (y:ℝ)^3 * ((y:ℝ)+1)^2 ≤ ((y:ℝ)+1)^5 := by
      calc (y:ℝ)^3 * ((y:ℝ)+1)^2 ≤ ((y:ℝ)+1)^3 * ((y:ℝ)+1)^2 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = ((y:ℝ)+1)^5 := by ring
    have h3 : c * (y:ℝ)^3 * ((y:ℝ)+1)^2 ≤ c * ((y:ℝ)+1)^5 := by
      calc c * (y:ℝ)^3 * ((y:ℝ)+1)^2 = c * ((y:ℝ)^3 * ((y:ℝ)+1)^2) := by ring
        _ ≤ c * ((y:ℝ)+1)^5 := mul_le_mul_of_nonneg_left h5 hc0
    linarith
  have hA0 : (0:ℝ) ≤ A := Nat.cast_nonneg A
  refine le_trans (le_of_eq hfib.symm) ?_
  calc ∑ y ∈ Finset.range (M + 1), ∑ n ∈ S.filter (fun n => Nat.log 2 n = y), ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ)
      ≤ ∑ y ∈ Finset.range (M + 1), (A : ℝ) * (1 / ((y : ℝ) + 1) ^ 2) := Finset.sum_le_sum hterm
    _ = (A : ℝ) * ∑ y ∈ Finset.range (M + 1), 1 / ((y : ℝ) + 1) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (A : ℝ) * 2 := by
        apply mul_le_mul_of_nonneg_left _ hA0
        have h6 := hsum M
        have hpos : (0:ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
        linarith
    _ = 2 * (A : ℝ) := by ring
