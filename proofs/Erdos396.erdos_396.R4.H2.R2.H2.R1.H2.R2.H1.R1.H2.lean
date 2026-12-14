import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  refine ⟨25, fun Y n hn hnY => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hTcard : (n.primeFactors.filter (fun p => Y < p ^ 2)).card ≤ 5 := by
    by_contra hc
    have hc6 : 6 ≤ (n.primeFactors.filter (fun p => Y < p ^ 2)).card := by omega
    have hdvd : (∏ p ∈ n.primeFactors.filter (fun p => Y < p ^ 2), p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n)
    have hle : (∏ p ∈ n.primeFactors.filter (fun p => Y < p ^ 2), p) ≤ n :=
      Nat.le_of_dvd hn hdvd
    have h1 : (Y + 1) ^ (n.primeFactors.filter (fun p => Y < p ^ 2)).card ≤
        ∏ p ∈ n.primeFactors.filter (fun p => Y < p ^ 2), p ^ 2 :=
      Finset.pow_card_le_prod _ (fun p => p ^ 2) (Y + 1)
        (fun p hp => Nat.succ_le_of_lt (mem_filter.mp hp).2)
    rw [Finset.prod_pow] at h1
    have h2 : (Y + 1) ^ 6 ≤ (Y + 1) ^ (n.primeFactors.filter (fun p => Y < p ^ 2)).card :=
      Nat.pow_le_pow_right (by omega) hc6
    have h3 : (∏ p ∈ n.primeFactors.filter (fun p => Y < p ^ 2), p) ^ 2 ≤ (Y ^ 3) ^ 2 :=
      Nat.pow_le_pow_left (hle.trans hnY) 2
    have h4 : Y ^ 6 < (Y + 1) ^ 6 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have h5 : (Y ^ 3) ^ 2 = Y ^ 6 := by ring
    exact lt_irrefl _ (h4.trans_le (h2.trans (h1.trans (h3.trans h5.le))))
  have key : ∀ s : Finset (ℕ × ℕ),
      s ⊆ (n.primeFactors.filter (fun p => Y < p ^ 2)) ×ˢ
        (n.primeFactors.filter (fun p => Y < p ^ 2)) → s.card ≤ 25 := by
    intro s hs
    calc s.card ≤ ((n.primeFactors.filter (fun p => Y < p ^ 2)) ×ˢ
          (n.primeFactors.filter (fun p => Y < p ^ 2))).card := card_le_card hs
      _ = (n.primeFactors.filter (fun p => Y < p ^ 2)).card *
          (n.primeFactors.filter (fun p => Y < p ^ 2)).card := card_product _ _
      _ ≤ 5 * 5 := Nat.mul_le_mul hTcard hTcard
      _ = 25 := by norm_num
  apply key
  intro z hz
  obtain ⟨_, hp, hq, hpY, hqY, c, _, heq⟩ := mem_filter.mp hz
  have hpd : z.1 ∣ n := by
    rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hqd : z.2 ∣ n := by
    rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [mem_product]
  exact ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩, hpY⟩,
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqd, hn0⟩, hqY⟩⟩
