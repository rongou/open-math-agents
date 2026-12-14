import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2

/-! A prime cutoff separates the joint density estimate from single-translate exceptions. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2_H1_R1

open scoped Classical

/-- The sieve restricted to prime factors above the scale-dependent cutoff
has a lower bound with at most polynomial loss in the cutoff parameter. -/
def H1 : Prop :=
  ∀ L : ℕ, 6 ≤ L → ∀ d : ℕ, 2 ≤ d → ∃ a : ℕ, ∀ k : ℕ, 2 ≤ k →
    ∀ T : ℕ, ∃ t ≥ T, let N := 2 ^ (d * t)
      N ≤ k ^ a * ((Finset.range N).filter fun m =>
        ∀ j ∈ Finset.Icc 1 L, ∀ p : ℕ, p.Prime → 2 * L < p →
          N < p ^ k → p ∣ m+j → p ∣ (m+j).centralBinom).card

/-- For a single translate the exceptional set below the cutoff decays
faster than any inverse power of the cutoff parameter. -/
def H2 : Prop :=
  ∀ L a : ℕ, ∃ k : ℕ, 2 ≤ k ∧ ∃ B : ℕ, ∀ N ≥ B, ∀ j ∈ Finset.Icc 1 L,
    (2 * (Finset.Icc 1 L).card * k ^ a) * ((Finset.range N).filter fun m =>
      ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ p ^ k ≤ N ∧ p ∣ m+j ∧
        ¬ p ∣ (m+j).centralBinom).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2.H1 := by
  classical
  intro hlarge hsmall L hL d hd
  obtain ⟨a, ha⟩ := hlarge L hL d hd
  obtain ⟨k, hk, B, hB⟩ := hsmall L a
  refine ⟨2 * k ^ a, fun T => ?_⟩
  obtain ⟨t, ht, hcount⟩ := ha k hk (max T B)
  let N := 2 ^ (d*t)
  have hBN : B ≤ N := by
    have h₁ : t ≤ d*t := Nat.le_mul_of_pos_left t (by omega)
    exact le_trans (by omega : B ≤ d*t) Nat.lt_two_pow_self.le
  let J := Finset.Icc 1 L
  let A := (Finset.range N).filter fun m =>
    ∀ j ∈ J, ∀ p : ℕ, p.Prime → 2 * L < p →
      N < p ^ k → p ∣ m+j → p ∣ (m+j).centralBinom
  let E := fun j : ℕ => (Finset.range N).filter fun m =>
    ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ p ^ k ≤ N ∧ p ∣ m+j ∧
      ¬ p ∣ (m+j).centralBinom
  let U := J.biUnion E
  change N ≤ k ^ a * A.card at hcount
  have hJ : 0 < J.card := Finset.card_pos.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsum : ∑ j ∈ J, (2 * J.card * k ^ a) * (E j).card ≤ J.card * N := by
    simpa [J, E] using Finset.sum_le_sum (fun j hj => hB N hBN j hj)
  rw [← Finset.mul_sum] at hsum
  have hU : 2 * k ^ a * U.card ≤ N := by
    refine Nat.le_of_mul_le_mul_left ?_ hJ
    calc
      J.card * (2 * k ^ a * U.card) = (2 * J.card * k ^ a) * U.card := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Finset.card_biUnion_le)).trans hsum
  refine ⟨t, by omega, le_trans ?_ (Nat.mul_le_mul_left _ (Finset.card_le_card (s := A \ U) ?_))⟩
  · have hsize := Finset.card_sdiff_add_card_inter A U
    have hI : (A ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
    have hmul := Nat.mul_le_mul_left (2 * k ^ a)
      (by omega : A.card ≤ (A \ U).card + U.card)
    rw [Nat.mul_add] at hmul
    change N ≤ 2 * k ^ a * (A \ U).card
    nlinarith only [hcount, hU, hmul]
  · intro m hm
    obtain ⟨hmA, hmU⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hmN, hmP⟩ := Finset.mem_filter.mp hmA
    refine Finset.mem_filter.mpr ⟨hmN, ?_⟩
    intro j hj hjL p hp hpL hpdiv
    have hjJ : j ∈ J := Finset.mem_Icc.mpr ⟨hj, hjL⟩
    have hbin : p ∣ (m+j).centralBinom := by
      by_cases hcut : p ^ k ≤ N
      · by_contra hn
        exact hmU (Finset.mem_biUnion.mpr ⟨j, hjJ, Finset.mem_filter.mpr
          ⟨hmN, p, hp, hpL, hcut, hpdiv, hn⟩⟩)
      · exact hmP j hjJ p hp hpL (by omega) hpdiv
    have hpos := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos (m+j)).ne').1
      (show p ^ 1 ∣ (m+j).centralBinom by simpa using hbin)
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p ((m+j)+(m+j))))] at hpos
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
    exact ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2_H1_R1
