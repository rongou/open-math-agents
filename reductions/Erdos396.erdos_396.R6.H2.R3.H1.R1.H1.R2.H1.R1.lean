import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2

/-! Count smooth integers by summing over rough divisors with small cofactors. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2_H1_R1

open Finset Nat
open scoped Classical

/-- Reciprocal mass of rough divisors with smooth complementary range.
Products of u primes between the (u+1)-st root of T and the u-th
root of T/2 give a positive contribution by the prime reciprocal estimate. -/
def H1 : Prop := ∀ M u : ℕ, 0 < M → 0 < u →
  ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ T ≥ N,
    let D := (range T).filter fun d => 0 < d ∧ 2*d ≤ T ∧ d.Coprime M ∧
      (T/d)^u ≤ T ∧ ∀ p : ℕ, p.Prime → p ∣ d → p^u ≤ T ∧ T < p^(u+1)
    b ≤ ∑ d ∈ D, (1 : ℝ) / d

/-- Lower count of positive multiples with a cofactor coprime to M,
obtained by taking cofactors congruent to one modulo M. -/
def H2 : Prop := ∀ M T d : ℕ, 0 < M → 0 < d → 2*d ≤ T →
  (T : ℝ) / (2 * M) * (1 / d) ≤
    ((range T).filter fun n => 0 < n ∧ ∃ m : ℕ, n = d*m ∧ m.Coprime M).card

/-- An integer below T has at most u prime factors above the (u+1)-st
root of T, counted with multiplicity. Their subproducts give at most
two to the u distinct rough divisors. -/
def H3 : Prop := ∀ u T : ℕ, ∀ D S : Finset ℕ,
  (∀ d ∈ D, 0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → T < p^(u+1)) →
  (∀ n ∈ S, 0 < n ∧ n < T) →
  (∑ d ∈ D, (S.filter fun n => d ∣ n).card) ≤ 2^u * S.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2.H1 := by
  classical
  intro mass multiples multiplicity M u hM hu
  obtain ⟨b, hb, N, hN⟩ := mass M u hM hu
  refine ⟨b / (2 * M * (2:ℝ)^u), by positivity, N, ?_⟩
  intro T hT
  let D := (range T).filter fun d => 0 < d ∧ 2*d ≤ T ∧ d.Coprime M ∧
    (T/d)^u ≤ T ∧ ∀ p : ℕ, p.Prime → p ∣ d → p^u ≤ T ∧ T < p^(u+1)
  let S := (range T).filter fun n => 0 < n ∧ n.Coprime M ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  have bound := multiplicity u T D S (by
    intro d hd
    have h := (mem_filter.mp hd).2
    exact ⟨h.1, fun p hp hpd => (h.2.2.2.2 p hp hpd).2⟩) (by
    intro n hn
    exact ⟨(mem_filter.mp hn).2.1, mem_range.mp (mem_filter.mp hn).1⟩)
  have each (d : ℕ) (hd : d ∈ D) :
      (T : ℝ) / (2*M) * (1 / d) ≤ ((S.filter fun n => d ∣ n).card : ℝ) := by
    obtain ⟨hdpos, hsize, hcop, hsmall, hprime⟩ := (mem_filter.mp hd).2
    apply (multiples M T d hM hdpos hsize).trans
    exact_mod_cast (card_le_card (show ((range T).filter fun n =>
      0 < n ∧ ∃ m : ℕ, n = d*m ∧ m.Coprime M) ⊆ S.filter (fun n => d ∣ n) from by
      intro n hn
      obtain ⟨hlt, hnpos, m, rfl, hm⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hlt, hnpos, hcop.mul_left hm, ?_⟩,
        dvd_mul_right d m⟩
      intro p hp hpd
      rcases hp.dvd_mul.mp hpd with h | h
      · exact (hprime p hp h).1
      · have hmpos : 0 < m := by by_contra! hz; simp_all
        have hmt : m ≤ T/d := (Nat.le_div_iff_mul_le hdpos).mpr
          (by simpa [Nat.mul_comm] using (mem_range.mp hlt).le)
        exact (Nat.pow_le_pow_left ((Nat.le_of_dvd hmpos h).trans hmt) _).trans hsmall))
  have hl := mul_le_mul_of_nonneg_left (hN T hT)
    (show 0 ≤ (T : ℝ) / (2*M) by positivity)
  change (T : ℝ) / (2*M) * b ≤ _ * (∑ d ∈ D, (1 : ℝ) / d) at hl
  rw [mul_sum] at hl
  have hsum := hl.trans (sum_le_sum each)
  have hreal : (∑ d ∈ D, ((S.filter fun n => d ∣ n).card : ℝ)) ≤
      (2 : ℝ)^u * S.card := by exact_mod_cast bound
  have hfinal := hsum.trans hreal
  have hScard : S.card ≤ ((range T).filter fun n => n.Coprime M ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T).card := by
    apply card_le_card
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.2⟩
  apply le_trans _ (by exact_mod_cast hScard : (S.card : ℝ) ≤ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hfinal
  linarith only [hfinal]

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2_H1_R1
