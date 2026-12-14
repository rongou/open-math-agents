import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

open scoped BigOperators

private theorem product_parity (S : Finset ℕ)
    (hS : ∀ s ∈ S, ¬ 2 ∣ s) :
    (2 ^ S.card ∣ ∏ s ∈ S, (1 + s)) ∧ ¬ 2 ∣ ∏ s ∈ S, s := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s T hs ih =>
      have hsOdd : ¬ 2 ∣ s := hS s (Finset.mem_insert_self s T)
      have hsEven : 2 ∣ 1 + s := by
        rw [Nat.dvd_iff_mod_eq_zero] at hsOdd ⊢
        omega
      obtain ⟨hdiv, hodd⟩ :=
        ih (fun t ht => hS t (Finset.mem_insert_of_mem ht))
      constructor
      · rw [Finset.card_insert_of_notMem hs, Finset.prod_insert hs, pow_succ,
          mul_comm (2 ^ T.card) 2]
        exact mul_dvd_mul hsEven hdiv
      · rw [Finset.prod_insert hs]
        intro h
        exact (Nat.prime_two.dvd_mul.mp h).elim hsOdd hodd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro a c S ha hc hS u heq
  have hbEven : 2 ∣ 2 ^ a * c := by
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
    refine ⟨2 ^ b * c, ?_⟩
    rw [pow_succ]
    ac_rfl
  have hSodd : ∀ s ∈ S, ¬ 2 ∣ s := by
    intro s hs h
    rcases (Nat.dvd_prime (hS s hs).1).mp h with h | h
    · omega
    · exact (hS s hs).2 (h ▸ hbEven)
  have hcOdd : ¬ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hc
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  obtain ⟨hprod, hprodOdd⟩ := product_parity S hSodd
  have hdiv : 2 ^ S.card ∣ u * (∏ s ∈ S, (1 + s)) := by
    obtain ⟨w, hw⟩ := hprod
    refine ⟨u * w, ?_⟩
    rw [hw]
    ac_rfl
  have hnorm : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by
    rw [pow_succ]
    ac_rfl
  rw [heq, hnorm, mul_assoc] at hdiv
  by_contra hbudget
  obtain ⟨d, hd⟩ : ∃ d : ℕ, S.card = (a + 1) + (d + 1) :=
    ⟨S.card - (a + 2), by omega⟩
  obtain ⟨w, hw⟩ := hdiv
  rw [hd, pow_add 2 (a + 1) (d + 1), pow_succ 2 d] at hw
  have hcancel : c * (∏ s ∈ S, s) = 2 * (2 ^ d * w) := by
    apply mul_left_cancel₀ (show (2 : ℕ) ^ (a + 1) ≠ 0 by positivity)
    calc
      2 ^ (a + 1) * (c * (∏ s ∈ S, s)) =
          (2 ^ (a + 1) * (2 ^ d * 2)) * w := hw
      _ = 2 ^ (a + 1) * (2 * (2 ^ d * w)) := by ac_rfl
  exact (Nat.prime_two.dvd_mul.mp ⟨2 ^ d * w, hcancel⟩).elim hcOdd hprodOdd
