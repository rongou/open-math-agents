import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H1.R3.H2.R1.H1
-- Credit: @mjsechrest2

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3_H2_R1.H1 := by
  intro a c S ha hc hS u heq
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    obtain ⟨hsp, hndvd⟩ := hS s hs
    have hne2 : s ≠ 2 := by
      rintro rfl
      apply hndvd
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
    exact hsp.odd_of_ne_two hne2
  have hdvd_prod : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    have h2 : ∀ s ∈ S, (2 : ℕ) ∣ 1 + s := by
      intro s hs
      obtain ⟨k, hk⟩ := hodd s hs
      exact ⟨k + 1, by omega⟩
    calc
      2 ^ S.card = ∏ _s ∈ S, (2 : ℕ) := by rw [Finset.prod_const]
      _ ∣ ∏ s ∈ S, (1 + s) := Finset.prod_dvd_prod_of_dvd _ _ h2
  have hdvd_rhs : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have hmul : 2 ^ S.card ∣ u * ∏ s ∈ S, (1 + s) := dvd_mul_of_dvd_right hdvd_prod u
    rw [heq] at hmul
    have hrhs : (2 * (2 ^ a * c)) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
      rw [pow_succ']
      ring
    rwa [hrhs] at hmul
  have hodd_prod : Odd (c * ∏ s ∈ S, s) := by
    apply Odd.mul hc
    clear heq hdvd_rhs hdvd_prod hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      rw [Finset.prod_insert hx]
      exact (hodd x (Finset.mem_insert_self x T)).mul
        (ih fun s hs => hodd s (Finset.mem_insert_of_mem hs))
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ s ∈ S, s) := by
    apply Nat.Coprime.pow_left
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hodd_prod.not_two_dvd_nat
  have hpow_dvd : 2 ^ S.card ∣ 2 ^ (a + 1) := hcop.dvd_of_dvd_mul_right hdvd_rhs
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow_dvd
