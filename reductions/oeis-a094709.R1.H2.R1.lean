import OMAReductions.R_oeis_a094709_R1
import Mathlib

/-
prime(4)#, prime(5)# and prime(6)# each have an explicit
offset k making both neighbors prime. The leftover is every n > 6.
-/

namespace OMA.R_oeis_a094709_R1_H2_R1

private theorem nth_at (i p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  simpa [hc] using Nat.nth_count hp

private theorem p2 : Nat.nth Nat.Prime 0 = 2 := nth_at 0 2 (by decide) (by decide +kernel)
private theorem p3 : Nat.nth Nat.Prime 1 = 3 := nth_at 1 3 (by decide) (by decide +kernel)
private theorem p5 : Nat.nth Nat.Prime 2 = 5 := nth_at 2 5 (by decide) (by decide +kernel)
private theorem p7 : Nat.nth Nat.Prime 3 = 7 := nth_at 3 7 (by decide) (by decide +kernel)
private theorem p11 : Nat.nth Nat.Prime 4 = 11 := nth_at 4 11 (by decide) (by decide +kernel)
private theorem p13 : Nat.nth Nat.Prime 5 = 13 := nth_at 5 13 (by decide) (by decide +kernel)

private theorem primorial_4 : OMA.S_oeis_a094709.primorial 4 = 210 := by
  unfold OMA.S_oeis_a094709.primorial
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
  rw [p2, p3, p5, p7]
  norm_num

private theorem primorial_5 : OMA.S_oeis_a094709.primorial 5 = 2310 := by
  unfold OMA.S_oeis_a094709.primorial
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ]
  rw [p2, p3, p5, p7, p11]
  norm_num

private theorem primorial_6 : OMA.S_oeis_a094709.primorial 6 = 30030 := by
  unfold OMA.S_oeis_a094709.primorial
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
  rw [p2, p3, p5, p7, p11, p13]
  norm_num

private theorem at_4 :
    ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial 4 ∧ (OMA.S_oeis_a094709.primorial 4 - k).Prime ∧ (OMA.S_oeis_a094709.primorial 4 + k).Prime := by
  refine ⟨13, ?_, ?_, ?_⟩
  · rw [primorial_4]; decide
  · rw [primorial_4]; norm_num
  · rw [primorial_4]; norm_num

private theorem at_5 :
    ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial 5 ∧ (OMA.S_oeis_a094709.primorial 5 - k).Prime ∧ (OMA.S_oeis_a094709.primorial 5 + k).Prime := by
  refine ⟨1, ?_, ?_, ?_⟩
  · rw [primorial_5]; decide
  · rw [primorial_5]; norm_num
  · rw [primorial_5]; norm_num

private theorem at_6 :
    ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial 6 ∧ (OMA.S_oeis_a094709.primorial 6 - k).Prime ∧ (OMA.S_oeis_a094709.primorial 6 + k).Prime := by
  refine ⟨17, ?_, ?_, ?_⟩
  · rw [primorial_6]; decide
  · rw [primorial_6]; norm_num
  · rw [primorial_6]; norm_num

private theorem band (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 6) :
    ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime := by
  interval_cases n
  · exact at_4
  · exact at_5
  · exact at_6

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 6 →
    ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 6 < n →
    ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime

theorem H1_holds : H1 := by
  intro n hgt hle
  exact band n (Nat.succ_le_of_lt hgt) hle

theorem main : H1 → H2 → OMA.R_oeis_a094709_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 6
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a094709_R1_H2_R1
