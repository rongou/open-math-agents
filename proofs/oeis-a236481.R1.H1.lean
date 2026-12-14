import OMAReductions.R_oeis_a236481_R1

open OMA.S_oeis_a236481

namespace OMA.P_oeis_a236481_R1_H1

/-- Every prime of index at least one (0-indexed) is odd, so consecutive ones differ by at least 2. -/
theorem nth_prime_odd {i : ℕ} (hi : 1 ≤ i) : Odd (Nat.nth Nat.Prime i) := by
  have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
  refine hp.odd_of_ne_two ?_
  intro h
  rw [← Nat.nth_prime_zero_eq_two] at h
  have := Nat.nth_injective Nat.infinite_setOfPred_prime h
  omega

theorem nth_prime_step {i : ℕ} (hi : 1 ≤ i) :
    Nat.nth Nat.Prime i + 2 ≤ Nat.nth Nat.Prime (i + 1) := by
  have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  obtain ⟨u, hu⟩ := nth_prime_odd hi
  obtain ⟨v, hv⟩ := nth_prime_odd (show 1 ≤ i + 1 by omega)
  omega

/-- Gaps between primes of index at least one are at least twice the index gap. -/
theorem nth_prime_gap {i : ℕ} (hi : 1 ≤ i) (d : ℕ) :
    Nat.nth Nat.Prime i + 2 * d ≤ Nat.nth Nat.Prime (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := nth_prime_step (i := i + d) (by omega)
    rw [← Nat.add_assoc]
    omega

theorem two_le_prime (n : ℕ) : 2 ≤ prime n := (Nat.prime_nth_prime _).two_le

end OMA.P_oeis_a236481_R1_H1

open OMA.P_oeis_a236481_R1_H1

theorem OMA.solution : OMA.R_oeis_a236481_R1.H1 := by
  intro a b k ha hab
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set x := (prime^[k]) a with hx
    set y := ((fun y => prime (y - 1))^[k]) b with hy
    have hx2 : 2 ≤ x := by
      cases k with
      | zero => simpa [hx] using ha
      | succ k =>
        rw [hx, Function.iterate_succ_apply']
        exact two_le_prime _
    have hd : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hm : 2 ^ k * (b - a - 2) + 2 ≤ y - x := by omega
    have hgap := nth_prime_gap (i := x - 1) (by omega) (y - 1 - 1 - (x - 1))
    have hidx : x - 1 + (y - 1 - 1 - (x - 1)) = y - 1 - 1 := by omega
    rw [hidx] at hgap
    show prime x + 2 + 2 ^ (k + 1) * (b - a - 2) ≤ prime (y - 1)
    unfold prime
    rw [pow_succ]
    have h2 : 2 ^ k * 2 * (b - a - 2) = 2 * (2 ^ k * (b - a - 2)) := by ring
    rw [h2]
    omega
