import OMAReductions.R_oeis_a036262_R1
import Mathlib

/-! We compute a finite difference table as in `Gilbreath.gilbreath_conjecture.R1.H1`.
Counting primes below each bound identifies the filtered list with the initial segment of the
prime sequence. -/

namespace OMA.Step_oeis_a036262_R1_H1

open OMA.S_oeis_a036262 (T)

/-- Below (60^2), every composite number has a proper divisor between (2) and (59). -/
private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 58).all (fun i => (n == i + 2) || (n % (i + 2) != 0))

private theorem primeTest_iff {n : ℕ} (hn : n < 3600) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hn₂, h⟩
    by_contra hnp
    have hlt := (Nat.not_prime_iff_minFac_lt hn₂).mp hnp
    have h₂ := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have h₆₀ : n.minFac < 60 := by
      by_contra! hge
      have := Nat.mul_le_mul hge hge
      rw [pow_two] at hsq
      omega
    specialize h (n.minFac - 2) (by omega)
    rw [Nat.sub_add_cancel h₂, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)] at h
    simp [hlt.ne'] at h
  · intro hp
    refine ⟨hp.two_le, fun i _ => ?_⟩
    by_cases h : i + 2 ∣ n
    · rcases hp.eq_one_or_self_of_dvd _ h with hi | hi
      · omega
      · exact Or.inl hi.symm
    · exact Or.inr fun hm => h (Nat.dvd_of_mod_eq_zero hm)

private def primesBelow (n : ℕ) : List ℕ := (List.range n).filter primeTest

private theorem primesBelow_succ (n : ℕ) (hn : n < 3600) :
    primesBelow (n + 1) = primesBelow n ++ (if n.Prime then [n] else []) := by
  rw [primesBelow, List.range_succ, List.filter_append]
  congr 1
  by_cases hp : n.Prime
  · simp [hp, (primeTest_iff hn).mpr hp]
  · have hb : primeTest n = false := Bool.eq_false_iff.mpr (mt (primeTest_iff hn).mp hp)
    simp [hp, hb]

private theorem primesBelow_length (n : ℕ) (hn : n ≤ 3600) :
    (primesBelow n).length = Nat.count Nat.Prime n := by
  induction n with
  | zero => simp [primesBelow]
  | succ n ih =>
    rw [primesBelow_succ n (by omega), List.length_append, ih (by omega), Nat.count_succ]
    split <;> rfl

private theorem primesBelow_get (n : ℕ) (hn : n ≤ 3600) (j : ℕ)
    (hj : j < (primesBelow n).length) : (primesBelow n)[j] = Nat.nth Nat.Prime j := by
  induction n with
  | zero => simp [primesBelow] at hj
  | succ n ih =>
    by_cases hp : n.Prime
    · have he : primesBelow (n + 1) = primesBelow n ++ [n] := by
        simp [primesBelow_succ n (by omega), hp]
      by_cases hj' : j < (primesBelow n).length
      · simpa only [he, List.getElem_append_left hj'] using ih (by omega) hj'
      · have hj_eq : j = (primesBelow n).length := by
          simp [he] at hj
          omega
        subst j
        simp only [he, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        rw [primesBelow_length n (by omega), Nat.nth_count hp]
    · have he : primesBelow (n + 1) = primesBelow n := by
        simp [primesBelow_succ n (by omega), hp]
      simpa only [he] using ih (by omega) (he ▸ hj)

private def firstPrimes : List ℕ := primesBelow 3582

private def nextRow (l : List ℕ) : List ℕ := List.zipWith Nat.dist l.tail l

private def row (k : ℕ) : List ℕ := nextRow^[k] firstPrimes

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem firstPrimes_length : firstPrimes.length = 501 := by decide +kernel

private theorem row_length (k : ℕ) : (row k).length = 501 - k := by
  induction k with
  | zero => exact firstPrimes_length
  | succ k ih =>
    simp only [row, Function.iterate_succ_apply', nextRow, List.length_zipWith,
      List.length_tail, min_eq_left (Nat.sub_le _ _)]
    change (row k).length - 1 = _
    omega

private theorem row_get (k j : ℕ) (hj : j < (row k).length) : (row k)[j] = T k j := by
  induction k generalizing j with
  | zero => exact primesBelow_get 3582 (by omega) j hj
  | succ k ih =>
    have he : row (k + 1) = nextRow (row k) := Function.iterate_succ_apply' ..
    simp only [he, nextRow, List.getElem_zipWith, List.getElem_tail, T]
    rw [ih, ih]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkedRows :
    (List.iterateTR nextRow (nextRow firstPrimes) 500).all (fun l => l.headD 0 == 1) =
      true := by decide +kernel

theorem leading_one (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ 500) : T k 0 = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hm : row (i + 1) ∈ List.iterateTR nextRow (nextRow firstPrimes) 500 := by
    rw [← List.iterate_eq_iterateTR, List.mem_iterate]
    exact ⟨i, by omega, Function.iterate_succ_apply ..⟩
  have h := List.all_eq_true.mp checkedRows _ hm
  have h0 : 0 < (row (i + 1)).length := by rw [row_length]; omega
  rw [beq_iff_eq, List.headD_eq_getD, List.getD_eq_getElem _ _ h0, row_get] at h
  exact h

end OMA.Step_oeis_a036262_R1_H1

theorem OMA.solution : OMA.R_oeis_a036262_R1.H1 :=
  OMA.Step_oeis_a036262_R1_H1.leading_one
