import OMAReductions.R_OeisA230718_conjecture_R1_H1_R1

/- A modulo-four obstruction to odd exponents in the suffix equation. -/

open Finset

namespace OMA.R_OeisA230718_conjecture_R1_H1_R1_H2_R1

private theorem odd_power_mod_four (n i : ℕ) (hn : 2 ≤ n) (ho : Odd n) :
    (i : ZMod 4) ^ n = if Odd i then (i : ZMod 4) else 0 := by
  have hcast : ((i % 4 : ℕ) : ZMod 4) = i := ZMod.natCast_mod i 4
  have hodd : Odd i ↔ Odd (i % 4) := by
    simp only [Nat.odd_iff]
    omega
  simp only [← hcast, hodd]
  have hlt : i % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize i % 4 = r at *
  interval_cases r
  · simp [Nat.odd_iff, show n ≠ 0 by omega]
  · simp
  · change (2 : ZMod 4) ^ n = if Odd (2 : ℕ) then 2 else 0
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, pow_add, show (2 : ZMod 4) ^ 2 = 0 by decide]
    simp [Nat.odd_iff]
  · have hm : (3 : ZMod 4) = -1 := by decide
    simp [Nat.odd_iff, hm, ho.neg_one_pow]

private theorem prefix_mod_four (n N : ℕ) (hn : 2 ≤ n) (ho : Odd n) :
    (∑ i ∈ range N, (i : ZMod 4) ^ n) = ((N / 2 : ℕ) : ZMod 4) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, odd_power_mod_four n N hn ho]
    by_cases h : Odd N
    · rw [if_pos h, show (N + 1) / 2 = N / 2 + 1 by
          simp only [Nat.odd_iff] at h; omega]
      have hN : (N : ZMod 4) = 2 * ((N / 2 : ℕ) : ZMod 4) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          congrArg (fun x : ℕ => (x : ZMod 4)) (show N = 2 * (N / 2) + 1 by
          simp only [Nat.odd_iff] at h; omega)
      rw [hN]
      push_cast
      ring
    · rw [if_neg h, add_zero, show (N + 1) / 2 = N / 2 by
          simp only [Nat.odd_iff] at h; omega]

private theorem odd_endpoint_contradiction (m l : ℕ) :
    ((m : ZMod 4) ^ 2 - (l : ZMod 4) ^ 2) ≠ 2 * (m : ZMod 4) + 1 := by
  have hm : ((m % 4 : ℕ) : ZMod 4) = m := ZMod.natCast_mod m 4
  have hl : ((l % 4 : ℕ) : ZMod 4) = l := ZMod.natCast_mod l 4
  rw [← hm, ← hl]
  have hm4 : m % 4 < 4 := Nat.mod_lt _ (by decide)
  have hl4 : l % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize m % 4 = a at *
  generalize l % 4 = b at *
  interval_cases a <;> interval_cases b <;> decide

/-- All solutions above exponent three have even exponent. -/
theorem exponent_even {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : Even n := by
  by_contra hnEven
  have ho : Odd n := Nat.not_even_iff_odd.mp hnEven
  have hNodd := OMA.R_OeisA230718_conjecture_R1_H1_R1.odd_endpoint_of_eq hn hN hk he
  have hkle : k ≤ N := by have := (mem_Icc.mp hk).2; omega
  have hcast : (∑ i ∈ Ico k N, (i : ZMod 4) ^ n) = (N : ZMod 4) ^ n := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using congrArg (fun x : ℕ => (x : ZMod 4)) he
  have hcon := sum_Ico_consecutive (fun i : ℕ => (i : ZMod 4) ^ n)
    (Nat.zero_le k) hkle
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, hcast, prefix_mod_four n k (by omega) ho,
    prefix_mod_four n N (by omega) ho, odd_power_mod_four n N (by omega) ho,
    if_pos hNodd] at hcon
  have hNcast : (N : ZMod 4) = 2 * ((N / 2 : ℕ) : ZMod 4) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          congrArg (fun x : ℕ => (x : ZMod 4)) (show N = 2 * (N / 2) + 1 by
      simp only [Nat.odd_iff] at hNodd; omega)
  exact odd_endpoint_contradiction (N / 2) (k / 2) (by rw [← hNcast, ← hcon]; abel)


private def EvenObstruction : Prop :=
  ∀ n N k : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N - 2) →
    (∑ i ∈ Ico k N, i ^ n) = N ^ n → Even n

/-- Odd exponents cannot occur in a suffix witness. -/
def H1 : Prop := EvenObstruction

theorem even_exponents : H1 := fun _ _ _ => exponent_even

/-- It suffices to find a suffix witness with an even exponent. -/
def H2 : Prop :=
  EvenObstruction →
    ∃ n N k : ℕ, 3 < n ∧ Even n ∧ 3 ≤ N ∧ Odd N ∧ k ∈ Icc 1 (N - 2) ∧
      (N - 1) ^ n + (N - 2) ^ n ≤ N ^ n ∧
      (∑ i ∈ Ico k N, i ^ n) = N ^ n

theorem main : H1 → H2 → OMA.R_OeisA230718_conjecture_R1_H1_R1.H2 := by
  intro hEven hSearch
  obtain ⟨n, N, k, hn, _, hN, hodd, hk, hp, he⟩ := hSearch hEven
  refine ⟨n, N, k, hn, hN, hodd, hk, hp, ?_⟩
  intro p hmem _
  rw [he, Nat.mul_comm n, pow_mul]
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hd := (hp.pow_dvd_iff_le_factorization (by omega : N ≠ 0)).mpr le_rfl
  exact pow_dvd_pow_of_dvd hd n

end OMA.R_OeisA230718_conjecture_R1_H1_R1_H2_R1
