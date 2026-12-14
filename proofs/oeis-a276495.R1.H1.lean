import OMAReductions.R_oeis_a276495_R1
import Mathlib

/-!
# 30666137 is a de Polignac number with n + 2^k always composite

Every n - 2^m with 2^m < n has an explicit small prime factor, and the
covering set {3, 5, 7, 13, 19, 37, 109} (all dividing 2^36 - 1) catches
n + 2^k according to k mod 36.
-/

namespace OMAW_a276495H1

def coverPrimes : List ℕ := [3, 5, 7, 13, 19, 37, 109]

def depFactors : List ℕ := [2, 3, 19, 41, 67, 71, 103, 107, 197, 1789, 1811, 2671, 5419]

theorem coverPrimes_facts :
    ∀ q ∈ coverPrimes, 2 ≤ q ∧ q ≤ 109 ∧ 2 ^ 36 % q = 1 % q := by
  decide +kernel

theorem cover_residues :
    ∀ r < 36, ∃ q ∈ coverPrimes, (30666137 + 2 ^ r) % q = 0 := by
  decide +kernel

theorem depFactors_two_le : ∀ q ∈ depFactors, 2 ≤ q := by
  decide +kernel

theorem dep_small :
    ∀ m < 25, ∃ q ∈ depFactors, (30666137 - 2 ^ m) % q = 0 ∧ q + 2 ^ m < 30666137 := by
  decide +kernel

theorem mod_reduce (q k : ℕ) (hq : 2 ^ 36 % q = 1 % q) :
    (30666137 + 2 ^ k) % q = (30666137 + 2 ^ (k % 36)) % q := by
  have hq' : 2 ^ 36 ≡ 1 [MOD q] := hq
  have h1 : (2 ^ 36) ^ (k / 36) ≡ 1 ^ (k / 36) [MOD q] := Nat.ModEq.pow (k / 36) hq'
  have hsplit : (2 : ℕ) ^ k = (2 ^ 36) ^ (k / 36) * 2 ^ (k % 36) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h2 : (2 : ℕ) ^ k ≡ 2 ^ (k % 36) [MOD q] := by
    rw [hsplit]
    have h3 : (2 ^ 36) ^ (k / 36) * 2 ^ (k % 36) ≡ 1 ^ (k / 36) * 2 ^ (k % 36) [MOD q] :=
      Nat.ModEq.mul_right (2 ^ (k % 36)) h1
    rw [one_pow, one_mul] at h3
    exact h3
  exact Nat.ModEq.add_left 30666137 h2

theorem isDePolignac : OMA.S_oeis_a276495.IsDePolignac 30666137 := by
  unfold OMA.S_oeis_a276495.IsDePolignac
  refine ⟨Nat.odd_iff.mpr (by norm_num), ?_⟩
  intro p m hp h
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hm : m < 25
  · obtain ⟨q, hqmem, hq0, hqlt⟩ := dep_small m hm
    have hq2 : 2 ≤ q := depFactors_two_le q hqmem
    have hpq : p = 30666137 - 2 ^ m := by omega
    rw [← hpq] at hq0
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hq0
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h1
    · omega
    · omega
  · have hm' : 25 ≤ m := by omega
    have hpow : (2 : ℕ) ^ 25 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm'
    have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
    omega

theorem always_composite : ∀ k : ℕ, 1 ≤ k → ¬ (30666137 + 2 ^ k).Prime := by
  intro k _ hp
  have hr : k % 36 < 36 := Nat.mod_lt _ (by norm_num)
  obtain ⟨q, hqmem, hq0⟩ := cover_residues (k % 36) hr
  obtain ⟨hq2, hq109, hqord⟩ := coverPrimes_facts q hqmem
  have hmod := mod_reduce q k hqord
  have hdvd : q ∣ 30666137 + 2 ^ k := Nat.dvd_of_mod_eq_zero (hmod.trans hq0)
  have hle : 30666137 ≤ 30666137 + 2 ^ k := Nat.le_add_right _ _
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h1
  · omega
  · omega

end OMAW_a276495H1

theorem OMA.solution : OMA.R_oeis_a276495_R1.H1 := by
  unfold OMA.R_oeis_a276495_R1.H1
  exact ⟨OMAW_a276495H1.isDePolignac, OMAW_a276495H1.always_composite⟩
