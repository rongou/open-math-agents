import OMAStatements.S_oeis_a268466
import Mathlib

namespace OMA.A268466Aux

open Finset

theorem geom_mod_two (m : ℕ) (hm : m % 2 = 1) (n : ℕ) :
    (∑ i ∈ range n, m ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hm, one_pow]
    omega

theorem not_modEq (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm1 : 1 < m) (hm2 : m ≤ 2 ^ k) :
    ¬ m ^ m ≡ 1 [MOD 2 ^ k] := by
  intro h
  obtain he | ho := Nat.even_or_odd m
  · have h2 : m ^ m % 2 = 1 % 2 := h.of_dvd (dvd_pow_self 2 (by omega))
    rw [Nat.pow_mod, Nat.even_iff.1 he, zero_pow (by omega)] at h2
    omega
  · have hd : 2 ^ k ∣ (m - 1) * ∑ i ∈ range m, m ^ i := by
      rw [mul_comm, geom_sum_mul_of_one_le (by omega)]
      exact h.symm.dvd'
    have hS : Odd (∑ i ∈ range m, m ^ i) := by
      rw [Nat.odd_iff, geom_mod_two m (Nat.odd_iff.1 ho) m, Nat.odd_iff.1 ho]
    have := Nat.le_of_dvd (by omega)
      (((Nat.coprime_two_left.2 hS).pow_left k).dvd_of_dvd_mul_right hd)
    omega

theorem a_pow (k : ℕ) (hk : 1 ≤ k) : OMA.S_oeis_a268466.a (2 ^ k) = 2 ^ k + 1 := by
  unfold OMA.S_oeis_a268466.a
  have hmem : 2 ^ k + 1 ∈ {m : ℕ | 1 < m ∧ m ^ m ≡ 1 [MOD 2 ^ k]} := by
    refine ⟨by have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega, ?_⟩
    have h1 : 2 ^ k + 1 ≡ 1 [MOD 2 ^ k] := by simp [Nat.ModEq]
    simpa using h1.pow _
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun m hm => ?_)
  by_contra hlt
  exact not_modEq k hk m hm.1 (by omega) hm.2

end OMA.A268466Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a268466.main := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ (k + 1))
    (fun x y h => by simpa using Nat.pow_right_injective (le_refl 2) h) fun k => ⟨?_, ?_⟩
  · have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  · rw [OMA.A268466Aux.a_pow (k + 1) (by omega), (even_two.pow_of_ne_zero (by omega) : Even (2 ^ (k + 1))).neg_one_pow]
    simp

