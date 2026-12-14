import OMAReductions.R_mo_243771_R1_H2_R1
import Mathlib

open scoped Nat

namespace OMA.Mo243771HalfWilson

lemma desc_cast (p K : ℕ) (hp : p = 2 * K + 1) :
    ∀ j, j ≤ K → (((2 * K).descFactorial j : ℕ) : ZMod p) = (-1) ^ j * (j ! : ℕ) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), Nat.factorial_succ, Nat.cast_mul]
    have hcast : (((2 * K - j : ℕ)) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      have hsum : (2 * K - j) + (j + 1) = p := by omega
      have h0 : (((2 * K - j) + (j + 1) : ℕ) : ZMod p) = 0 := by
        rw [hsum]; exact ZMod.natCast_self p
      push_cast at h0 ⊢
      linear_combination h0
    rw [hcast]
    push_cast
    ring

lemma half_fact_sq (p K : ℕ) [Fact p.Prime] (hp : p = 2 * K + 1) (hK : Odd K) :
    ((K ! : ℕ) : ZMod p) * ((K ! : ℕ) : ZMod p) = 1 := by
  have hw : (((p - 1)! : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma (p := p)
  have hp1 : p - 1 = 2 * K := by omega
  rw [hp1, ← Nat.factorial_mul_descFactorial (show K ≤ 2 * K by omega),
    show 2 * K - K = K by omega, Nat.cast_mul, desc_cast p K hp K le_rfl, hK.neg_one_pow] at hw
  linear_combination -hw

end OMA.Mo243771HalfWilson

open OMA.Mo243771HalfWilson in
theorem OMA.solution : OMA.R_mo_243771_R1_H2_R1.H3 := by
  intro p q k hp hp5 hp4 hq hqp hk hcase
  by_contra hlt
  have hkK : k = (p - 1) / 2 := by omega
  haveI : Fact p.Prime := ⟨hp⟩
  set K := (p - 1) / 2 with hKdef
  have hpK : p = 2 * K + 1 := by omega
  have hKodd : Odd K := ⟨(p - 3) / 4, by omega⟩
  have hsq := half_fact_sq p K hpK hKodd
  have hpm : ((K ! : ℕ) : ZMod p) = 1 ∨ ((K ! : ℕ) : ZMod p) = -1 := mul_self_eq_one_iff.mp hsq
  subst hkK
  have hq1 : (q : ZMod p) = 1 ∨ (q : ZMod p) = -1 := by
    rcases hcase with ⟨_, hmod⟩ | hmul
    · rw [← ZMod.natCast_eq_natCast_iff] at hmod
      rw [hmod]; exact hpm
    · have hev : ((-1 : ZMod p)) ^ (K + 1) = 1 := (show Even (K + 1) from hKodd.add_one).neg_one_pow
      rw [hev] at hmul
      rcases hpm with h | h
      · rw [h, mul_one] at hmul; exact Or.inl hmul
      · rw [h] at hmul; right; linear_combination -hmul
  rcases hq1 with h | h
  · have : q % p = 1 % p := (ZMod.natCast_eq_natCast_iff' q 1 p).mp (by simpa using h)
    rw [Nat.mod_eq_of_lt hqp, Nat.mod_eq_of_lt (by omega)] at this
    subst this; exact Nat.not_prime_one hq
  · have h0 : ((q + 1 : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hle : q + 1 = p := le_antisymm (by omega) (Nat.le_of_dvd (by omega) h0)
    have h2 : 2 ∣ q := ⟨K, by omega⟩
    rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
