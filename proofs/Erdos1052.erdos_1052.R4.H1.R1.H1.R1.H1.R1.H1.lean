import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1
import Mathlib

namespace LTE3

theorem lte3 (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    (1 + p ^ e).factorization 3 =
      if p % 3 = 2 ∧ Odd e then (1 + p).factorization 3 + e.factorization 3 else 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simp only [Nat.factorization_def _ Nat.prime_three]
  split_ifs with h
  · obtain ⟨h2, ho⟩ := h
    have hd : 3 ∣ p + 1 := by omega
    have hx : ¬ 3 ∣ p := by omega
    have key := padicValNat.pow_add_pow (p := 3) (by decide) hd hx ho
    rw [one_pow] at key
    rw [add_comm 1 (p ^ e), add_comm 1 p]
    exact key
  · apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h3 with h0 | h1 | h2
    · have : (p ^ e) % 3 = 0 := by rw [Nat.pow_mod, h0, zero_pow he.ne']; norm_num
      omega
    · have : (p ^ e) % 3 = 1 := by rw [Nat.pow_mod, h1, one_pow]; norm_num
      omega
    · have hev : Even e := by
        rw [← Nat.not_odd_iff_even]
        exact fun ho => h ⟨h2, ho⟩
      obtain ⟨k, rfl⟩ := hev
      have : (p ^ (k + k)) % 3 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p 2 3, h2]
        norm_num
      omega

end LTE3

open LTE3 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1.H1 := by
  exact fun p e hp he => lte3 p e hp he
