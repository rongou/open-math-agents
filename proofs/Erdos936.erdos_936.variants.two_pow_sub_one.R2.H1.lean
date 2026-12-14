import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_sub_one_R2
import Mathlib

-- Original proof by @Raimo33. Apply LTE in each order to the same power.
theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R2.H1 := by
  intro p n hp h₂ hn h
  haveI : Fact p.Prime := ⟨hp⟩
  have hp' := hp.two_le
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 h₂.symm
  have fermat : p ∣ 2 ^ (p - 1) - 1 := by
    have e := Nat.ModEq.pow_totient cop
    rw [Nat.totient_prime hp] at e
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp e.symm
  have lte (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : p ∣ 2^a - 1) :
      padicValNat p (2^(a*b)-1) = padicValNat p (2^a-1) + padicValNat p b := by
    simpa [pow_mul] using padicValNat.pow_sub_pow (p := p) (y := 1)
      (hp.odd_of_ne_two h₂) (Nat.one_lt_two_pow ha) (by simpa using hd)
      (fun e => h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow e))) hb
  have e := lte n (p-1) hn (by omega) h
  have e' := lte (p-1) n (by omega) hn fermat
  have zero : padicValNat p (p-1) = 0 :=
    padicValNat.eq_zero_of_not_dvd fun d => by
      have := Nat.le_of_dvd (by omega) d
      omega
  rw [zero, add_zero, mul_comm n] at e
  exact e.symm.trans e'
