import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.Order.Filter.AtTopBot.Basic

-- Credit: @Ho2ru

/-!
For an odd multiplier `m`, the Fermat number `2^(2^k)+1` divides `2^(2^k*m)+1`.
When `k ≥ 2`, every prime factor of that Fermat number exceeds `2^(k+2)`.
Thus if `m ≤ 2^(k+2)`, any non-Wieferich prime factor of the Fermat number
also gives a witness for the full exponent. Powers of two show that the
eventual Fermat-number hypothesis follows from the target.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1_H2_R2

open Filter

namespace Detail

theorem witness_of_fermat {k m p : ℕ} (hk : 2 ≤ k) (hodd : Odd m)
    (hm : m ≤ 2 ^ (k + 2)) (hp : p.Prime) (hd : p ∣ Nat.fermatNumber k)
    (hw : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ (2 ^ k * m) + 1 ∧
      ¬ q ∣ 2 ^ k * m ∧ ¬ q ^ 2 ∣ 2 ^ (q - 1) - 1 := by
  obtain ⟨j, hj⟩ := Nat.fermat_primeFactors_one_lt k p (by omega) hp hd
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have he : j = 0 := by omega
    exact hp.ne_one (by simpa [he] using hj)
  have hbase : 2 ^ (k + 2) ≤ j * 2 ^ (k + 2) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ (k + 2)) hj1
  have hmp : m < p := by omega
  have hp2 : p ≠ 2 := (Nat.odd_fermatNumber k).ne_two_of_dvd_nat hd
  have htwo : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by
    have := hp.two_le
    omega)
  have hfactor : Nat.fermatNumber k ∣ 2 ^ (2 ^ k * m) + 1 := by
    simpa only [Nat.fermatNumber, pow_mul, one_pow] using
      hodd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k) : ℕ) 1
  refine ⟨p, hp, hd.trans hfactor, ?_, hw⟩
  intro h
  obtain h | h := hp.dvd_mul.mp h
  · exact htwo (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt hodd.pos hmp h

/-- A lower bound on the Fermat index follows from a lower bound on an exponent in this range. -/
theorem index_ge_of_large_exponent {K k m : ℕ}
    (hm : m ≤ 2 ^ (k + 2))
    (hn : 2 ^ K * 2 ^ (K + 2) + 1 ≤ 2 ^ k * m) : K ≤ k := by
  by_contra h
  have hpow : (2 : ℕ) ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow' : (2 : ℕ) ^ (k + 2) ≤ 2 ^ (K + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : 2 ^ k * m ≤ 2 ^ K * 2 ^ (K + 2) :=
    Nat.mul_le_mul hpow (hm.trans hpow')
  omega

end Detail

/-- Eventually each Fermat number has a non-Wieferich prime factor. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fermatNumber k ∧
    ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1

/-- The remaining exponents eventually have a non-Wieferich prime factor that
does not divide the exponent. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (¬ ∃ k m : ℕ, 2 ≤ k ∧ Odd m ∧ m ≤ 2 ^ (k + 2) ∧ n = 2 ^ k * m) →
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n + 1 ∧ ¬ p ∣ n ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1.H2 := by
  intro hf hc
  unfold OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1.H2
  obtain ⟨K, hK⟩ := eventually_atTop.mp hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  refine eventually_atTop.mpr ⟨max N (2 ^ K * 2 ^ (K + 2) + 1), ?_⟩
  intro n hn
  by_cases hh : ∃ k m : ℕ, 2 ≤ k ∧ Odd m ∧ m ≤ 2 ^ (k + 2) ∧ n = 2 ^ k * m
  · obtain ⟨k, m, hk, hodd, hm, rfl⟩ := hh
    have hcut : 2 ^ K * 2 ^ (K + 2) + 1 ≤ 2 ^ k * m :=
      (le_max_right _ _).trans hn
    obtain ⟨p, hp, hd, hw⟩ := hK k (Detail.index_ge_of_large_exponent hm hcut)
    exact Detail.witness_of_fermat hk hodd hm hp hd hw
  · exact hN n ((le_max_left _ _).trans hn) hh

/-- At powers of two the original eventual statement itself gives the Fermat conclusion. -/
theorem lossless (h : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1.H2) : H1 ∧ H2 := by
  unfold OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1.H2 at h
  refine ⟨?_, h.mono fun _ hn _ => hn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro k hk
  obtain ⟨p, hp, hd, _, hw⟩ := hN (2 ^ k) (hk.trans k.lt_two_pow_self.le)
  exact ⟨p, hp, hd, hw⟩

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1_H2_R2
