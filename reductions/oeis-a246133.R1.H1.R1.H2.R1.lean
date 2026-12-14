import OMAReductions.R_oeis_a246133_R1_H1_R1
import Mathlib.NumberTheory.Bernoulli

/-!
# Reduction of oeis-a246133.R1.H1.R1.H2 via Glaisher-Bernoulli and Tauraso mod p^6

Splits `∀ p, p.Prime → 5 ≤ p → ¬ p ^ 6 ∣ C(2p, p) - 2` into three steps:
* `H1`: Glaisher-Bernoulli criterion for Wolstenholme primes (`p^4 ∣ C(2p, p) - 2 ↔ p ∣ B_{p-3}.num`).
* `H2`: Tauraso mod `p^6` harmonic supercongruence for `p ≥ 7`.
* `H3`: Base-`p^5` non-vanishing for Wolstenholme primes `p ≥ 7`.
-/

namespace OMA.R_oeis_a246133_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (p ^ 4 ∣ Nat.centralBinom p - 2 ↔ (p : ℤ) ∣ (bernoulli (p - 3)).num)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (Nat.centralBinom p : ZMod (p ^ 6)) =
      2 + 4 * (p : ZMod (p ^ 6)) * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ +
        4 * (p : ZMod (p ^ 6)) ^ 3 * (3 : ZMod (p ^ 6))⁻¹ *
          ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ ^ 3

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → (p : ℤ) ∣ (bernoulli (p - 3)).num →
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * (3 : ZMod (p ^ 5))⁻¹ *
        ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 ≠ 0

lemma isUnit_natCast_zmod (n a : ℕ) (hcop : Nat.Coprime a n) :
    IsUnit ((a : ℕ) : ZMod n) :=
  (ZMod.isUnit_iff_coprime a n).2 hcop

lemma zmod_mul_inv_of_coprime (n a : ℕ) (hcop : Nat.Coprime a n) :
    (a : ZMod n) * ((a : ZMod n))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_natCast_zmod n a hcop)

lemma castHom_inv_of_coprime (m n : ℕ) (hmn : m ∣ n) (a : ℕ) (hcop : Nat.Coprime a n) :
    ZMod.castHom hmn (ZMod m) (((a : ZMod n))⁻¹) = ((a : ZMod m))⁻¹ := by
  have hcopm : Nat.Coprime a m := hcop.coprime_dvd_right hmn
  have hu : IsUnit ((a : ZMod m)) := isUnit_natCast_zmod m a hcopm
  have h1 : ZMod.castHom hmn (ZMod m) ((a : ZMod n) * ((a : ZMod n))⁻¹) =
      ZMod.castHom hmn (ZMod m) 1 := by
    rw [zmod_mul_inv_of_coprime n a hcop]
  rw [map_mul, map_one, map_natCast] at h1
  have h2 : (a : ZMod m) * ((a : ZMod m))⁻¹ = 1 := zmod_mul_inv_of_coprime m a hcopm
  exact hu.mul_left_cancel (h1.trans h2.symm)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246133_R1_H1_R1.H2 := by
  intro h1 h2 h3 p hp hp5 hdvd6
  by_cases hp7 : 7 ≤ p
  · have : NeZero (p ^ 6) := ⟨(pow_pos hp.pos 6).ne'⟩
    have : NeZero (p ^ 5) := ⟨(pow_pos hp.pos 5).ne'⟩
    have hdvd4 : p ^ 4 ∣ Nat.centralBinom p - 2 :=
      (pow_dvd_pow p (by omega)).trans hdvd6
    have hbern : (p : ℤ) ∣ (bernoulli (p - 3)).num := (h1 p hp hp5).1 hdvd4
    have h3ne := h3 p hp hp7 hbern
    have h2le : 2 ≤ Nat.centralBinom p := Nat.two_le_centralBinom p hp.pos
    have hcb0 : ((Nat.centralBinom p - 2 : ℕ) : ZMod (p ^ 6)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hdvd6
    have hcb2 : (Nat.centralBinom p : ZMod (p ^ 6)) = 2 := by
      rw [Nat.cast_sub h2le] at hcb0
      push_cast at hcb0
      linear_combination hcb0
    have h2eq := h2 p hp hp7
    rw [hcb2] at h2eq
    have h4mul : (4 : ZMod (p ^ 6)) * ((p : ZMod (p ^ 6)) *
        (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ +
          (p : ZMod (p ^ 6)) ^ 2 * (3 : ZMod (p ^ 6))⁻¹ *
            ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ ^ 3)) = 0 := by
      linear_combination -h2eq
    have hcop2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
    have hcop4 : Nat.Coprime 4 (p ^ 6) := by
      simpa using hcop2.pow 2 6
    have hu4 : IsUnit (4 : ZMod (p ^ 6)) := by
      exact_mod_cast isUnit_natCast_zmod (p ^ 6) 4 hcop4
    have hpmul : (p : ZMod (p ^ 6)) *
        (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ +
          (p : ZMod (p ^ 6)) ^ 2 * (3 : ZMod (p ^ 6))⁻¹ *
            ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ ^ 3) = 0 :=
      hu4.mul_left_cancel (by simpa using h4mul)
    set S6 : ZMod (p ^ 6) :=
      ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ +
        (p : ZMod (p ^ 6)) ^ 2 * (3 : ZMod (p ^ 6))⁻¹ *
          ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ ^ 3
    have hpmul_val : ((p * S6.val : ℕ) : ZMod (p ^ 6)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hpmul
    have hdvd_val : p ^ 6 ∣ p * S6.val := (ZMod.natCast_eq_zero_iff _ _).1 hpmul_val
    have hdvd5 : p ^ 5 ∣ S6.val := by
      have hmul_dvd : p * p ^ 5 ∣ p * S6.val :=
        (dvd_of_eq (show p * p ^ 5 = p ^ 6 by ring)).trans hdvd_val
      exact (Nat.mul_dvd_mul_iff_left hp.pos).1 hmul_dvd
    have hp5dvd6 : p ^ 5 ∣ p ^ 6 := pow_dvd_pow p (by omega)
    have hcast0 : ZMod.castHom hp5dvd6 (ZMod (p ^ 5)) S6 = 0 := by
      rw [← ZMod.natCast_zmod_val S6, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdvd5
    have hcop3 : Nat.Coprime 3 (p ^ 6) :=
      Nat.Coprime.pow_right 6 ((Nat.coprime_primes Nat.prime_three hp).2 (by omega))
    have hkinv : ∀ k ∈ Finset.Ico 1 p,
        ZMod.castHom hp5dvd6 (ZMod (p ^ 5)) ((k : ZMod (p ^ 6))⁻¹) = (k : ZMod (p ^ 5))⁻¹ := by
      intro k hk
      have hk' := Finset.mem_Ico.1 hk
      have hcopk : Nat.Coprime k (p ^ 6) :=
        Nat.Coprime.pow_right 6 ((Nat.coprime_of_lt_prime (by omega) hk'.2 hp).symm)
      exact castHom_inv_of_coprime (p ^ 5) (p ^ 6) hp5dvd6 k hcopk
    have hcast_eq : ZMod.castHom hp5dvd6 (ZMod (p ^ 5)) S6 =
        ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
          (p : ZMod (p ^ 5)) ^ 2 * (3 : ZMod (p ^ 5))⁻¹ *
            ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 := by
      dsimp only [S6]
      rw [map_add, map_mul, map_mul, map_pow, map_natCast, map_sum, map_sum]
      have h3inv : ZMod.castHom hp5dvd6 (ZMod (p ^ 5)) ((3 : ZMod (p ^ 6))⁻¹) =
          (3 : ZMod (p ^ 5))⁻¹ := by
        simpa using castHom_inv_of_coprime (p ^ 5) (p ^ 6) hp5dvd6 3 hcop3
      rw [h3inv]
      congr 1
      · exact Finset.sum_congr rfl hkinv
      · congr 1
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [map_pow, hkinv k hk]
    rw [hcast_eq] at hcast0
    exact h3ne hcast0
  · have hp56 : p = 5 ∨ p = 6 := by omega
    rcases hp56 with rfl | rfl
    · exact absurd hdvd6 (by decide)
    · exact absurd hp (by decide)

end OMA.R_oeis_a246133_R1_H1_R1_H2_R1
