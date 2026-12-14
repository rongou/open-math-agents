import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Fermat

/-!
# Four new large prime divisors in the simultaneous valuation-six case

Each odd cofactor of 13313^64+1 and 39937^64+1 has Fermat gcd one for
base two, ruling out every prime power. Coprimality gives four distinct
new primes, two from each layer, outside all previous fixed seeds.
Their order constraint and a finite check give the uniform lower bound.
The two residual steps distinguish four simple sources of unitary factors
from the presence of a new repeated prime outside all four old generators.
The latter branch has at least five distinct repeated primes.

The parent reduction, the unitary divisor identity and the earlier seeds
are due to @ApolloLaboratory. The modular powering recurrence specializes
the digit method from @astandrik's verified Erdős 1052 checker. The new
four-prime certificate and this reduction are by @tharunekam.
-/

open Finset

namespace E1052SimultaneousSubmission

set_option maxRecDepth 4096 in
private theorem both_fermat_gcd (a b : Nat) (ha : a = ((13313 ^ 64 + 1) / 2 : Nat)) (hb : b = ((39937 ^ 64 + 1) / 2 : Nat)) :
    Nat.gcd a ((2 ^ (a - 1) % a) - 1) = 1 ∧
    Nat.gcd b ((2 ^ (b - 1) % b) - 1) = 1 := by
  let residue16 (a m f : Nat) : Nat → Nat :=
    Nat.rec (fun _ => 1 % m)
      (fun _ ih e => ((ih (e / 16)) ^ 16 * a ^ (e % 16)) % m) f
  have correct (a m f e : Nat) (bound : e < 16 ^ f) :
      residue16 a m f e = a ^ e % m := by
    induction f generalizing e with
    | zero =>
      have he : e = 0 := by simpa using bound
      subst e
      rfl
    | succ f ih =>
      have small : e / 16 < 16 ^ f := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        simpa only [Nat.pow_succ] using bound)
      rw [show residue16 a m (f+1) e = ((residue16 a m f (e/16))^16 * a^(e%16))%m from rfl, ih _ small]
      have hpow := Nat.pow_mod (a ^ (e / 16)) 16 m
      have he : (e / 16) * 16 + e % 16 = e := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod e 16
      calc
        ((a ^ (e / 16) % m) ^ 16 * a ^ (e % 16)) % m =
            (((a ^ (e / 16) % m) ^ 16 % m) * a ^ (e % 16)) % m :=
          (Nat.mod_mul_mod _ _ _).symm
        _ = (((a ^ (e / 16)) ^ 16 % m) * a ^ (e % 16)) % m := by rw [← hpow]
        _ = (a ^ ((e / 16) * 16 + e % 16)) % m := by
          rw [Nat.mod_mul_mod, Nat.pow_add, Nat.pow_mul]
        _ = a ^ e % m := by rw [he]
  have finish (m f : Nat) (hlen : m-1 < 16^f)
      (hc : Nat.gcd m (residue16 2 m f (m-1) - 1) = 1) :
      Nat.gcd m (2^(m-1) % m - 1) = 1 :=
    (congrArg (fun r => Nat.gcd m (r-1)) (correct 2 m f (m-1) hlen)).symm.trans hc
  refine ⟨finish a 220 ?_ ?_, finish b 245 ?_ ?_⟩
  · subst a; decide +kernel
  · subst a; dsimp only [residue16]; decide +kernel
  · subst b; decide +kernel
  · subst b; dsimp only [residue16]; decide +kernel

private theorem chunk_0 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 1) = 1 := by decide +kernel

private theorem chunk_1 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 4097) = 1 := by decide +kernel

private theorem chunk_2 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 8193) = 1 := by decide +kernel

private theorem chunk_3 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 12289) = 1 := by decide +kernel

private theorem chunk_4 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 16385) = 1 := by decide +kernel

private theorem chunk_5 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 20481) = 1 := by decide +kernel

private theorem chunk_6 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 24577) = 1 := by decide +kernel

private theorem chunk_7 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 28673) = 1 := by decide +kernel

private theorem chunk_8 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 32769) = 1 := by decide +kernel

private theorem chunk_9 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 36865) = 1 := by decide +kernel

private theorem chunk_10 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 40961) = 1 := by decide +kernel

private theorem chunk_11 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 45057) = 1 := by decide +kernel

private theorem chunk_12 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 49153) = 1 := by decide +kernel

private theorem chunk_13 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 53249) = 1 := by decide +kernel

private theorem chunk_14 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 57345) = 1 := by decide +kernel

private theorem chunk_15 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 61441) = 1 := by decide +kernel

private theorem chunk_16 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 65537) = 1 := by decide +kernel

private theorem chunk_17 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 69633) = 1 := by decide +kernel

private theorem chunk_18 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 73729) = 1 := by decide +kernel

private theorem chunk_19 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 77825) = 1 := by decide +kernel

private theorem chunk_20 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 81921) = 1 := by decide +kernel

private theorem chunk_21 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 86017) = 1 := by decide +kernel

private theorem chunk_22 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 90113) = 1 := by decide +kernel

private theorem chunk_23 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 94209) = 1 := by decide +kernel

set_option maxRecDepth 2048 in
private theorem no_small_factor (k : Nat) (pos : 1 ≤ k) (hi : k < 98305) :
    ¬ (128*k+1) ∣ ((13313 ^ 64 + 1) / 2 : Nat) ∧ ¬ (128*k+1) ∣ ((39937 ^ 64 + 1) / 2 : Nat) := by
  let prod (h : Nat) : Nat → Nat := Nat.rec (fun j => 128*j+1)
    (fun t ih j => ih j * ih (j+2^t)) h
  have member (h start j : Nat) (lo : start ≤ j) (bound : j < start+2^h) :
      (128*j+1) ∣ prod h start := by
    induction h generalizing start with
    | zero =>
      have eq : j = start := by simp only [Nat.pow_zero] at bound; omega
      subst j
      exact Nat.dvd_refl _
    | succ h ih =>
      change (128*j+1) ∣ prod h start * prod h (start+2^h)
      by_cases left : j < start+2^h
      · exact Nat.dvd_trans (ih start lo left) (Nat.dvd_mul_right _ _)
      · exact Nat.dvd_trans (ih (start+2^h) (by omega) (by rw [Nat.pow_succ] at bound; omega))
          (Nat.dvd_mul_left _ _)
  have checked (start : Nat) (lo : start ≤ k) (up : k < start+4096) (cop : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (prod 12 start) = 1) :
      ¬ (128*k+1) ∣ ((13313 ^ 64 + 1) / 2 : Nat) ∧ ¬ (128*k+1) ∣ ((39937 ^ 64 + 1) / 2 : Nat) := by
    have hd := member 12 start k lo up
    have cannot (divides : (128*k+1) ∣ ((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) : False := by
      have both := Nat.dvd_gcd divides hd
      rw [cop] at both
      have eq := Nat.eq_one_of_dvd_one both
      omega
    exact ⟨fun h => cannot (Nat.dvd_trans h (Nat.dvd_mul_right _ _)),
      fun h => cannot (Nat.dvd_trans h (Nat.dvd_mul_left _ _))⟩
  by_cases h0 : k < 4097
  · exact checked 1 (by omega) h0 chunk_0
  by_cases h1 : k < 8193
  · exact checked 4097 (by omega) h1 chunk_1
  by_cases h2 : k < 12289
  · exact checked 8193 (by omega) h2 chunk_2
  by_cases h3 : k < 16385
  · exact checked 12289 (by omega) h3 chunk_3
  by_cases h4 : k < 20481
  · exact checked 16385 (by omega) h4 chunk_4
  by_cases h5 : k < 24577
  · exact checked 20481 (by omega) h5 chunk_5
  by_cases h6 : k < 28673
  · exact checked 24577 (by omega) h6 chunk_6
  by_cases h7 : k < 32769
  · exact checked 28673 (by omega) h7 chunk_7
  by_cases h8 : k < 36865
  · exact checked 32769 (by omega) h8 chunk_8
  by_cases h9 : k < 40961
  · exact checked 36865 (by omega) h9 chunk_9
  by_cases h10 : k < 45057
  · exact checked 40961 (by omega) h10 chunk_10
  by_cases h11 : k < 49153
  · exact checked 45057 (by omega) h11 chunk_11
  by_cases h12 : k < 53249
  · exact checked 49153 (by omega) h12 chunk_12
  by_cases h13 : k < 57345
  · exact checked 53249 (by omega) h13 chunk_13
  by_cases h14 : k < 61441
  · exact checked 57345 (by omega) h14 chunk_14
  by_cases h15 : k < 65537
  · exact checked 61441 (by omega) h15 chunk_15
  by_cases h16 : k < 69633
  · exact checked 65537 (by omega) h16 chunk_16
  by_cases h17 : k < 73729
  · exact checked 69633 (by omega) h17 chunk_17
  by_cases h18 : k < 77825
  · exact checked 73729 (by omega) h18 chunk_18
  by_cases h19 : k < 81921
  · exact checked 77825 (by omega) h19 chunk_19
  by_cases h20 : k < 86017
  · exact checked 81921 (by omega) h20 chunk_20
  by_cases h21 : k < 90113
  · exact checked 86017 (by omega) h21 chunk_21
  by_cases h22 : k < 94209
  · exact checked 90113 (by omega) h22 chunk_22
  exact checked 94209 (by omega) hi chunk_23

theorem first_odd_layer : 2 * ((13313 ^ 64 + 1) / 2 : ℕ) = 13313 ^ 64 + 1 := by decide +kernel

theorem second_odd_layer : 2 * ((39937 ^ 64 + 1) / 2 : ℕ) = 39937 ^ 64 + 1 := by decide +kernel

theorem cofactor_coprime : Nat.gcd ((13313 ^ 64 + 1) / 2 : ℕ) ((39937 ^ 64 + 1) / 2 : ℕ) = 1 := by decide +kernel

theorem first_coprime_earlier : Nat.gcd ((13313 ^ 64 + 1) / 2 : ℕ) (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ) = 1 := by decide +kernel

theorem second_coprime_earlier : Nat.gcd ((39937 ^ 64 + 1) / 2 : ℕ) (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ) = 1 := by decide +kernel

private theorem dvd_sub_one_of_mod_one {x d : Nat} (h : x % d = 1) : d ∣ x - 1 := by
  refine ⟨x / d, ?_⟩
  have eq := Nat.div_add_mod x d
  rw [h] at eq
  omega

private theorem prime_minus_one_dvd_power_minus_one {p : Nat} (hp : 2 < p) (k : Nat) :
    p - 1 ∣ p ^ k - 1 := by
  have hsmall : 1 < p - 1 := by omega
  have he : p = 1 + (p - 1) := by omega
  have hmod : p % (p - 1) = 1 := by
    calc p % (p - 1) = (1 + (p - 1)) % (p - 1) := congrArg (· % (p - 1)) he
         _ = 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsmall]
  apply dvd_sub_one_of_mod_one
  rw [Nat.pow_mod, hmod, Nat.one_pow, Nat.mod_eq_of_lt hsmall]

/-- A single Fermat gcd can discard every prime-power representation at once. -/
theorem not_power_of_fermat {m p k : Nat} (hm : 1 < m) (hp : 2 < p)
    (fermat : 2 ^ (p - 1) % p = 1)
    (hg : Nat.gcd m ((2 ^ (m - 1) % m) - 1) = 1) : m ≠ p ^ k := by
  intro he
  have hk : k ≠ 0 := by
    intro h
    rw [h, Nat.pow_zero] at he
    omega
  have hpm : p ∣ m := by
    rw [he]
    cases k with
    | zero => exact (hk rfl).elim
    | succ t => exact ⟨p ^ t, (Nat.pow_succ p t).trans (Nat.mul_comm _ _)⟩
  obtain ⟨t, ht⟩ : p - 1 ∣ m - 1 := he ▸ prime_minus_one_dvd_power_minus_one hp k
  have hrem : (2 ^ (m - 1) % m) % p = 1 := by
    rw [Nat.mod_mod_of_dvd _ hpm, ht, Nat.pow_mul, Nat.pow_mod, fermat,
      Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  have hcommon := Nat.dvd_gcd hpm (dvd_sub_one_of_mod_one hrem)
  rw [hg] at hcommon
  have := Nat.eq_one_of_dvd_one hcommon
  omega

/-- If all prime divisors of a positive integer equal p, it is a power of p. -/
theorem power_of_unique_prime {p a : Nat} (hp : Nat.Prime p) (ha : 0 < a)
    (only : ∀ q : Nat, Nat.Prime q → q ∣ a → q = p) : ∃ k : Nat, a = p ^ k := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a = 1
    · exact ⟨0, h1⟩
    obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd (n := a) (by omega)
    have hqp := only q hq hqa
    subst q
    obtain ⟨b, hab⟩ := hqa
    have hb : 0 < b := by
      by_cases h : b = 0
      · simp [hab, h] at ha
      · omega
    have lt : b < a := by
      rw [hab]
      calc b = 1 * b := (Nat.one_mul b).symm
           _ < p * b := Nat.mul_lt_mul_of_pos_right hp.one_lt hb
    have hba : b ∣ a := ⟨p, hab.trans (Nat.mul_comm _ _)⟩
    obtain ⟨k, hk⟩ := ih b lt hb (fun r hpr hrb => only r hpr (Nat.dvd_trans hrb hba))
    exact ⟨k+1, by rw [hab, hk, Nat.pow_succ, Nat.mul_comm]⟩

theorem two_primes_of_not_power {a : Nat} (ha : 1 < a)
    (hnot : ∀ p : Nat, Nat.Prime p → ∀ k : Nat, a ≠ p ^ k) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p ∣ a ∧ q ∣ a ∧ p ≠ q := by
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (n := a) (by omega)
  by_cases h : ∃ q : Nat, Nat.Prime q ∧ q ∣ a ∧ p ≠ q
  · obtain ⟨q, hq, hqa, hpq⟩ := h
    exact ⟨p, q, hp, hq, hpa, hqa, hpq⟩
  · have only (q : Nat) (hq : Nat.Prime q) (hqa : q ∣ a) : q = p := by
      by_cases eq : q = p
      · exact eq
      · exact (h ⟨q, hq, hqa, fun e => eq e.symm⟩).elim
    obtain ⟨k, hk⟩ := power_of_unique_prime hp (by omega) only
    exact (hnot p hp k hk).elim

private theorem fermat_two {p : ℕ} (hp : p.Prime) (h2 : 2 < p) : 2 ^ (p-1) % p = 1 := by
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp cop
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hf

private theorem two_in_layer {a : Nat} (ha : 1 < a) (odd : a % 2 = 1)
    (hg : Nat.gcd a ((2 ^ (a-1) % a)-1) = 1) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p ∣ a ∧ q ∣ a ∧ p ≠ q := by
  apply two_primes_of_not_power ha
  intro p hp k eq
  have hp0 := hp.one_lt
  by_cases he : p = 2
  · subst p
    cases k with
    | zero => rw [Nat.pow_zero] at eq; omega
    | succ t =>
      rw [eq, Nat.pow_succ, Nat.mul_mod_left] at odd
      contradiction
  · have gt : 2 < p := by omega
    exact not_power_of_fermat ha gt (fermat_two hp gt) hg eq

theorem four_new_primes {n : Nat}
    (hfirst : 13313 ^ 64 + 1 ∣ 2*n) (hsecond : 39937 ^ 64 + 1 ∣ 2*n) :
    ∃ p q r s : Nat,
      (p ∣ ((13313 ^ 64 + 1) / 2 : ℕ) ∧ q ∣ ((13313 ^ 64 + 1) / 2 : ℕ) ∧ r ∣ ((39937 ^ 64 + 1) / 2 : ℕ) ∧ s ∣ ((39937 ^ 64 + 1) / 2 : ℕ)) ∧
      [p,q,r,s].Nodup ∧ ∀ x ∈ [p,q,r,s], Nat.Prime x ∧ x ∣ n ∧ ¬ x ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ) := by
  rw [← first_odd_layer] at hfirst
  rw [← second_odd_layer] at hsecond
  have hA : ((13313 ^ 64 + 1) / 2 : ℕ) ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hfirst
  have hB : ((39937 ^ 64 + 1) / 2 : ℕ) ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hsecond
  obtain ⟨p,q,hp,hq,hpa,hqa,hpq⟩ := two_in_layer (by decide +kernel : 1 < ((13313 ^ 64 + 1) / 2 : ℕ))
    (by decide +kernel) (both_fermat_gcd ((13313 ^ 64 + 1) / 2 : ℕ) ((39937 ^ 64 + 1) / 2 : ℕ) rfl rfl).1
  obtain ⟨r,s,hr,hs,hrb,hsb,hrs⟩ := two_in_layer (by decide +kernel : 1 < ((39937 ^ 64 + 1) / 2 : ℕ))
    (by decide +kernel) (both_fermat_gcd ((13313 ^ 64 + 1) / 2 : ℕ) ((39937 ^ 64 + 1) / 2 : ℕ) rfl rfl).2
  have separate {x u v : Nat} (hx : Nat.Prime x) (hu : x ∣ u) (hg : u.gcd v = 1) :
      ¬ x ∣ v := by
    intro hv
    have hd := Nat.dvd_gcd hu hv
    rw [hg] at hd
    exact (Nat.ne_of_gt hx.one_lt) (Nat.eq_one_of_dvd_one hd)
  have hpr : p ≠ r := fun eq => separate hp hpa cofactor_coprime (eq ▸ hrb)
  have hps : p ≠ s := fun eq => separate hp hpa cofactor_coprime (eq ▸ hsb)
  have hqr : q ≠ r := fun eq => separate hq hqa cofactor_coprime (eq ▸ hrb)
  have hqs : q ≠ s := fun eq => separate hq hqa cofactor_coprime (eq ▸ hsb)
  refine ⟨p,q,r,s,⟨hpa,hqa,hrb,hsb⟩,?_,?_⟩
  · simp [List.nodup_cons, hpq, hpr, hps, hqr, hqs, hrs]
  · intro x hx
    simp at hx
    rcases hx with e | e | e | e <;> subst x
    · exact ⟨hp, Nat.dvd_trans hpa hA, separate hp hpa first_coprime_earlier⟩
    · exact ⟨hq, Nat.dvd_trans hqa hA, separate hq hqa first_coprime_earlier⟩
    · exact ⟨hr, Nat.dvd_trans hrb hB, separate hr hrb second_coprime_earlier⟩
    · exact ⟨hs, Nat.dvd_trans hsb hB, separate hs hsb second_coprime_earlier⟩

private theorem factor_shape {q b : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (divides : q ∣ (b ^ 64 + 1) / 2) (even_layer : 2 * ((b ^ 64 + 1) / 2) = b ^ 64 + 1) :
    ∃ k : ℕ, q = k * 128 + 1 := by
  have hraw : q ∣ b ^ 64 + 1 := even_layer ▸ divides.trans (Nat.dvd_mul_left _ _)
  exact Nat.pow_pow_add_primeFactors_one_lt (n := 6) hq hq2 hraw

theorem large_shape {q : ℕ} (hq : q.Prime) (hqold : ¬q ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ))
    (hd : q ∣ ((13313 ^ 64 + 1) / 2 : ℕ) ∨ q ∣ ((39937 ^ 64 + 1) / 2 : ℕ)) : 12582913 < q ∧ q % 128 = 1 := by
  have hq2 : q ≠ 2 := by
    intro eq
    subst q
    exact hqold (by decide +kernel)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q = k * 128 + 1 := by
    rcases hd with h | h
    · exact factor_shape hq hq2 h first_odd_layer
    · exact factor_shape hq hq2 h second_odd_layer
  have hk0 : 0 < k := by have := hq.one_lt; omega
  have hkbig : 98305 ≤ k := by
    by_contra hn
    have cut := no_small_factor k hk0 (by omega)
    rw [hk, Nat.mul_comm k 128] at hd
    exact hd.elim cut.1 cut.2
  constructor <;> omega

private theorem five_with_fresh {n x : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hfloor : ∀ q ∈ S, 128 ≤ q) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (marked : ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S)
    (ha : padicValNat 2 n % 512 = 256) (h13 : 13 ∣ padicValNat 2 n)
    (hx : x ∈ S) (fresh : ¬ x ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ)) : 5 ≤ S.card := by
  have h2n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.even_two_of_48 (n := n) (by omega : 48 ≤ padicValNat 2 n)
  have seed2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.ufac hn Nat.prime_two h2n
  rw [Nat.factorization_def _ Nat.prime_two] at seed2
  obtain ⟨u,hu,hu2,hu5,h3u,hd,sep⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.exists_prime_cofactor_3328
  have hun := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.odd_dvd_of_two_mul hu hu2
    ((hd.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.seed_3328_dvd ha h13)).trans seed2)
  have huS := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.mem_S_of_mod3_two hn hS hfloor h3 h5 hu hu2 hu5 hun
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.dvd_one_add_of_mod3_two h3u)
  have outside : u ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) := by
    intro mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h <;> subst u <;> exact sep (by decide +kernel)
  have subset : insert u ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S := Finset.insert_subset huS marked
  have xout : x ∉ insert u ({13313, 39937, 1238926361552897} : Finset ℕ) := by
    intro mem
    rcases Finset.mem_insert.mp mem with eq | earlier
    · exact fresh (eq ▸ hd.trans (Nat.dvd_mul_left _ _))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at earlier
      rcases earlier with h | h | h <;> subst x <;> exact fresh (by decide +kernel)
  have cnt : ({13313, 39937, 1238926361552897} : Finset ℕ).card = 3 := by decide +kernel
  have result := Finset.card_le_card (Finset.insert_subset hx subset)
  rw [Finset.card_insert_of_notMem xout, Finset.card_insert_of_notMem outside, cnt] at result
  exact result


private theorem simple_successor_of_not_mem {n x : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hx : x.Prime) (hd : x ∣ n) (hl : 12582913 < x) (hnot : x ∉ S) :
    n.factorization x = 1 ∧ x+1 ∣ 2*n := by
  have hne : x ≠ 2 := ne_of_gt (lt_trans (by decide : 2 < 12582913) hl)
  have hpos : 1 ≤ n.factorization x := hx.factorization_pos_of_dvd hn.2.ne' hd
  have hlt : n.factorization x < 2 := lt_of_not_ge fun he =>
    hnot ((hS x).mpr ⟨hx, hne, (hx.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
  have hone : n.factorization x = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hpos
  refine ⟨hone, ?_⟩
  simpa only [hone, pow_one] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.ufac hn hx hd

end E1052SimultaneousSubmission

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1

/-- Four simple large divisors supply four unitary successor factors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 16 →
    ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
      r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    13313 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    (n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ n.factorization 1238926361552897) →
    n.factorization 13313 % 128 = 64 →
    n.factorization 39937 % 128 = 64 →
    ∀ p q r s : ℕ, [p,q,r,s].Nodup →
    p ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → q ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → r ∣ ((39937 ^ 64 + 1) / 2 : ℕ) → s ∣ ((39937 ^ 64 + 1) / 2 : ℕ) →
    (∀ x ∈ [p,q,r,s], x.Prime ∧ x ∣ n ∧ 12582913 < x ∧ x % 128 = 1 ∧ ¬x ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ)) →
    (∀ x ∈ [p,q,r,s], n.factorization x = 1 ∧ x+1 ∣ 2*n) →
    padicValNat 2 n ≤ A

/-- A large divisor of one of the fixed layers is a further repeated prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 16 →
    ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
      r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    13313 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    (n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ n.factorization 1238926361552897) →
    n.factorization 13313 % 128 = 64 →
    n.factorization 39937 % 128 = 64 →
    ∀ p q r s : ℕ, [p,q,r,s].Nodup →
    p ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → q ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → r ∣ ((39937 ^ 64 + 1) / 2 : ℕ) → s ∣ ((39937 ^ 64 + 1) / 2 : ℕ) →
    (∀ x ∈ [p,q,r,s], x.Prime ∧ x ∣ n ∧ 12582913 < x ∧ x % 128 = 1 ∧ ¬x ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ)) →
    (∃ x ∈ [p,q,r,s], x ∈ S) → 5 ≤ S.card →
    padicValNat 2 n ≤ A

section

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨A1, step1⟩ ⟨A2, step2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB
  have force {b : ℕ} (hb : b ∈ S) (hm : n.factorization b % 128 = 64) :
      b ^ 64 + 1 ∣ 2*n := by
    obtain ⟨hprime, _, hsquare⟩ := (hS b).mp hb
    have hbn : b ∣ n := (show b ∣ b^2 by exact ⟨b, by rw [pow_two]⟩).trans hsquare
    exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.layer (d := 64) hm).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1.ufac hn hprime hbn)
  have ha := force (b := 13313) (hmarked (by simp)) hA
  have hb := force (b := 39937) (hmarked (by simp)) hB
  obtain ⟨p,q,r,s,⟨hpa,hqa,hrb,hsb⟩,hnodup,hprimes⟩ :=
    E1052SimultaneousSubmission.four_new_primes ha hb
  have all (x : ℕ) (hx : x ∈ [p,q,r,s]) :
      x.Prime ∧ x ∣ n ∧ 12582913 < x ∧ x % 128 = 1 ∧ ¬x ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ) := by
    obtain ⟨hxp,hxn,hxo⟩ := hprimes x hx
    have layer : x ∣ ((13313 ^ 64 + 1) / 2 : ℕ) ∨ x ∣ ((39937 ^ 64 + 1) / 2 : ℕ) := by
      simp at hx
      rcases hx with e | e | e | e <;> subst x
      · exact Or.inl hpa
      · exact Or.inl hqa
      · exact Or.inr hrb
      · exact Or.inr hsb
    obtain ⟨hxlarge,hxmod⟩ := E1052SimultaneousSubmission.large_shape hxp hxo layer
    exact ⟨hxp,hxn,hxlarge,hxmod,hxo⟩
  by_cases repeated : ∃ x ∈ [p,q,r,s], x ∈ S
  · have bigger : 5 ≤ S.card := by
      obtain ⟨x,hx,hxS⟩ := repeated
      exact E1052SimultaneousSubmission.five_with_fresh hn hS
        (fun z hz => le_trans (by decide : 128 ≤ 5815) (hfloor z hz).1)
        h3 h5 hmarked ha513 h13a hxS (all x hx).2.2.2.2
    exact (step2 n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB
      p q r s hnodup hpa hqa hrb hsb all repeated bigger).trans (le_max_right _ _)
  · have simple (x : ℕ) (hx : x ∈ [p,q,r,s]) : n.factorization x = 1 ∧ x+1 ∣ 2*n := by
      obtain ⟨hxp,hxn,hxl,_,_⟩ := all x hx
      exact E1052SimultaneousSubmission.simple_successor_of_not_mem hn hS hxp hxn hxl
        (fun hmem => repeated ⟨x,hx,hmem⟩)
    exact (step1 n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB
      p q r s hnodup hpa hqa hrb hsb all simple).trans (le_max_left _ _)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1
