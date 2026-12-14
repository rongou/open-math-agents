import OMAReductions.R_oeis_a307512_R1_H2_R1
import Mathlib

/-! Separate repeated Wieferich primes by size after checking all prime divisors. -/

-- Source: reductions/oeis-a307512.R1.H2.R1.lean
namespace OMA.R_oeis_a307512_R1_H2_R1_H2_R1

private theorem order_iff (prime power : ℕ) :
    orderOf (2 : ZMod prime) ∣ power ↔ 2 ^ power ≡ 1 [MOD prime] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  exact orderOf_dvd_iff_pow_eq_one

private theorem order_not_dvd_degree (degree candidate prime : ℕ) (isPrime : prime.Prime)
    (primeDiv : prime ∣ candidate) (coprime : (2 ^ degree - 1).Coprime candidate) :
    ¬ orderOf (2 : ZMod prime) ∣ degree := by
  intro divides
  have hit : 2 ^ degree ≡ 1 [MOD prime] := (order_iff prime degree).mp divides
  have pos : 1 ≤ 2 ^ degree := Nat.one_le_two_pow
  have dvdMersenne : prime ∣ 2 ^ degree - 1 := (Nat.modEq_iff_dvd' pos).mp hit.symm
  have g := Nat.dvd_gcd dvdMersenne primeDiv
  rw [Nat.Coprime.gcd_eq_one coprime] at g
  exact isPrime.not_dvd_one g

def H1 : Prop := ∀ degree candidate prime : ℕ, 2 ≤ degree → Even degree →
  (∀ index : ℕ, degree ≠ 2 ^ index) → 2 ^ degree < candidate → (2 ^ degree - 1).Coprime candidate →
  prime.Prime → prime ^ 2 ∣ candidate → 2 ^ (prime - 1) ≡ 1 [MOD prime ^ 2] →
  ¬ (prime ∣ degree) → ¬ (orderOf (2 : ZMod prime) ∣ degree) →
  degree < Nat.lcm degree (orderOf (2 : ZMod prime)) →
  Nat.lcm degree (orderOf (2 : ZMod prime)) ∣ candidate - 1 →
  (∀ q ∈ candidate.primeFactors, 2 ^ degree < q → ¬ (degree ∣ q - 1)) →
  (∀ q ∈ candidate.primeFactors, 2 ^ (candidate - 1) ≡ 1 [MOD q ^ candidate.factorization q]) →
  prime ≤ 2 ^ degree →
  ∃ q : ℕ, q.Prime ∧ 2 ^ degree < q ∧ q < candidate ∧ degree ∣ q - 1

def H2 : Prop := ∀ degree candidate prime : ℕ, 2 ≤ degree → Even degree →
  (∀ index : ℕ, degree ≠ 2 ^ index) → 2 ^ degree < candidate → (2 ^ degree - 1).Coprime candidate →
  prime.Prime → prime ^ 2 ∣ candidate → 2 ^ (prime - 1) ≡ 1 [MOD prime ^ 2] →
  ¬ (prime ∣ degree) → ¬ (orderOf (2 : ZMod prime) ∣ degree) →
  degree < Nat.lcm degree (orderOf (2 : ZMod prime)) →
  Nat.lcm degree (orderOf (2 : ZMod prime)) ∣ candidate - 1 →
  (∀ q ∈ candidate.primeFactors, 2 ^ degree < q → ¬ (degree ∣ q - 1)) →
  (∀ q ∈ candidate.primeFactors, 2 ^ (candidate - 1) ≡ 1 [MOD q ^ candidate.factorization q]) →
  2 ^ degree < prime → ¬ degree ∣ prime - 1 →
  ∃ q : ℕ, q.Prime ∧ 2 ^ degree < q ∧ q < candidate ∧ degree ∣ q - 1

theorem main : H1 → H2 → OMA.R_oeis_a307512_R1_H2_R1.H2 := by
  intro small large degree candidate two even notPower above progression coprime wieferich fermat
  obtain ⟨prime, isPrime, square, wief⟩ := wieferich
  have pos : 0 < candidate := Nat.zero_lt_of_lt above
  have primeDiv : prime ∣ candidate := (dvd_pow_self prime (by decide : (2 : ℕ) ≠ 0)).trans square
  have member : prime ∈ candidate.primeFactors := Nat.mem_primeFactors.mpr ⟨isPrime, primeDiv, pos.ne'⟩
  have expPos : candidate.factorization prime ≠ 0 :=
    (isPrime.factorization_pos_of_dvd pos.ne' primeDiv).ne'
  have modPrime : 2 ^ (candidate - 1) ≡ 1 [MOD prime] :=
    (fermat prime member).of_dvd (dvd_pow_self prime expPos)
  have orderDvd : orderOf (2 : ZMod prime) ∣ candidate - 1 := (order_iff prime _).mpr modPrime
  have lcmDvd := Nat.lcm_dvd progression orderDvd
  have notDegree : ¬ prime ∣ degree := by
    intro d
    have both := Nat.dvd_sub primeDiv (d.trans progression)
    rw [show candidate - (candidate - 1) = 1 by omega] at both
    exact isPrime.not_dvd_one both
  have obstruction := order_not_dvd_degree degree candidate prime isPrime primeDiv coprime
  have longer : degree < Nat.lcm degree (orderOf (2 : ZMod prime)) := by
    have predPos : 0 < candidate - 1 := by
      have : 1 ≤ 2 ^ degree := Nat.one_le_two_pow
      omega
    have posL := Nat.pos_of_dvd_of_pos lcmDvd predPos
    have lower := Nat.le_of_dvd posL (Nat.dvd_lcm_left degree (orderOf (2 : ZMod prime)))
    apply lt_of_le_of_ne lower
    intro he
    have hd := Nat.dvd_lcm_right degree (orderOf (2 : ZMod prime))
    rw [← he] at hd
    exact obstruction hd
  have strict : prime < candidate := by
    have bound := Nat.le_of_dvd pos square
    nlinarith [isPrime.two_le]
  have composite : ¬ candidate.Prime := by
    intro hp
    exact strict.ne ((Nat.prime_dvd_prime_iff_eq isPrime hp).mp primeDiv)
  by_cases prior : ∃ q ∈ candidate.primeFactors, 2 ^ degree < q ∧ degree ∣ q - 1
  · obtain ⟨q, hq, hbase, step⟩ := prior
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hle := Nat.le_of_dvd pos (Nat.dvd_of_mem_primeFactors hq)
    have hne : q ≠ candidate := fun he => composite (he ▸ hprime)
    exact ⟨q, hprime, hbase, lt_of_le_of_ne hle hne, step⟩
  have excluded : ∀ q ∈ candidate.primeFactors, 2 ^ degree < q → ¬ (degree ∣ q - 1) :=
    fun q hq hbase hd => prior ⟨q, hq, hbase, hd⟩
  by_cases low : prime ≤ 2 ^ degree
  · exact small degree candidate prime two even notPower above coprime isPrime square wief
      notDegree obstruction longer lcmDvd excluded fermat low
  · have high := lt_of_not_ge low
    exact large degree candidate prime two even notPower above coprime isPrime square wief
      notDegree obstruction longer lcmDvd excluded fermat high (excluded prime member high)

end OMA.R_oeis_a307512_R1_H2_R1_H2_R1
