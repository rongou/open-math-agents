import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R2
import Mathlib.NumberTheory.Bertrand

-- Credit: @ultrongr

open Finset
open OMA.S_oeis_a400171

private theorem primorial_at_prime {q : ℕ} (hq : q.Prime) :
    primorial q = primorial (q - 1) * q := by
  have hs : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_le
  rw [primorial, range_add_one, filter_insert, if_pos hq, prod_insert (by simp)]
  have he : primorial (q - 1) = ∏ p ∈ (range q).filter Nat.Prime, p := by
    unfold primorial
    rw [hs]
  rw [he, mul_comm]

-- Bertrand's postulate gives a smaller prime q with p ≤ 2q. Adding q to
-- the primorial supplies the factor of 2^5 needed to maintain this bound.
private theorem primorial_bound (p : ℕ) (hp : 29 ≤ p) :
    6 * p ^ 5 < primorial (p - 1) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hsmall : p < 128
    · by_cases h31 : p < 31
      · calc
          6 * p ^ 5 ≤ 6 * 30 ^ 5 := by gcongr; omega
          _ < primorial 28 := by decide +kernel
          _ ≤ primorial (p - 1) := primorial_mono (by omega)
      · by_cases h37 : p < 37
        · calc
            6 * p ^ 5 ≤ 6 * 36 ^ 5 := by gcongr; omega
            _ < primorial 30 := by decide +kernel
            _ ≤ primorial (p - 1) := primorial_mono (by omega)
        · calc
            6 * p ^ 5 ≤ 6 * 127 ^ 5 := by gcongr; omega
            _ < primorial 36 := by decide +kernel
            _ ≤ primorial (p - 1) := primorial_mono (by omega)
    · obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul
        ((p - 1) / 2) (by omega)
      have hq32 : 32 ≤ q := by omega
      have hq0 : 0 < q := hq.pos
      calc
        6 * p ^ 5 ≤ 6 * (2 * q) ^ 5 := by gcongr; omega
        _ = 6 * q ^ 5 * 32 := by ring
        _ ≤ 6 * q ^ 5 * q := Nat.mul_le_mul_left _ hq32
        _ < primorial (q - 1) * q :=
          Nat.mul_lt_mul_of_pos_right (ih q (by omega) (by omega)) hq0
        _ = primorial q := (primorial_at_prime hq).symm
        _ ≤ primorial (p - 1) := primorial_mono (by omega)

private def supportDerivative (s : Finset ℕ) : ℕ :=
  ∑ q ∈ s, ∏ r ∈ s.erase q, r

private def supportLog (s : Finset ℕ) : ℕ :=
  ∑ q ∈ s, primorial (q - 1)

private theorem squarefree_support {k : ℕ} (hk : k ≠ 0) (hsq : Squarefree k) :
    arithmeticDerivative k = supportDerivative k.primeFactors ∧
      primorialLog k = supportLog k.primeFactors := by
  have hfact (q : ℕ) (hq : q ∈ k.primeFactors) : k.factorization q = 1 := by
    exact le_antisymm (hsq.natFactorization_le_one q)
      (Nat.prime_of_mem_primeFactors hq |>.factorization_pos_of_dvd hk
        (Nat.dvd_of_mem_primeFactors hq))
  constructor
  · unfold arithmeticDerivative supportDerivative
    refine sum_congr rfl fun q hq => ?_
    rw [hfact q hq, one_mul]
    apply Nat.div_eq_of_eq_mul_left (Nat.prime_of_mem_primeFactors hq).pos
    rw [prod_erase_mul _ _ hq, Nat.prod_primeFactors_of_squarefree hsq]
  · unfold primorialLog supportLog
    exact sum_congr rfl fun q hq => by rw [hfact q hq, one_mul]

private def smallPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23}

private theorem mem_smallPrimes {q : ℕ} (hq : Nat.Prime q) (hlt : q < 29) :
    q ∈ smallPrimes := by
  have h : ∀ q : Fin 29, Nat.Prime q.val → q.val ∈ smallPrimes := by decide +kernel
  exact h ⟨q, hlt⟩ hq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem small_support :
    ∀ s ∈ smallPrimes.powerset, (s.card = 5 ∨ s.card = 6) →
      ¬ supportLog s ∣ supportDerivative s := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a400171_R2_H2_R1_H2_R2.H1 := by
  intro k hk hsq hcard
  rcases squarefree_support (by omega : k ≠ 0) hsq with ⟨hd, hl⟩
  rw [hd, hl]
  let s := k.primeFactors
  change ¬ supportLog s ∣ supportDerivative s
  have hcard' : s.card = 5 ∨ s.card = 6 := hcard
  have hn : s.Nonempty := card_pos.mp (by omega)
  let p := s.max' hn
  have hp : p ∈ s := max'_mem _ _
  have hprime (q : ℕ) (hq : q ∈ s) : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hle (q : ℕ) (hq : q ∈ s) : q ≤ p := le_max' _ _ hq
  by_cases hsmall : p < 29
  · apply small_support s (mem_powerset.mpr ?_) hcard'
    exact fun q hq => mem_smallPrimes (hprime q hq) (lt_of_le_of_lt (hle q hq) hsmall)
  · intro hdiv
    have hpos : 0 < supportDerivative s := by
      refine lt_of_lt_of_le (show 0 < ∏ r ∈ s.erase p, r by
        exact prod_pos fun q hq => (hprime q (mem_of_mem_erase hq)).pos) ?_
      exact single_le_sum (fun q _ => Nat.zero_le (∏ r ∈ s.erase q, r)) hp
    have hlog : primorial (p - 1) ≤ supportLog s :=
      single_le_sum (fun q _ => Nat.zero_le (primorial (q - 1))) hp
    have hprod (q : ℕ) (hq : q ∈ s) : (∏ r ∈ s.erase q, r) ≤ p ^ 5 := by
      calc
        (∏ r ∈ s.erase q, r) ≤ ∏ _r ∈ s.erase q, p :=
          prod_le_prod' fun r hr => hle r (mem_of_mem_erase hr)
        _ = p ^ (s.erase q).card := by simp
        _ ≤ p ^ 5 := by
          apply Nat.pow_le_pow_right (hprime p hp).pos
          rw [card_erase_of_mem hq]
          omega
    have hbound : supportDerivative s ≤ 6 * p ^ 5 :=
      calc
        supportDerivative s ≤ ∑ _q ∈ s, p ^ 5 := sum_le_sum hprod
        _ = s.card * p ^ 5 := by simp
        _ ≤ 6 * p ^ 5 := Nat.mul_le_mul_right _ (by omega)
    exact (not_lt_of_ge (Nat.le_of_dvd hpos hdiv))
      (hbound.trans_lt ((primorial_bound p (by omega)).trans_le hlog))
