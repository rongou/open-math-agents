import OMAReductions.R_OeisA233549_conjecture_2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

-- Reduction OeisA233549.conjecture_2.R1.H2.R2
-- Credit: @Eloitor

/-!
For each prime index p in a row n, put x = φ(p)φ(n-p) and m = x²+1.
Sieve out prime factors up to n^(2/3). On the surviving indices, count
a mark for every prime divisor at most x and one extra if any of their
squares divides m. Every composite has a mark. A composite with Liouville
sign -1 has at least two, even when its two smallest factors coincide.

This gives a quantitative lower bound for the number of prime values
from four estimates. The parity estimate only requires an upper bound.
None of the estimates tests primality of the output.
-/

namespace OMA.R_OeisA233549_conjecture_2_R1_H2_R2

open ArithmeticFunction Finset

/-- Lower bound for the size of the sifted set. -/
def H1 : Prop := ∀ n : ℕ, 10000 < n →
  let x := fun p : ℕ => p.totient * (n - p).totient
  let S := (range n).filter fun p => p.Prime ∧ n ^ 2 < (x p ^ 2 + 1).minFac ^ 3
  n ≤ (Nat.log 2 n) ^ 2 * S.card

/-- At least a third of the survivors have an odd number of prime factors. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n →
  let x := fun p : ℕ => p.totient * (n - p).totient
  let S := (range n).filter fun p => p.Prime ∧ n ^ 2 < (x p ^ 2 + 1).minFac ^ 3
  3 * (∑ p ∈ S, liouville (x p ^ 2 + 1)) ≤ (S.card : ℤ)

/-- Mean number of distinct prime divisors between the sieve cutoff and x. -/
def H3 : Prop := ∀ n : ℕ, 10000 < n →
  let x := fun p : ℕ => p.totient * (n - p).totient
  let S := (range n).filter fun p => p.Prime ∧ n ^ 2 < (x p ^ 2 + 1).minFac ^ 3
  4 * (∑ p ∈ S, ((x p ^ 2 + 1).primeFactors.filter fun q => q ≤ x p).card) ≤
    5 * S.card

/-- Upper bound for the exceptional indices with a repeated factor. -/
def H4 : Prop := ∀ n : ℕ, 10000 < n →
  let x := fun p : ℕ => p.totient * (n - p).totient
  let S := (range n).filter fun p => p.Prime ∧ n ^ 2 < (x p ^ 2 + 1).minFac ^ 3
  48 * (S.filter fun p => ¬ Squarefree (x p ^ 2 + 1)).card ≤ S.card

lemma small_factor {x m : ℕ} (hx : 0 < x) (hm : 1 < m) (hle : m ≤ x ^ 2 + 1)
    (hc : ¬ m.Prime) : m.minFac ≤ x := by
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  by_contra! h
  have hpow := Nat.pow_le_pow_left (show x + 1 ≤ m.minFac by omega) 2
  nlinarith

lemma sign_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_eq_one_iff_prime.mpr hp, pow_one]

/-- Divide out the first prime. Negative sign prevents the quotient from
being prime, so the quotient supplies a second small factor. -/
lemma two_marks (x : ℕ) (hx : 0 < x) (hc : ¬ Nat.Prime (x ^ 2 + 1))
    (ho : liouville (x ^ 2 + 1) = -1) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ x ∧ b ≤ x ∧ a * b ∣ x ^ 2 + 1 := by
  let m := x ^ 2 + 1
  have hm : 1 < m := Nat.succ_lt_succ (pow_pos hx 2)
  let a := m.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hax : a ≤ x := small_factor hx hm le_rfl hc
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  change m = a * k at hk
  have hk1 : 1 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk
      omega
    by_contra! hle
    have he : m = a := by rw [hk, show k = 1 by omega, mul_one]
    exact hc (he.symm ▸ ha : m.Prime)
  have hkc : ¬ k.Prime := by
    intro hp
    change liouville m = -1 at ho
    rw [hk, liouville_apply_mul, sign_prime ha, sign_prime hp] at ho
    norm_num at ho
  have hkm : k ≤ m := Nat.le_of_dvd (by omega) ⟨a, by rw [hk, mul_comm]⟩
  refine ⟨a, k.minFac, ha, Nat.minFac_prime (by omega), hax,
    small_factor hx hk1 hkm hkc, ?_⟩
  change a * k.minFac ∣ m
  rw [hk]
  exact mul_dvd_mul_left a (Nat.minFac_dvd k)

/-- Pointwise sieve inequality. The last term covers coincidence of the
two small factors, so it only charges an exceptional value once. -/
lemma mark_bound (x : ℕ) (hx : 0 < x) :
    let m := x ^ 2 + 1
    (3 : ℤ) ≤ 4 * (if m.Prime then 1 else 0) + liouville m +
      2 * ((m.primeFactors.filter fun q => q ≤ x).card : ℤ) +
      2 * (if ¬ Squarefree m then 1 else 0) := by
  let m := x ^ 2 + 1
  let D := m.primeFactors.filter fun q => q ≤ x
  have hm : 1 < m := Nat.succ_lt_succ (pow_pos hx 2)
  change (3 : ℤ) ≤ 4 * (if m.Prime then 1 else 0) + liouville m +
    2 * (D.card : ℤ) + 2 * (if ¬ Squarefree m then 1 else 0)
  by_cases hp : m.Prime
  · rw [if_pos hp, sign_prime hp]
    split <;> omega
  rw [if_neg hp]
  have memD (q : ℕ) (hq : q.Prime) (hle : q ≤ x) (hd : q ∣ m) : q ∈ D :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩, hle⟩
  have hD : 0 < D.card := card_pos.mpr
    ⟨m.minFac, memD _ (Nat.minFac_prime (by omega)) (small_factor hx hm le_rfl hp)
      (Nat.minFac_dvd m)⟩
  have hsign : liouville m = 1 ∨ liouville m = -1 := by
    rw [liouville_apply (by omega : m ≠ 0)]
    exact neg_one_pow_eq_or ℤ _
  rcases hsign with hs | hs
  · split <;> omega
  by_cases hf : Squarefree m
  · obtain ⟨a, b, ha, hb, hax, hbx, hab⟩ := two_marks x hx hp hs
    have hne : a ≠ b := by
      rintro rfl
      exact Nat.squarefree_iff_prime_squarefree.mp hf a ha hab
    have htwo : 1 < D.card := Finset.one_lt_card.mpr
      ⟨a, memD a ha hax ((dvd_mul_right a b).trans hab),
       b, memD b hb hbx ((dvd_mul_left b a).trans hab), hne⟩
    rw [if_neg (not_not.mpr hf)]
    omega
  · rw [if_pos hf]
    omega

/-- The three estimates on a finite sample guarantee that at least one
index in 32 gives a prime. No distributional assumptions on x are needed. -/
lemma prime_proportion (S : Finset ℕ) (x : ℕ → ℕ) (hx : ∀ p ∈ S, 0 < x p)
    (hl : 3 * (∑ p ∈ S, liouville (x p ^ 2 + 1)) ≤ (S.card : ℤ))
    (hd : 4 * (∑ p ∈ S, ((x p ^ 2 + 1).primeFactors.filter fun q => q ≤ x p).card) ≤
      5 * S.card)
    (he : 48 * (S.filter fun p => ¬ Squarefree (x p ^ 2 + 1)).card ≤ S.card) :
    S.card ≤ 32 * (S.filter fun p => (x p ^ 2 + 1).Prime).card := by
  have h := Finset.sum_le_sum (s := S) fun p hp => mark_bound (x p) (hx p hp)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    nsmul_eq_mul, ← Nat.cast_sum] at h
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA233549_conjecture_2_R1.H2 := by
  intro mass parity divisors exceptions n hn _
  let x := fun p : ℕ => p.totient * (n - p).totient
  let S := (range n).filter fun p => p.Prime ∧ n ^ 2 < (x p ^ 2 + 1).minFac ^ 3
  have hx (p : ℕ) (hp : p ∈ S) : 0 < x p := by
    obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
    exact Nat.mul_pos (Nat.totient_pos.mpr hprime.pos)
      (Nat.totient_pos.mpr (Nat.sub_pos_of_lt (mem_range.mp hr)))
  have count := prime_proportion S x hx (parity n hn) (divisors n hn) (exceptions n hn)
  have size : n ≤ (Nat.log 2 n) ^ 2 * S.card := mass n hn
  have hs : 0 < S.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at size
    omega
  have hex : 0 < (S.filter fun p => (x p ^ 2 + 1).Prime).card := by omega
  obtain ⟨p, hp⟩ := card_pos.mp hex
  obtain ⟨hS, hvalue⟩ := mem_filter.mp hp
  obtain ⟨hr, hprime, _⟩ := mem_filter.mp hS
  exact ⟨p, mem_range.mp hr, hprime, hvalue⟩

end OMA.R_OeisA233549_conjecture_2_R1_H2_R2
