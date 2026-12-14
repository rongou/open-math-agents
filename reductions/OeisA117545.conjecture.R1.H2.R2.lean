import OMAReductions.R_OeisA117545_conjecture_R1
import Mathlib

/-! A large prime at the multiplicative order gives an exact test for a prime cyclotomic value. The uniform size estimate and the remaining prime-existence question are separated below. -/

open Polynomial

private theorem cyclo_dvd_eval_iff_isRoot {n k p : ℕ} :
    p ∣ ((cyclotomic k ℤ).eval (n : ℤ)).natAbs ↔
      (cyclotomic k (ZMod p)).IsRoot (n : ZMod p) := by
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : eval (n : ZMod p) (cyclotomic k (ZMod p)) =
      (((cyclotomic k ℤ).eval (n : ℤ) : ℤ) : ZMod p) := by
    have h := cyclotomic.eval_apply (n : ℤ) k (Int.castRingHom (ZMod p))
    change eval ((n : ℤ) : ZMod p) (cyclotomic k (ZMod p)) =
      Int.cast (R := ZMod p) ((cyclotomic k ℤ).eval (n : ℤ)) at h
    simpa only [Int.cast_natCast] using h
  change _ ↔ eval (n : ZMod p) _ = 0
  rw [hcast]

theorem cyclo_order_pos {n p : ℕ} [Fact p.Prime] (hpn : ¬ p ∣ n) :
    0 < orderOf (n : ZMod p) := by
  have hnz : (n : ZMod p) ≠ 0 := fun h ↦ hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
  exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one hnz)
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)

theorem cyclo_dvd_eval_of_order {n p : ℕ} [Fact p.Prime] (hpn : ¬ p ∣ n) :
    p ∣ ((cyclotomic (orderOf (n : ZMod p)) ℤ).eval (n : ℤ)).natAbs := by
  exact cyclo_dvd_eval_iff_isRoot.mpr
    ((IsPrimitiveRoot.orderOf _).isRoot_cyclotomic (cyclo_order_pos hpn))

theorem cyclo_order_of_prime_eval {n k p : ℕ} [Fact p.Prime]
    (hn : 300 < n) (hk : 0 < k) (hp : ((cyclotomic k ℤ).eval (n : ℤ)).natAbs = p) :
    ¬ p ∣ n ∧ k = orderOf (n : ZMod p) := by
  have hprime : p.Prime := Fact.out
  have hr : (cyclotomic k (ZMod p)).IsRoot (n : ZMod p) :=
    cyclo_dvd_eval_iff_isRoot.mp (by rw [hp])
  have hpk : ¬ p ∣ k := by
    intro hd
    have hk' : 1 < k := hprime.one_lt.trans_le (Nat.le_of_dvd hk hd)
    have htot := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime hprime] at htot
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hk) htot
    have hl := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q := n) hk' (by omega)
    rw [hp] at hl
    have hpow (m : ℕ) : m + 1 ≤ (n - 1)^m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        calc
          m + 1 + 1 ≤ (m + 1) * 2 := by omega
          _ ≤ (n - 1)^m * (n - 1) := Nat.mul_le_mul ih (by omega)
    have := hpow (Nat.totient k)
    omega
  let _ : NeZero (k : ZMod p) := ⟨fun h ↦ hpk ((ZMod.natCast_eq_zero_iff k p).mp h)⟩
  have hprim := isRoot_cyclotomic_iff.mp hr
  refine ⟨fun hd ↦ ?_, hprim.eq_orderOf⟩
  have hnz := (ZMod.natCast_eq_zero_iff n p).mpr hd
  have he := hprim.pow_eq_one
  rw [hnz, zero_pow hk.ne'] at he
  exact zero_ne_one he

open Polynomial

private theorem cyclotomic_four_int : cyclotomic 4 ℤ = X ^ 2 + 1 := by
  rw [show (4 : ℕ) = 2 ^ (1 + 1) by decide, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  norm_num [Finset.sum_range_succ, add_comm]

private theorem cyclo_eval_one (n : ℕ) (hn : 1 ≤ n) :
    ((cyclotomic 1 ℤ).eval (n : ℤ)).natAbs = n - 1 := by
  rw [cyclotomic_one, eval_sub, eval_X, eval_one, ← Int.natCast_one,
    ← Int.natCast_sub hn, Int.natAbs_natCast]

private theorem cyclo_eval_two (n : ℕ) :
    ((cyclotomic 2 ℤ).eval (n : ℤ)).natAbs = n + 1 := by
  rw [cyclotomic_two, eval_add, eval_X, eval_one, ← Int.natCast_one,
    ← Int.natCast_add, Int.natAbs_natCast]

private theorem cyclo_eval_three (n : ℕ) :
    ((cyclotomic 3 ℤ).eval (n : ℤ)).natAbs = n ^ 2 + n + 1 := by
  rw [cyclotomic_three, eval_add, eval_add, eval_pow, eval_X, eval_one,
    ← Int.natCast_pow, ← Int.natCast_one, ← Int.natCast_add,
    ← Int.natCast_add, Int.natAbs_natCast]

private theorem cyclo_eval_four (n : ℕ) :
    ((cyclotomic 4 ℤ).eval (n : ℤ)).natAbs = n ^ 2 + 1 := by
  rw [cyclotomic_four_int, eval_add, eval_pow, eval_X, eval_one,
    ← Int.natCast_pow, ← Int.natCast_one, ← Int.natCast_add, Int.natAbs_natCast]

private theorem cyclo_eval_six (n : ℕ) :
    ((cyclotomic 6 ℤ).eval (n : ℤ)).natAbs = n ^ 2 - n + 1 := by
  have hn : n ≤ n ^ 2 := by
    cases n with
    | zero => simp
    | succ n => nlinarith
  rw [cyclotomic_six, eval_add, eval_sub, eval_pow, eval_X, eval_one,
    ← Int.natCast_pow, ← Int.natCast_sub hn, ← Int.natCast_one,
    ← Int.natCast_add, Int.natAbs_natCast]

theorem cyclo_small_witness (n : ℕ) (hn : 300 < n)
    (h : (n - 1).Prime ∨ (n + 1).Prime ∨ (n ^ 2 + n + 1).Prime ∨
      (n ^ 2 + 1).Prime ∨ (n ^ 2 - n + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ ((cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime := by
  rcases h with h | h | h | h | h
  · exact ⟨1, by decide, by rwa [cyclo_eval_one n (by omega)]⟩
  · exact ⟨2, by decide, by rwa [cyclo_eval_two]⟩
  · exact ⟨3, by decide, by rwa [cyclo_eval_three]⟩
  · exact ⟨4, by decide, by rwa [cyclo_eval_four]⟩
  · exact ⟨6, by decide, by rwa [cyclo_eval_six]⟩

theorem cyclo_small_exclusion (n k : ℕ) (hn : 300 < n)
    (h : ¬ ((n - 1).Prime ∨ (n + 1).Prime ∨ (n ^ 2 + n + 1).Prime ∨
      (n ^ 2 + 1).Prime ∨ (n ^ 2 - n + 1).Prime))
    (hk : ((cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime) :
    k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> subst k
  · exact h (Or.inl (by simpa only [cyclo_eval_one n (by omega)] using hk))
  · exact h (Or.inr (Or.inl (by simpa only [cyclo_eval_two] using hk)))
  · exact h (Or.inr (Or.inr (Or.inl (by simpa only [cyclo_eval_three] using hk))))
  · exact h (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [cyclo_eval_four] using hk)))))
  · exact h (Or.inr (Or.inr (Or.inr (Or.inr (by simpa only [cyclo_eval_six] using hk)))))

namespace OMA.R_OeisA117545_conjecture_R1_H2_R2
open Polynomial

/-- A uniform enclosure independent of the index. -/
def H1 : Prop := ∀ n k : ℕ, 5 ≤ n → 0 < k →
  3 * n ^ k.totient ≤ 4 * ((cyclotomic k ℤ).eval (n : ℤ)).natAbs ∧
  3 * ((cyclotomic k ℤ).eval (n : ℤ)).natAbs ≤ 4 * n ^ k.totient

/-- A search purely over primes, needed only after testing the five linear and quadratic values. -/
def H2 : Prop := ∀ n : ℕ, 300 < n →
  ¬ ((n-1).Prime ∨ (n+1).Prime ∨ (n^2+n+1).Prime ∨ (n^2+1).Prime ∨ (n^2-n+1).Prime) →
  ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧ 2 * n ^ (orderOf (n : ZMod p)).totient < 3*p

/-- At its multiplicative order, a prime passing the size test is the whole value. -/
theorem value_at_order (bound : H1) {n p : ℕ} [Fact p.Prime] (hn : 5 ≤ n)
    (hpn : ¬ p ∣ n) (hsize : 2 * n ^ (orderOf (n : ZMod p)).totient < 3*p) :
    ((cyclotomic (orderOf (n : ZMod p)) ℤ).eval (n:ℤ)).natAbs = p := by
  let k := orderOf (n : ZMod p)
  let a := ((cyclotomic k ℤ).eval (n:ℤ)).natAbs
  have hk : 0 < k := cyclo_order_pos hpn
  obtain ⟨hl, hu⟩ := bound n k hn hk
  change 3 * n ^ k.totient ≤ 4*a at hl
  change 3*a ≤ 4*n ^ k.totient at hu
  change 2 * n ^ k.totient < 3*p at hsize
  have hnpos : 0 < n ^ k.totient := pow_pos (by omega) _
  have ha : 0 < a := by omega
  have hlt : a < p+p := by omega
  have hdiv : p ∣ a := cyclo_dvd_eval_of_order hpn
  obtain ⟨c,hc⟩ := hdiv
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hsmall : c < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    omega
  have hc1 : c = 1 := by
    rcases (by omega : c = 0 ∨ c = 1) with h | h
    · simp [h] at hc; omega
    · exact h
  simpa [hc1] using hc

/-- Conversely, the prime value itself has the right order and passes the same test. -/
theorem large_prime_iff (bound : H1) {n p : ℕ} [Fact p.Prime] (hn : 300 < n) :
    (∃ k : ℕ, 0 < k ∧ ((cyclotomic k ℤ).eval (n:ℤ)).natAbs = p) ↔
      ¬ p ∣ n ∧ 2 * n ^ (orderOf (n : ZMod p)).totient < 3*p := by
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨hpn,ho⟩ := cyclo_order_of_prime_eval hn hk he
    refine ⟨hpn,?_⟩
    have h := (bound n k (by omega) hk).1
    rw [he] at h
    rw [← ho]
    have hp := (Fact.out : p.Prime).pos
    omega
  · rintro ⟨hpn,hs⟩
    exact ⟨_,cyclo_order_pos hpn,value_at_order bound (by omega) hpn hs⟩

theorem remaining_necessary (bound : H1) (all : OMA.R_OeisA117545_conjecture_R1.H2) : H2 := by
  intro n hn _
  obtain ⟨k,hk,hp⟩ := all n hn
  let p := ((cyclotomic k ℤ).eval (n:ℤ)).natAbs
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,(large_prime_iff bound hn).mp ⟨k,hk,rfl⟩⟩

theorem main : H1 → H2 → OMA.R_OeisA117545_conjecture_R1.H2 := by
  intro bound residual n hn
  by_cases small : (n-1).Prime ∨ (n+1).Prime ∨ (n^2+n+1).Prime ∨ (n^2+1).Prime ∨ (n^2-n+1).Prime
  · exact cyclo_small_witness n hn small
  obtain ⟨p,hp,hpn,hs⟩ := residual n hn small
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,he⟩ := (large_prime_iff bound hn).mpr ⟨hpn,hs⟩
  exact ⟨k,hk,he ▸ hp⟩

end OMA.R_OeisA117545_conjecture_R1_H2_R2

