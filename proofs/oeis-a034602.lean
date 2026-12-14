import OMAStatements.S_oeis_a034602

/-!
# A034602: the Wolstenholme quotient and the general formula of A223886

Credit: @barislabs

For `n ≥ 3` the prime `p = prime n` is at least `5`. Wolstenholme's theorem `p ^ 3 ∣ C(2p, p) - 2`:
* Vandermonde gives `C(2p, p) = ∑_{i ≤ p} C(p, i) ^ 2`, so
  `C(2p, p) - 2 = ∑_{0 < i < p} C(p, i) ^ 2`.
* For `0 < i < p`, `p ∣ C(p, i)`; write `C(p, i) = p c_i`. Then `i c_i = C(p - 1, i - 1)`, which is
  `(-1) ^ (i - 1)` modulo `p`, so `c_i ^ 2 ≡ i ^ (p - 3)` by Fermat.
* `∑_{x ∈ ZMod p} x ^ (p - 3) = 0` since `0 < p - 3 < p - 1`, so `p ∣ ∑ c_i ^ 2` and
  `p ^ 3 ∣ p ^ 2 ∑ c_i ^ 2`.
Since `C(2p, p) = 2 C(2p - 1, p)` and `p` is odd, all three claims follow.
-/

namespace OMA.A034602Proof

open Finset

/-- `C(p - 1, j) ≡ (-1) ^ j (mod p)` for `j < p`, from Pascal's rule and `p ∣ C(p, j + 1)`. -/
lemma choose_pred (p : ℕ) [hp : Fact p.Prime] :
    ∀ j, j < p → ((p - 1).choose j : ZMod p) = (-1) ^ j
  | 0, _ => by simp
  | j + 1, hj => by
    have h := Nat.choose_succ_succ' (p - 1) j
    rw [Nat.sub_add_cancel hp.out.one_le] at h
    have hz : (p.choose (j + 1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (hp.out.dvd_choose_self (by omega) hj)
    rw [h, Nat.cast_add, choose_pred p j (by omega)] at hz
    rw [pow_succ, mul_neg_one, eq_neg_iff_add_eq_zero, add_comm, hz]

/-- For `0 < i < p`, `(C(p, i) / p) ^ 2 ≡ i ^ (p - 3) (mod p)`. -/
lemma quot_sq (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (i : ℕ) (hi : i ∈ Ico 1 p) :
    (((p.choose i / p : ℕ) : ZMod p)) ^ 2 = (i : ZMod p) ^ (p - 3) := by
  obtain ⟨hi1, hip⟩ := mem_Ico.mp hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hdvd := hp.out.dvd_choose_self (Nat.succ_ne_zero j) hip
  have hmul := Nat.add_one_mul_choose_eq (p - 1) j
  rw [Nat.sub_add_cancel hp.out.one_le, ← Nat.mul_div_cancel' hdvd, mul_assoc] at hmul
  have hc := Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
  have hc' : ((p.choose (j + 1) / p : ℕ) : ZMod p) * ((j + 1 : ℕ) : ZMod p) = (-1) ^ j := by
    rw [← Nat.cast_mul, ← hc, choose_pred p j (by omega)]
  have hne : ((j + 1 : ℕ) : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hip)
  have hf := ZMod.pow_card_sub_one_eq_one hne
  rw [show p - 1 = 2 + (p - 3) by omega, pow_add] at hf
  have hsq : ((-1 : ZMod p) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  set c := (↑(p.choose (j + 1) / p) : ZMod p)
  set x := ((j + 1 : ℕ) : ZMod p)
  linear_combination (-c ^ 2) * hf +
    x ^ (p - 3) * (c * x + (-1) ^ j) * hc' + x ^ (p - 3) * hsq

/-- Wolstenholme: `p ^ 3 ∣ C(2p, p) - 2` for primes `p ≥ 5`. -/
lemma wolstenholme (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : p ^ 3 ∣ (2 * p).choose p - 2 := by
  haveI := Fact.mk hp
  have hsplit : (2 * p).choose p = ∑ i ∈ Ico 1 p, p ^ 2 * (p.choose i / p) ^ 2 + 2 := by
    rw [← Nat.sum_range_choose_sq, sum_range_succ, range_eq_Ico,
      sum_eq_sum_Ico_succ_bot hp.pos]
    rw [sum_congr rfl fun i hi => (show p.choose i ^ 2 = p ^ 2 * (p.choose i / p) ^ 2 by
      rw [← mul_pow, Nat.mul_div_cancel' (hp.dvd_choose_self (by
        have := (mem_Ico.mp hi).1; omega) (mem_Ico.mp hi).2)])]
    simp; ring
  rw [hsplit, Nat.add_sub_cancel, ← mul_sum, pow_succ]
  refine mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
  push_cast
  rw [sum_congr rfl (quot_sq p h5)]
  have hk : p - 3 ≠ 0 := by omega
  have e : ∑ x : ZMod p, x ^ (p - 3) = ∑ i ∈ Ico 1 p, (i : ZMod p) ^ (p - 3) := by
    rw [sum_nbij' (g := fun n : ℕ => (n : ZMod p) ^ (p - 3)) ZMod.val Nat.cast
      (fun x _ => mem_range.2 x.val_lt) (fun _ _ => mem_univ _)
      (fun x _ => ZMod.natCast_zmod_val x) (fun n hn => ZMod.val_cast_of_lt (mem_range.1 hn))
      (fun x _ => by simp only [ZMod.natCast_zmod_val]), range_eq_Ico,
      sum_eq_sum_Ico_succ_bot hp.pos]
    simp [zero_pow hk]
  rw [← e]
  exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) (p - 3) (by rw [ZMod.card]; omega)

/-- `C(2p, p) = 2 C(2p - 1, p)` for `p ≥ 1`, by Pascal's rule and symmetry. -/
lemma choose_two_mul (p : ℕ) (hp : 1 ≤ p) : (2 * p).choose p = 2 * (2 * p - 1).choose p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
    Nat.choose_succ_succ', ← Nat.choose_symm_half]
  ring

end OMA.A034602Proof

open OMA.S_oeis_a034602 OMA.A034602Proof in
/-- The three claims for `p = prime n`, `n ≥ 3` (so `p ≥ 5`). -/
theorem OMA.solution : type_of% @OMA.S_oeis_a034602.main := by
  intro n hn
  simp only [a, general, one_mul, mul_one, Nat.choose_one_right]
  set p := prime n
  have hp : p.Prime := Nat.prime_nth_prime _
  have h5 : 5 ≤ p := Nat.nth_prime_two_eq_five ▸
    (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (by omega : 2 ≤ n - 1)
  have h2 : (2 * p).choose p - 2 = 2 * ((2 * p - 1).choose p - 1) := by
    rw [choose_two_mul p (by omega), Nat.mul_sub_left_distrib, mul_one]
  have hw := wolstenholme p hp h5
  rw [h2] at hw ⊢
  have hc := Nat.Coprime.pow_left 3 (Nat.coprime_two_right.2 (hp.odd_of_ne_two (by omega)))
  exact ⟨hc.dvd_of_dvd_mul_left hw, mul_dvd_mul_left 2 (hc.dvd_of_dvd_mul_left hw),
    (Nat.mul_div_mul_left _ _ two_pos).symm⟩
