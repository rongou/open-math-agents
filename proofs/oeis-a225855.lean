import OMAStatements.S_oeis_a225855
import Mathlib

open Finset

namespace OMA.P225855

private def weight (m : ℕ) : ℤ := (-1) ^ (Nat.digits 2 m).sum

private lemma weight_shift (i m : ℕ) : weight (2 ^ i * m) = weight m := by
  by_cases hm : m = 0
  · simp [hm]
  · simp [weight, Nat.digits_base_pow_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero hm)]

private lemma weight_high_bit {l m : ℕ} (hm : m < 2 ^ l) :
    weight (2 ^ l + m) = -weight m := by
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) m).2 hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlen
  have h := Nat.digits_append_zeroes_append_digits
    (b := 2) (k := k) (m := 1) (n := m) (by decide) (by decide)
  rw [← hk, mul_one, add_comm m] at h
  rw [weight, ← h]
  simp [weight, pow_succ]

/-- Adding a leading binary digit multiplies the generating sum by \(1-x^{2^l}\). -/
private lemma binary_sum_dvd {R : Type*} [CommRing R] (x : R) (l : ℕ) :
    (x - 1) ^ l ∣ ∑ m ∈ range (2 ^ l), weight m • x ^ m := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, show (2 : ℕ) ^ (l + 1) = 2 ^ l + 2 ^ l by ring, sum_range_add]
    have h : (∑ m ∈ range (2 ^ l), weight (2 ^ l + m) • x ^ (2 ^ l + m)) =
        -(∑ m ∈ range (2 ^ l), weight m • x ^ m) * x ^ (2 ^ l) := by
      rw [neg_mul, sum_mul, ← sum_neg_distrib]
      apply sum_congr rfl
      intro m hm
      rw [weight_high_bit (mem_range.mp hm), neg_smul, pow_add, mul_comm (x ^ (2 ^ l)),
        smul_mul_assoc]
    rw [h, show ∀ y : R, y + -y * x ^ (2 ^ l) = y * (1 - x ^ (2 ^ l)) by
      intro y
      ring]
    have hd : x - 1 ∣ 1 - x ^ (2 ^ l) := by
      rw [← neg_sub (x ^ (2 ^ l)) 1, dvd_neg]
      simpa only [one_pow] using sub_dvd_pow_sub_pow x 1 (2 ^ l)
    exact mul_dvd_mul ih hd

/-- The nonconstant terms below degree \(p\) in the binomial expansion
of \((1+(x-1))^p\) are multiples of \(p(x-1)\). -/
private lemma prime_step {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (x : R) (hx : x ^ p = 1) : (p : R) * (x - 1) ∣ (x - 1) ^ p := by
  let t := x - 1
  change (p : R) * t ∣ t ^ p
  have h : (t + 1) ^ p = 1 := by simpa [t] using hx
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hsplit : (t + 1) ^ p = (∑ j ∈ range q, t ^ (j + 1) * (p.choose (j + 1) : R))
      + 1 + t ^ p := by
    rw [add_pow, sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
    conv_lhs =>
      arg 1
      rw [show range p = range (q + 1) by rw [hq], sum_range_succ']
    simp
  have hz : t ^ p = -(∑ j ∈ range q, t ^ (j + 1) * (p.choose (j + 1) : R)) := by
    rw [h] at hsplit
    linear_combination -hsplit
  rw [hz, dvd_neg]
  apply Finset.dvd_sum
  intro j hj
  have hjp : j + 1 < p := by
    have := mem_range.mp hj
    omega
  obtain ⟨c, hc⟩ := hp.dvd_choose_self (Nat.succ_ne_zero j) hjp
  refine ⟨t ^ j * (c : R), ?_⟩
  rw [hc, Nat.cast_mul, pow_succ]
  ring

private lemma repeated_prime_step {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (x : R) (hx : x ^ p = 1) (k : ℕ) :
    (p : R) ^ k * (x - 1) ∣ (x - 1) ^ (k * (p - 1) + 1) := by
  let t := x - 1
  change (p : R) ^ k * t ∣ t ^ (k * (p - 1) + 1)
  obtain ⟨c, hc⟩ : (p : R) * t ∣ t ^ p := prime_step hp x hx
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (k + 1) * (p - 1) + 1 = p + k * (p - 1) := by
      rw [Nat.add_mul, one_mul]
      have := hp.pos
      omega
    rw [he, pow_add t p, hc]
    calc
      (p : R) ^ (k + 1) * t = (p : R) * ((p : R) ^ k * t) := by ring
      _ ∣ ((p : R) * c) * t ^ (k * (p - 1) + 1) :=
        mul_dvd_mul (dvd_mul_right _ _) ih
      _ = ((p : R) * t * c) * t ^ (k * (p - 1)) := by rw [pow_succ]; ring

private lemma reduce_count {i p l : ℕ} (hl : i + l = 2 ^ i * p) :
    OMA.S_oeis_a225855.a (2 ^ i * p) =
      ∑ m ∈ (range (2 ^ l)).filter (fun m => p ∣ m), weight m := by
  have hb : (2 : ℕ) ^ (2 ^ i * p) = 2 ^ i * 2 ^ l := by rw [← pow_add, hl]
  have hi : 0 < (2 : ℕ) ^ i := by positivity
  unfold OMA.S_oeis_a225855.a
  rw [hb]
  symm
  refine sum_bij (fun m _ => 2 ^ i * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_range] at hm ⊢
    exact ⟨(Nat.mul_lt_mul_left hi).2 hm.1, (Nat.mul_dvd_mul_iff_left hi).2 hm.2⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left hi he
  · intro b hb'
    simp only [mem_filter, mem_range] at hb'
    obtain ⟨m, hm⟩ := (dvd_mul_right (2 ^ i) p).trans hb'.2
    refine ⟨m, ?_, hm.symm⟩
    rw [hm] at hb'
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hi).1 hb'.1),
      (Nat.mul_dvd_mul_iff_left hi).1 hb'.2⟩
  · intro m _
    exact (weight_shift i m).symm

/-- The coefficient of the identity in the cyclic group algebra counts the
signed multiples of \(p\). -/
private lemma count_dvd {p : ℕ} (hp : p.Prime) {k l : ℕ}
    (hl : k * (p - 1) + 1 ≤ l) :
    (p : ℤ) ^ k ∣ ∑ m ∈ (range (2 ^ l)).filter (fun m => p ∣ m), weight m := by
  let x : AddMonoidAlgebra ℤ (ZMod p) := AddMonoidAlgebra.single 1 1
  have hxpow (m : ℕ) : x ^ m = AddMonoidAlgebra.single (m : ZMod p) 1 := by
    simp [x, AddMonoidAlgebra.single_pow, nsmul_eq_mul]
  have hx : x ^ p = 1 := by
    rw [hxpow, (ZMod.natCast_eq_zero_iff p p).2 (dvd_refl p), AddMonoidAlgebra.one_def]
  have hd : (p : AddMonoidAlgebra ℤ (ZMod p)) ^ k ∣
      ∑ m ∈ range (2 ^ l), weight m • x ^ m :=
    (dvd_mul_right _ _).trans <| (repeated_prime_step hp x hx k).trans <|
      (pow_dvd_pow _ hl).trans (binary_sum_dvd x l)
  obtain ⟨f, hf⟩ := hd
  refine ⟨f.coeff 0, ?_⟩
  have he := congrArg (fun g : AddMonoidAlgebra ℤ (ZMod p) => g.coeff 0) hf
  simpa only [hxpow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    ZMod.natCast_eq_zero_iff, zsmul_eq_mul (α := ℤ), Int.cast_id, mul_ite, mul_one, mul_zero,
    AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_pow, nsmul_zero,
    AddMonoidAlgebra.coeff_single_zero_mul, sum_filter] using he

private theorem solve : type_of% @OMA.S_oeis_a225855.main := by
  intro i p _ hp
  have hi : i < 2 ^ i := Nat.lt_pow_self (by decide : 1 < 2)
  have he : 2 ^ i * (p - 1) + 2 ^ i = 2 ^ i * p := by
    calc
      2 ^ i * (p - 1) + 2 ^ i = 2 ^ i * (p - 1 + 1) := by rw [Nat.mul_add, mul_one]
      _ = 2 ^ i * p := by rw [Nat.sub_add_cancel hp.one_le]
  have hil : i ≤ 2 ^ i * p := by omega
  rw [reduce_count (Nat.add_sub_of_le hil)]
  exact count_dvd hp (by omega)

end OMA.P225855

theorem OMA.solution : type_of% @OMA.S_oeis_a225855.main := OMA.P225855.solve
