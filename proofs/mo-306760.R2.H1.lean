import OMAReductions.R_mo_306760_R2

/-!
# MO 306760, reduction R2, step H1.  Credit: @bigdegenenergy

For n = 2^a * q with q an odd prime, the nonunitary divisor sum is
(sum over 0 < i < a of 2^i) * (1 + q).  Equality with n forces 2^a = 2(q+1), so
q = 2^(a-1) - 1 and n = 4 * (2^(a-2) * q), with 2^(a-2) * q an even perfect number
(Euclid; proved directly here via the divisor sum).
-/

namespace OMA.P_mo_306760_R2_H1

open Finset

lemma divs {q : ℕ} (hq : q.Prime) (hodd : Odd q) (a : ℕ) :
    (2 ^ a * q).divisors =
      (range (a + 1)).image (fun i => 2 ^ i) ∪ (range (a + 1)).image (fun i => 2 ^ i * q) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hd, -⟩
    obtain ⟨y, z, hy, hz, hyz⟩ := Nat.dvd_mul.1 hd
    subst hyz
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hy
    rcases (Nat.dvd_prime hq).1 hz with rfl | rfl
    · left; exact ⟨i, by omega, by ring⟩
    · right; exact ⟨i, by omega, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) q,
        (Nat.mul_pos (by positivity) hq.pos).ne'⟩
    · exact ⟨Nat.mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) q,
        (Nat.mul_pos (by positivity) hq.pos).ne'⟩

lemma sumL {q : ℕ} (hq : q.Prime) (hodd : Odd q) (a : ℕ) (f : ℕ → ℕ) :
    ∑ d ∈ (2 ^ a * q).divisors, f d =
      ∑ i ∈ range (a + 1), f (2 ^ i) + ∑ i ∈ range (a + 1), f (2 ^ i * q) := by
  have hdisj : Disjoint ((range (a + 1)).image (fun i => 2 ^ i))
      ((range (a + 1)).image (fun i => 2 ^ i * q)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    obtain ⟨i, _, rfl⟩ := hx1
    obtain ⟨j, _, hj⟩ := hx2
    have h1 : q ∣ 2 ^ i := ⟨2 ^ j, by rw [← hj]; ring⟩
    have h2 : q ∣ 2 := hq.dvd_of_dvd_pow h1
    have h3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2
    subst h3
    exact absurd hodd (by decide)
  have hi1 : Set.InjOn (fun i => 2 ^ i) (range (a + 1) : Set ℕ) := by
    intro i _ j _ h
    exact Nat.pow_right_injective le_rfl h
  have hi2 : Set.InjOn (fun i => 2 ^ i * q) (range (a + 1) : Set ℕ) := by
    intro i _ j _ h
    exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hq.pos h)
  rw [divs hq hodd a, Finset.sum_union hdisj, Finset.sum_image hi1, Finset.sum_image hi2]

lemma cop {q : ℕ} (hq : q.Prime) (hodd : Odd q) (i j : ℕ) :
    Nat.Coprime (2 ^ i) (2 ^ j * q) ↔ (i = 0 ∨ j = 0) := by
  have hq2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2
    (by rintro rfl; exact absurd hodd (by decide))
  rw [Nat.coprime_mul_iff_right]
  have h1 : Nat.Coprime (2 ^ i) q := Nat.Coprime.pow_left _ hq2
  rw [and_iff_left h1]
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    obtain ⟨hi, hj⟩ := hne
    have : 2 ∣ Nat.gcd (2 ^ i) (2 ^ j) := Nat.dvd_gcd (dvd_pow_self 2 hi) (dvd_pow_self 2 hj)
    rw [Nat.Coprime.gcd_eq_one h] at this
    exact absurd (Nat.le_of_dvd one_pos this) (by norm_num)
  · rintro (rfl | rfl) <;> simp

lemma key {q : ℕ} (hq : q.Prime) (hodd : Odd q) (a : ℕ) :
    OMA.S_mo_306760.nonunitaryDivisorSum (2 ^ a * q) =
      (∑ i ∈ range (a + 1), (if i = 0 ∨ i = a then 0 else 2 ^ i)) * (1 + q) := by
  unfold OMA.S_mo_306760.nonunitaryDivisorSum
  rw [Finset.sum_filter, sumL hq hodd, mul_add, mul_one, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have e : 2 ^ a * q / 2 ^ i = 2 ^ (a - i) * q := by
      rw [show 2 ^ a = 2 ^ i * 2 ^ (a - i) by rw [← pow_add]; congr 1; omega, mul_assoc,
        Nat.mul_div_cancel_left _ (by positivity)]
    rw [e]
    by_cases hc : Nat.Coprime (2 ^ i) (2 ^ (a - i) * q)
    · rw [if_neg (not_not.2 hc)]
      have := (cop hq hodd _ _).1 hc
      rw [if_pos (by omega)]
    · rw [if_pos hc]
      have : ¬(i = 0 ∨ a - i = 0) := fun h => hc ((cop hq hodd _ _).2 h)
      rw [if_neg (by omega)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have e : 2 ^ a * q / (2 ^ i * q) = 2 ^ (a - i) := by
      rw [Nat.mul_div_mul_right _ _ hq.pos, Nat.pow_div (by omega) (by norm_num)]
    rw [e]
    by_cases hc : Nat.Coprime (2 ^ i * q) (2 ^ (a - i))
    · rw [if_neg (not_not.2 hc)]
      have := (cop hq hodd _ _).1 (Nat.coprime_comm.1 hc)
      rw [if_pos (by omega), zero_mul]
    · rw [if_pos hc]
      have : ¬(a - i = 0 ∨ i = 0) := fun h => hc (Nat.coprime_comm.1 ((cop hq hodd _ _).2 h))
      rw [if_neg (by omega)]

lemma aux (b : ℕ) : ∑ i ∈ range b, 2 ^ (i + 1) + 2 = 2 ^ (b + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (b + 1)]
    omega

lemma aux2 (b : ℕ) : ∑ i ∈ range b, 2 ^ i + 1 = 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, pow_succ 2 b]
    omega

lemma gsum (b : ℕ) :
    ∑ i ∈ range (b + 1 + 1), (if i = 0 ∨ i = b + 1 then 0 else 2 ^ i) + 2 = 2 ^ (b + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have e : ∀ i ∈ range b, (if i + 1 = 0 ∨ i + 1 = b + 1 then 0 else 2 ^ (i + 1)) = 2 ^ (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl e]
  simp only [true_or, or_true, if_true]
  have := aux b
  omega

end OMA.P_mo_306760_R2_H1

open OMA.P_mo_306760_R2_H1 in
theorem OMA.solution : OMA.R_mo_306760_R2.H1 := by
  intro a q hq hodd hs
  rw [key hq hodd] at hs
  have hq2 := hq.two_le
  have hq3 : q ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  rcases a with _ | b
  · simp at hs
    omega
  · have hg := gsum b
    generalize hSdef : (∑ i ∈ Finset.range (b + 1 + 1),
      (if i = 0 ∨ i = b + 1 then 0 else 2 ^ i)) = S at hs hg
    have hS2 : S = 2 * q := by
      rw [← hg] at hs
      ring_nf at hs
      linarith
    rcases b with _ | _ | m
    · norm_num at hg; omega
    · norm_num at hg; omega
    · have hpow : 2 ^ (m + 2) = q + 1 := by
        rw [pow_succ 2 (m + 2)] at hg
        omega
      refine ⟨2 ^ (m + 1) * q, by ring, ?_, ⟨2 ^ m * q, by ring⟩⟩
      rw [Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos (by positivity) hq.pos)]
      have hL := sumL hq hodd (m + 1) id
      simp only [id] at hL
      rw [hL, ← Finset.sum_mul]
      have hgeo : ∑ i ∈ Finset.range (m + 1 + 1), 2 ^ i = q := by
        have := aux2 (m + 1 + 1)
        omega
      rw [hgeo]
      have h2 : 2 * (2 ^ (m + 1) * q) = (q + 1) * q := by
        rw [← mul_assoc, ← pow_succ', hpow]
      rw [h2]
      ring
