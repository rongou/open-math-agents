import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2
import Mathlib

/-! Four increasing primes starting at 1525 cannot make 1155 abundant, with any exponents. -/

namespace FourPrimeTail
open Finset ArithmeticFunction
private theorem index_nonneg (n : ℕ) : 0 ≤ n.abundancyIndex := by
  unfold Nat.abundancyIndex
  positivity

private theorem index_mul {a b : ℕ} (h : a.Coprime b) :
    (a*b).abundancyIndex = a.abundancyIndex*b.abundancyIndex := by
  unfold Nat.abundancyIndex
  push_cast
  rw [←Nat.cast_sum, h.sum_divisors_mul]
  push_cast
  ring

private theorem power_index_bound {p t : ℕ} (hp : p.Prime) (lo : 1 < t) (h : t ≤ p) (e : ℕ) :
    (p^e).abundancyIndex ≤ (t:ℚ)/(t-1) := by
  have p1 := hp.one_lt
  have sum := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel (by omega : 1≤p), pow_succ] at sum
  have hsum : (∑ j ∈ range (e+1), p^j) * (p-1) ≤ p^e*p := by omega
  have qsum : ((∑ j ∈ range (e+1), p^j : ℕ) : ℚ)*((p:ℚ)-1) ≤ (p:ℚ)^e*p := by
    have rc := (show ((∑ j ∈ range (e+1), p^j : ℕ) : ℚ)*((p-1:ℕ):ℚ) ≤ (p:ℚ)^e*p by exact_mod_cast hsum)
    simpa [Nat.cast_sub (by omega : 1≤p)] using rc
  have pos : 0 < (p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast p1)
  have pt : 0 < (t:ℚ)-1 := sub_pos.mpr (by exact_mod_cast lo)
  have pp : 0 < (p:ℚ)^e := pow_pos (by exact_mod_cast hp.pos) _
  calc
    (p^e).abundancyIndex ≤ (p:ℚ)/(p-1) := by
      unfold Nat.abundancyIndex
      rw [←ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
      rw [Nat.cast_pow]
      apply (div_le_div_iff₀ pp pos).mpr
      simpa only [mul_comm (p:ℚ)] using qsum
    _ ≤ _ := by
      apply (div_le_div_iff₀ pos pt).mpr
      have hq : (t:ℚ) ≤ p := by exact_mod_cast h
      nlinarith only [hq]

private theorem coprime_base {p : ℕ} (hp : p.Prime) (h : 1155 < p) : Nat.Coprime 1155 p := by
  apply Nat.Coprime.symm
  exact hp.coprime_iff_not_dvd.mpr fun dv => (Nat.le_of_dvd (by decide) dv).not_gt h

/-- The next four possible primes give a common upper bound for the abundancy index. -/
theorem index_tail_lt_two {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (start : 1525 ≤ p) (pq : p<q) (qr : q<r) (rs : r<s) (a b c d : ℕ) :
    (1155*p^a*q^b*r^c*s^d).abundancyIndex < 2 := by
  have lp : 1531 ≤ p := by by_contra! z; interval_cases p <;> norm_num at hp
  have lq : 1543 ≤ q := by
    by_contra! z
    have lower : 1532 ≤ q := by omega
    interval_cases q <;> norm_num at hq
  have lr : 1549 ≤ r := by
    by_contra! z
    have lower : 1544 ≤ r := by omega
    interval_cases r <;> norm_num at hr
  have ls : 1553 ≤ s := by
    by_contra! z
    have lower : 1550 ≤ s := by omega
    interval_cases s <;> norm_num at hs
  have u1 : Nat.Coprime 1155 (p^a) := (coprime_base hp (by omega)).pow_right _
  have u2 : Nat.Coprime (1155*p^a) (q^b) := Nat.Coprime.mul_left
    ((coprime_base hq (by omega)).pow_right _) (((Nat.coprime_primes hp hq).mpr pq.ne).pow _ _)
  have u3 : Nat.Coprime (1155*p^a*q^b) (r^c) := Nat.Coprime.mul_left
    (Nat.Coprime.mul_left ((coprime_base hr (by omega)).pow_right _) (((Nat.coprime_primes hp hr).mpr (by omega)).pow _ _))
    (((Nat.coprime_primes hq hr).mpr qr.ne).pow _ _)
  have u4 : Nat.Coprime (1155*p^a*q^b*r^c) (s^d) := Nat.Coprime.mul_left
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((coprime_base hs (by omega)).pow_right _)
      (((Nat.coprime_primes hp hs).mpr (by omega)).pow _ _))
      (((Nat.coprime_primes hq hs).mpr (by omega)).pow _ _)) (((Nat.coprime_primes hr hs).mpr rs.ne).pow _ _)
  rw [index_mul u4,index_mul u3,index_mul u2,index_mul u1]
  have initial : Nat.abundancyIndex 1155 = 2304/1155 := by decide +kernel
  rw [initial]
  calc
    _ ≤ 2304/1155 * (1531/(1531-1)) * (1543/(1543-1)) * (1549/(1549-1)) * (1553/(1553-1)) := by
      have A := power_index_bound hp (by decide : 1 < 1531) lp a
      have B := power_index_bound hq (by decide : 1 < 1543) lq b
      have C := power_index_bound hr (by decide : 1 < 1549) lr c
      have D := power_index_bound hs (by decide : 1 < 1553) ls d
      have m0 : (0:ℚ) ≤ 2304/1155 := by norm_num
      have m1 := mul_le_mul_of_nonneg_left A m0
      have m2 := mul_le_mul m1 B (index_nonneg _) (by norm_num)
      have m3 := mul_le_mul m2 C (index_nonneg _) (by norm_num)
      exact mul_le_mul m3 D (index_nonneg _) (by norm_num)
    _ < (2:ℚ) := by norm_num
end FourPrimeTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2.H4 := by
  rintro xs ys ⟨slots,seq,len⟩ _ _ _ weird _
  have xl : xs.length = 4 := slots.length_eq.symm
  obtain ⟨⟨p0,e0⟩,⟨p1,e1⟩,⟨p2,e2⟩,⟨p3,e3⟩,rfl⟩ := List.length_eq_four.mp xl
  obtain ⟨⟨p,a⟩,⟨q,b⟩,⟨r,c⟩,⟨s,d⟩,rfl⟩ := List.length_eq_four.mp len
  simp only [List.forall₂_cons, true_implies] at slots
  rcases slots with ⟨⟨_,rfl,_,rfl⟩,⟨_,rfl,_,rfl⟩,⟨_,rfl,_,rfl⟩,⟨_,rfl,_,rfl⟩,_⟩
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ True at seq
  rcases seq with ⟨start,_,hp,_,_,pq,_,hq,_,_,qr,_,hr,_,_,rs,_,hs,_,_,_⟩
  have h := FourPrimeTail.index_tail_lt_two hp hq hr hs start (by omega) (by omega) (by omega) a b c d
  have bad := Nat.abundant_iff_two_lt_abundancyIndex.mp weird.1
  change 2 < Nat.abundancyIndex (3^1*(5^1*(7^1*(11^1*(p^a*(q^b*(r^c*(s^d*1)))))))) at bad
  have prod : 3^1*(5^1*(7^1*(11^1*(p^a*(q^b*(r^c*(s^d*1))))))) = 1155*p^a*q^b*r^c*s^d := by ring
  rw [prod] at bad
  exact (not_lt_of_ge h.le) bad
