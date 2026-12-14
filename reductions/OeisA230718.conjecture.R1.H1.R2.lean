import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! Complete blocks of consecutive powers obstruct certain odd prime factors
of the endpoint. The power sum in a block of length `p^a` is congruent to
`-p^(a-1)` modulo `p^a` when `p` is odd and `p-1` divides the exponent. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R2

open Finset

private def block (n s l : ℕ) : ℕ :=
  ∑ i ∈ range l, (s + i) ^ n

private theorem block_split (n s l q : ℕ) :
    block n s (q * l) = ∑ j ∈ range q, block n (s + j*l) l := by
  induction q with
  | zero => simp [block]
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_succ, ← ih]
    simpa [block, Nat.add_assoc] using
      (sum_range_add (fun i : ℕ => (s+i)^n) (q*l) l)

private theorem block_shift (n s l : ℕ) :
    block n s l ≡ block n 0 l [MOD l] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  induction s with
  | zero => rfl
  | succ s ih =>
    have hends : ((s : ZMod l) + (l : ZMod l))^n = (s : ZMod l)^n := by simp
    have hsplit : block n s l + (s+l)^n = block n (s+1) l + s^n := by
      unfold block
      rw [← sum_range_succ (fun i : ℕ => (s+i)^n)]
      rw [sum_range_succ']
      simp [← Nat.add_assoc, Nat.add_right_comm]
    have hcast := congrArg (fun x : ℕ => (x : ZMod l)) hsplit
    push_cast at hcast
    rw [hends, add_right_cancel_iff] at hcast
    exact hcast.symm.trans ih

private theorem pow_shift_sqzero {R : Type*} [CommRing R] (x y : R)
    (hy : y^2 = 0) (n : ℕ) :
    (x+y)^n = x^n + (n : R)*x^(n-1)*y := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    · have hpred : n - 1 + 1 = n := by omega
      have hxp : x^(n-1)*x = x^n := by rw [← pow_succ, hpred]
      simp only [pow_succ (x+y), ih, Nat.cast_succ, Nat.add_sub_cancel]
      calc
        _ = x^n*x + (n:R)*(x^(n-1)*x)*y + x^n*y + (n:R)*x^(n-1)*y^2 := by ring
        _ = _ := by rw [hy, hxp, pow_succ x n]; ring

private theorem base {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p-1 ∣ n) :
    block n 0 p ≡ p-1 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [block, zero_add, Nat.cast_sum, Nat.cast_pow]
  have h0 : (0 : ℕ) ∈ range p := mem_range.mpr hp.pos
  rw [← sum_erase_add _ _ h0]
  simp only [Nat.cast_zero, zero_pow hn.ne', add_zero]
  have hall : ∀ i ∈ (range p).erase 0, (i : ZMod p)^n = 1 := by
    intro i hi
    have hip := mem_range.mp (mem_erase.mp hi).2
    have hipos : 0 < i := Nat.pos_of_ne_zero (mem_erase.mp hi).1
    have hz : (i : ZMod p) ≠ 0 := by
      exact fun he => (not_le_of_gt hip) (Nat.le_of_dvd hipos ((ZMod.natCast_eq_zero_iff i p).mp he))
    obtain ⟨c, hc⟩ := hd
    rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow]
  rw [sum_congr rfl hall]
  simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem h0, card_range]

private theorem lift {p n a : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    block n 0 (p^(a+1+1)) ≡ p * block n 0 (p^(a+1)) [MOD p^(a+1+1)] := by
  let l := p^(a+1)
  let M := p^(a+1+1)
  let R := ZMod M
  have hm : M = p * l := by dsimp [M,l]; rw [pow_succ, mul_comm]
  have hz : ((p : ℕ) : R) * ((l : ℕ) : R) = 0 := by
    rw [← Nat.cast_mul, ← hm]
    exact ZMod.natCast_self M
  have hs : ((l : ℕ) : R)^2 = 0 := by
    rw [← Nat.cast_pow]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    change p^(a+1+1) ∣ (p^(a+1))^2
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  have hj : (∑ j ∈ range p, (j : R)) = (p : R) * ((p-1:ℕ)/2 : ℕ) := by
    rw [← Nat.cast_sum, sum_range_id]
    obtain ⟨b, hb⟩ := hp.odd_of_ne_two ho
    have hhalf : (p - 1) / 2 = b := by omega
    rw [hhalf, show p * (p-1) / 2 = p*b by
      rw [show p-1 = 2*b by omega, ← Nat.mul_assoc, Nat.mul_comm p 2]
      rw [Nat.mul_assoc]; omega, Nat.cast_mul]
  apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
  rw [show p^(a+1+1) = p*l from hm, block_split]
  simp only [block, Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_zero]
  change (∑ j ∈ range p, ∑ i ∈ range l, ((0:R)+(j:R)*(l:R)+(i:R))^n) =
    (p:R) * (∑ i ∈ range l, ((0:R)+(i:R))^n)
  simp only [zero_add]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have ht (j : ℕ) : ((j:R)*(l:R)+(i:R))^n =
      (i:R)^n + (n:R)*(i:R)^(n-1)*((j:R)*(l:R)) := by
    rw [add_comm]
    exact pow_shift_sqzero _ _ (by rw [mul_pow, hs, mul_zero]) n
  simp_rw [ht, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have he (j : ℕ) : (n:R)*(i:R)^(n-1)*((j:R)*(l:R)) =
      (n:R)*(i:R)^(n-1)*(l:R)*(j:R) := by ring
  simp_rw [he, ← mul_sum, hj]
  suffices hh : (n:R)*(i:R)^(n-1)*(l:R)*((p:R)*((p-1:ℕ)/2 : ℕ)) = 0 by rw [hh, add_zero]
  calc
    _ = (n:R)*(i:R)^(n-1)*(((p:R)*(l:R)) * ((p-1:ℕ)/2 : ℕ)) := by ring
    _ = 0 := by rw [hz]; simp

/-- Power sum on any full block of odd prime-power length. -/
theorem block_congruence {p n : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hn : 0 < n) (hd : p-1 ∣ n) (a s : ℕ) :
    block n s (p^(a+1)) ≡ p^a*(p-1) [MOD p^(a+1)] := by
  refine (block_shift n s _).trans ?_
  induction a with
  | zero => simpa using base hp hn hd
  | succ a ih =>
    refine (lift (a := a) hp ho).trans ?_
    have h := ih.mul_left' p
    have hm : p * p^(a+1) = p^(a+1+1) := by rw [pow_succ p (a+1), mul_comm]
    rw [hm, ← mul_assoc, mul_comm p (p^a), ← pow_succ] at h
    exact h

/-- If the length has positive `p`-adic valuation `a`, the total
is not divisible by `p^a`. -/
theorem full_blocks_not_dvd {p n l : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hn : 0 < n) (hd : p-1 ∣ n) (hl : 0 < l) (hpl : p ∣ l) (s : ℕ) :
    ¬ p^(l.factorization p) ∣ block n s l := by
  let a := l.factorization p
  let q := l / p^a
  have hdq : ¬ p ∣ q := (hp.coprime_iff_not_dvd).mp (Nat.coprime_ordCompl hp hl.ne')
  have ha : 1 ≤ a := (hp.pow_dvd_iff_le_factorization hl.ne').mp (by simpa using hpl)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, a = b+1 := ⟨a-1, by omega⟩
  have hlen : l = q * p^(b+1) := by
    rw [← hb, mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self l p).symm
  have hsum : block n s l ≡ q * (p^b * (p-1)) [MOD p^(b+1)] := by
    rw [hlen, block_split]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_sum, Nat.cast_mul, ← nsmul_eq_mul, ← card_range (n := q), ← sum_const, card_range]
    apply sum_congr rfl
    intro j _
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (block_congruence hp ho hn hd b _)
  change ¬ p^a ∣ block n s l
  rw [hb]
  intro hadd
  have hmul := (hsum.dvd_iff (dvd_refl _)).mp hadd
  rw [pow_succ, show q * (p^b * (p-1)) = p^b * (q * (p-1)) by ring] at hmul
  have he := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hmul
  rcases hp.dvd_mul.mp he with hq | hpm
  · exact hdq hq
  · exact (not_le_of_gt (by have := hp.two_le; omega : p-1 < p)) (Nat.le_of_dvd (by have := hp.two_le; omega) hpm)

private theorem three_mul_lt_pow_two (n : ℕ) (hn : 4 ≤ n) : 3*n < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

private theorem aligned_not_dvd {p n N k : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hn : 3 < n) (hN : N ≤ 3*n) (hk : k < N)
    (hd : p-1 ∣ n) (hl : p ∣ N-k) :
    ¬ p^n ∣ ∑ i ∈ Ico k N, i^n := by
  rw [sum_Ico_eq_sum_range]
  change ¬ p^n ∣ block n k (N-k)
  have he := Nat.ordProj_mul_ordCompl_eq_self (N-k) p
  have hpow : p^((N-k).factorization p) ≤ N-k := by
    apply Nat.le_of_dvd (by omega)
    exact ⟨_, he.symm⟩
  have hsize : N-k < p^n := by
    have := three_mul_lt_pow_two n (by omega)
    have := Nat.pow_le_pow_left hp.two_le n
    omega
  have haa : (N-k).factorization p ≤ n := by
    by_contra hf
    have := Nat.pow_le_pow_right hp.pos (show n ≤ (N-k).factorization p by omega)
    omega
  exact fun hv => full_blocks_not_dvd hp ho (by omega) hd (by omega) hl k
    (dvd_trans (pow_dvd_pow p haa) hv)

/-- A suffix whose endpoint has an odd prime divisor `p` with `p-1 ∣ n`
cannot start at residue zero or one modulo `p`. -/
theorem start_residue {p n N k : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hn : 3 < n) (hN : N ≤ 3*n) (hk : 1 ≤ k) (hkN : k < N)
    (hpd : p ∣ N) (hd : p-1 ∣ n) (hs : p^n ∣ ∑ i ∈ Ico k N, i^n) :
    2 ≤ k % p := by
  by_contra hh
  have hcases : k % p = 0 ∨ k % p = 1 := by omega
  rcases hcases with hzero | hone
  · have hdiv : p ∣ k := Nat.dvd_of_mod_eq_zero hzero
    exact aligned_not_dvd hp ho hn hN hkN hd (Nat.dvd_sub hpd hdiv) hs
  · have hdiv : p ∣ k-1 := by
      exact ⟨k/p, by have := Nat.mod_add_div k p; omega⟩
    have heq : ∑ i ∈ Ico (k-1) N, i^n = (k-1)^n + ∑ i ∈ Ico k N, i^n := by
      rw [← Finset.insert_Ico_add_one_left_eq_Ico (show k-1 < N by omega), Finset.sum_insert]
      · rw [show k-1+1 = k by omega]
      · simp only [mem_Ico]; omega
    exact aligned_not_dvd hp ho hn hN (by omega : k-1 < N) hd (Nat.dvd_sub hpd hdiv)
      (by rw [heq]; exact dvd_add (pow_dvd_pow_of_dvd hdiv n) hs)

-- Credit for the parent reduction and endpoint bound: @ArtemCherbaev.

/-- At each applicable odd prime, the divisibility test is equivalent
to the same test restricted to starting residues other than zero and one. -/
def H1 : Prop :=
  ∀ n N k p : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N - 2) →
    (N - 1) ^ n + (N - 2) ^ n ≤ N ^ n →
    p ∈ N.primeFactors → p ≠ 2 → p - 1 ∣ n →
    ((p ^ (n * N.factorization p) ∣ ∑ i ∈ Ico k N, i ^ n) ↔
      (2 ≤ k % p ∧ p ^ (n * N.factorization p) ∣ ∑ i ∈ Ico k N, i ^ n))

/-- Search only starts with a nontrivial residue at each applicable odd prime. -/
def H2 : Prop :=
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N - 2) ∧
    (N - 1) ^ n + (N - 2) ^ n ≤ N ^ n ∧
    ∀ p ∈ N.primeFactors,
      if p ≠ 2 ∧ p - 1 ∣ n then
        2 ≤ k % p ∧ p ^ (n * N.factorization p) ∣ ∑ i ∈ Ico k N, i ^ n
      else p ^ (n * N.factorization p) ∣ ∑ i ∈ Ico k N, i ^ n

theorem odd_prime_test : H1 := by
  intro n N k p hn hN hk hpair hp hodd he
  constructor
  · intro hd
    refine ⟨?_, hd⟩
    have hNn := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
    have ⟨hlo, hhi⟩ := mem_Icc.mp hk
    obtain ⟨hp', hpd, hN0⟩ := Nat.mem_primeFactors.mp hp
    have ha : 1 ≤ N.factorization p := (hp'.pow_dvd_iff_le_factorization hN0).mp
      (by simpa using hpd)
    refine start_residue hp' hodd hn hNn hlo (by omega) hpd he ?_
    exact dvd_trans (pow_dvd_pow p (by simpa using Nat.mul_le_mul_left n ha)) hd
  · exact And.right

theorem main : H1 → H2 → OMA.R_OeisA230718_conjecture_R1.H1 := by
  rintro htest ⟨n, N, k, hn, hN, hk, hpair, hdiv⟩
  refine ⟨n, N, k, hn, hN, hk, hpair, ?_⟩
  intro p hp
  have hd := hdiv p hp
  split_ifs at hd with h
  · exact (htest n N k p hn hN hk hpair hp h.1 h.2).mpr hd
  · exact hd

end OMA.R_OeisA230718_conjecture_R1_H1_R2
