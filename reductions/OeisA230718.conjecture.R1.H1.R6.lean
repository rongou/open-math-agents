import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! Arithmetic and reflection constraints on the length of a suffix at
odd exponents. The arguments exclude entire residue classes of lengths. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R6

open Finset

private theorem fixed_power {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p-1 ∣ n-1) (x : ZMod p) : x^n = x := by
  let : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_pow hn.ne'
  · obtain ⟨d,hde⟩ := hd
    rw [show n = (p-1)*d+1 by omega, pow_succ, pow_mul,
      ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

private theorem linear_sum {n k N p : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p-1 ∣ n-1)
    (h : (∑ i ∈ Ico k N, i^n) = N^n) :
    ((∑ i ∈ Ico k N, i : ℕ) : ZMod p) = (N : ZMod p) := by
  have hh := congrArg (fun x : ℕ => (x : ZMod p)) h
  push_cast at hh ⊢
  simpa only [fixed_power hp hn hd] using hh

private theorem twice_interval {k N : ℕ} (hk : k < N) :
    2 * (∑ i ∈ Ico k N, i) = (N-k)*(k+N-1) := by
  rw [sum_Ico_eq_sum_range, two_mul]
  nth_rw 2 [← sum_range_reflect (fun i : ℕ => k+i) (N-k)]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ ∈ range (N-k), (k+N-1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      omega
    _ = _ := by simp

private theorem linear_pair {n k N p : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p-1 ∣ n-1)
    (hk : k < N) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    2*(N:ZMod p) = ((N-k:ℕ):ZMod p)*((k+N-1:ℕ):ZMod p) := by
  have hh := congrArg (fun x : ℕ => (x : ZMod p)) (twice_interval hk)
  push_cast only [Nat.cast_mul, Nat.cast_ofNat] at hh
  rwa [linear_sum hp hn hd hs] at hh

/-- At every odd prime p for which p-1 divides n-1, the suffix
length is not 1 modulo p. -/
theorem length_ne_one {n k N p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 0 < n)
    (hd : p-1 ∣ n-1) (hk : k < N) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (N-k)%p ≠ 1 := by
  intro h
  have hL : ((N-k:ℕ):ZMod p) = 1 := by
    rw [← ZMod.natCast_mod (N-k) p, h, Nat.cast_one]
  have hh := linear_pair hp hn hd hk hs
  rw [hL, one_mul] at hh
  have hcent := congrArg (fun x : ℕ => (x : ZMod p))
    (show (k+N-1)+(N-k)+1 = 2*N by omega)
  push_cast only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcent
  rw [hL, ← hh] at hcent
  have h2 : (2:ZMod p) = 0 := by linear_combination hcent
  have hpd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hpd |>.resolve_left hp.ne_one)

private theorem parity_count {n k N : ℕ} (hn : 0 < n) (hk : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : (N/2-k/2)%2 = N%2 := by
  have hpre (a : ℕ) : ∑ i ∈ range a, i%2 = a/2 := by
    induction a with
    | zero => simp
    | succ a ih => rw [sum_range_succ, ih]; omega
  have hc : ∑ i ∈ Ico k N, i%2 = N/2-k/2 := by
    have hh := sum_range_add (fun i : ℕ => i%2) k (N-k)
    rw [Nat.add_sub_of_le hk, hpre, hpre] at hh
    rw [sum_Ico_eq_sum_range]
    change N/2 = k/2 + ∑ x ∈ range (N-k), (k+x)%2 at hh
    change (∑ x ∈ range (N-k), (k+x)%2) = N/2-k/2
    omega
  have hh := linear_sum Nat.prime_two hn (show 2-1 ∣ n-1 by simp) hs
  have hcast := congrArg (fun x : ℕ => (x : ZMod 2)) hc
  push_cast at hh hcast
  simp only [ZMod.natCast_mod] at hcast
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp (hcast.symm.trans hh)

private theorem reflection_dvd {n k N : ℕ} (hn : Odd n) (hk : k < N) :
    k + N - 1 ∣ 2 * ∑ i ∈ Ico k N, i^n := by
  rw [sum_Ico_eq_sum_range, two_mul]
  nth_rw 2 [← sum_range_reflect (fun i : ℕ => (k+i)^n) (N-k)]
  rw [← sum_add_distrib]
  apply Finset.dvd_sum
  intro i hi
  have hir := mem_range.mp hi
  have he : (k + i) + (k + (N - k - 1 - i)) = k + N - 1 := by omega
  rw [← he]
  exact hn.nat_add_dvd_pow_add_pow _ _

private theorem dvd_small_power {d a b n : ℕ} (ha : a = d + b) (hd : d ∣ a^n) :
    d ∣ b^n := by
  have he : (a : ZMod d) = (b : ZMod d) := by rw [ha]; push_cast; simp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_pow, ← he, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

/-- Reflection against an odd center offset rules out every length
congruent to one modulo four at an odd exponent. -/
theorem length_ne_one_mod_four {n k N : ℕ} (hn : Odd n) (hk : 1 ≤ k)
    (hkN : k < N) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (N-k)%4 ≠ 1 := by
  intro hr
  let d := (N-k+1)/2
  let c := N-d
  have hcd : c+d = N := by dsimp [c,d]; omega
  have htwo : k+N-1 = 2*c := by dsimp [c,d]; omega
  have hdodd : d%2 = 1 := by dsimp [d]; omega
  have hd := reflection_dvd hn hkN
  rw [htwo,hs] at hd
  have hc := dvd_small_power hcd.symm (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)
  have hcodd : c%2 = 1 := by
    by_contra! h
    have hc2 : 2 ∣ c := Nat.dvd_of_mod_eq_zero (by omega)
    exact (by omega : ¬ 2 ∣ d) (Nat.prime_two.dvd_of_dvd_pow (hc2.trans hc))
  have hNe : N%2 = 0 := by omega
  have hp := parity_count hn.pos hkN.le hs
  omega

private theorem cast_eq_one_if_primes {a : ℕ} (ha : a ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → (p:ZMod 3) = 1) : (a:ZMod 3) = 1 := by
  induction a using Nat.recOnMul with
  | zero => contradiction
  | one => rfl
  | prime p hp => exact h p hp (dvd_refl _)
  | mul a b iha ihb =>
    rw [Nat.cast_mul, iha (left_ne_zero_of_mul ha), ihb (right_ne_zero_of_mul ha), one_mul]
    · exact fun p hp hd => h p hp (hd.trans (dvd_mul_left b a))
    · exact fun p hp hd => h p hp (hd.trans (dvd_mul_right a b))

/-- If the suffix length is divisible by six, one more than that length
must have a prime divisor congruent to two modulo three. -/
theorem factor_obstruction {n k N : ℕ} (hn : Odd n) (hk : 1 ≤ k)
    (hkN : k < N) (hL : (N-k)%6 = 0) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N-k+1 ∧ p%3 = 2 := by
  let d := N-k+1
  let S := k+N-1
  have hd3 : d%3 = 1 := by dsimp [d]; omega
  have hdC : (d:ZMod 3) = 1 := by rw [← ZMod.natCast_mod d 3, hd3]; rfl
  have hLC : ((N-k:ℕ):ZMod 3) = 0 := by
    rw [← ZMod.natCast_mod (N-k) 3, show (N-k)%3 = 0 by omega, Nat.cast_zero]
  have hev : 3-1 ∣ n-1 := by obtain ⟨a, ha⟩ := hn; exact ⟨a, by omega⟩
  have hlin := linear_pair Nat.prime_three hn.pos hev hkN hs
  rw [hLC, zero_mul] at hlin
  have hNC : (N:ZMod 3) = 0 := (mul_eq_zero.mp hlin).resolve_left (by decide)
  have hsum : S+d = 2*N := by dsimp [S,d]; omega
  have hcast := congrArg (fun x : ℕ => (x:ZMod 3)) hsum
  push_cast at hcast
  rw [hNC, hdC, mul_zero] at hcast
  have hdiv := reflection_dvd hn hkN
  rw [hs] at hdiv
  have hS2 : ¬ 2 ∣ S := by dsimp [S]; omega
  have hc : S.Coprime 2 := ((Nat.prime_two.coprime_iff_not_dvd).mpr hS2).symm
  have hSN : S ∣ N^n := hc.dvd_of_dvd_mul_left hdiv
  have hsd := dvd_small_power hsum.symm (show S ∣ (2*N)^n by
    rw [mul_pow]; exact dvd_mul_of_dvd_right hSN _)
  by_contra! h
  have hSC : (S:ZMod 3) = 1 := by
    apply cast_eq_one_if_primes (by dsimp [S]; omega)
    intro p hp hpS
    have hpd := hp.dvd_of_dvd_pow (hpS.trans hsd)
    have hnot0 : p%3 ≠ 0 := by
      intro hz
      have hdd : 3 ∣ d := (Nat.dvd_of_mod_eq_zero hz).trans hpd
      have hh := Nat.mod_eq_zero_of_dvd hdd
      omega
    have h1 : p%3 = 1 := by have := h p hp hpd; omega
    rw [← ZMod.natCast_mod p 3, h1]; rfl
  rw [hSC] at hcast
  contradiction

private theorem three_linear {n : ℕ} (hn : Odd n) : 3-1 ∣ n-1 := by
  obtain ⟨a, ha⟩ := hn
  exact ⟨a, by omega⟩

/-- No odd-exponent witness has a length between four and seven. -/
theorem no_four_to_seven {n k N : ℕ} (hn : Odd n) (hk : 1 ≤ k) (hkN : k < N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : ¬ (4 ≤ N-k ∧ N-k ≤ 7) := by
  intro hl
  have h3 := length_ne_one Nat.prime_three (by decide) hn.pos (three_linear hn) hkN hs
  have h4 := length_ne_one_mod_four hn hk hkN hs
  have h6 : N-k ≠ 6 := by
    intro he
    obtain ⟨p,hp,hd,hmod⟩ := factor_obstruction hn hk hkN (by rw [he]) hs
    rw [he] at hd
    have hp7 : Nat.Prime (6+1) := by decide
    have hp' := ((Nat.dvd_prime hp7).mp hd).resolve_left hp.ne_one
    rw [hp'] at hmod
    contradiction
  omega

/-- At odd endpoints, no odd-exponent witness has a length from four to ten. -/
theorem no_four_to_ten_of_odd_endpoint {n k N : ℕ} (hn : Odd n) (ho : Odd N)
    (hk : 1 ≤ k) (hkN : k < N) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    ¬ (4 ≤ N-k ∧ N-k ≤ 10) := by
  intro hl
  have hshort := no_four_to_seven hn hk hkN hs
  have h3 := length_ne_one Nat.prime_three (by decide) hn.pos (three_linear hn) hkN hs
  have h4 := length_ne_one_mod_four hn hk hkN hs
  have hp := parity_count hn.pos hkN.le hs
  obtain ⟨t,ht⟩ := ho
  omega

-- Credit for the merged prime-divisibility reduction: @ArtemCherbaev.
private def AdmissibleOddLength (n k N : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 2 → p-1 ∣ n-1 → (N-k)%p ≠ 1) ∧
  (N-k)%4 ≠ 1 ∧
  ((N-k)%6 = 0 → ∃ p : ℕ, p.Prime ∧ p ∣ N-k+1 ∧ p%3=2) ∧
  ¬ (4 ≤ N-k ∧ N-k ≤ 7) ∧
  (Odd N → ¬ (4 ≤ N-k ∧ N-k ≤ 10))

private def OddLengthRules : Prop :=
  ∀ n k N : ℕ, Odd n → 1 ≤ k → k < N → (∑ i ∈ Ico k N, i^n) = N^n →
    AdmissibleOddLength n k N

/-- Congruence and reflection restrictions on odd-exponent lengths. -/
def H1 : Prop := OddLengthRules

theorem odd_length_test : H1 := by
  intro n k N hn hk hkN hs
  exact ⟨fun _ hp h2 hd => length_ne_one hp h2 hn.pos hd hkN hs,
    length_ne_one_mod_four hn hk hkN hs, fun h => factor_obstruction hn hk hkN h hs,
    no_four_to_seven hn hk hkN hs, fun ho => no_four_to_ten_of_odd_endpoint hn ho hk hkN hs⟩

/-- Remaining witness search subject to the proven length restrictions. -/
def H2 : Prop :=
  OddLengthRules →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (Odd n → AdmissibleOddLength n k N)

theorem main : H1 → H2 → OMA.R_OeisA230718_conjecture_R1.H1 := by
  intro htest hsearch
  obtain ⟨n,N,k,hn,hN,hk,hp,he,_⟩ := hsearch htest
  refine ⟨n,N,k,hn,hN,hk,hp,?_⟩
  intro p hmem
  obtain ⟨hp',_,hN0⟩ := Nat.mem_primeFactors.mp hmem
  rw [he]
  apply (hp'.pow_dvd_iff_le_factorization (pow_ne_zero _ hN0)).mpr
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- With the parent prefix bound, already proved separately, the restriction
does not discard any possible solution. -/
theorem restricted_witness_iff (hprefix : OMA.R_OeisA230718_conjecture_R1.H2) :
    H2 ↔ OMA.R_OeisA230718_conjecture_R1.H1 := by
  refine ⟨main odd_length_test, ?_⟩
  rintro ⟨n,N,k,hn,hN,hk,hpair,hd⟩ htest
  let S := ∑ i ∈ Ico k N, i^n
  have ⟨hlo,hhi⟩ := mem_Icc.mp hk
  have hpos : 0 < S := lt_of_lt_of_le (pow_pos (by omega : 0 < k) n)
    (single_le_sum (fun i _ => Nat.zero_le (i^n)) (mem_Ico.mpr ⟨le_rfl, by omega⟩))
  have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
  have hpre : S ≤ ∑ i ∈ range N, i^n := by
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun i _ _ => Nat.zero_le (i^n))
  have hslt := hpre.trans_lt (hprefix n N hn hN hbound hpair)
  have hdiv : N^n ∣ S := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero n (by omega)) hpos.ne').mp
    intro p hp
    by_cases hpd : p ∣ N
    · have h := hd p (Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩)
      simpa [Nat.factorization_pow,S] using (hp.pow_dvd_iff_le_factorization hpos.ne').mp h
    · simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpd]
  obtain ⟨q,hq⟩ := hdiv
  have hq1 : q = 1 := by
    by_contra hq1
    have hq0 : q ≠ 0 := by intro hh; simp [hh] at hq; omega
    have hh := Nat.mul_le_mul_left (N^n) (show 2 ≤ q by omega)
    rw [Nat.mul_comm (N^n) 2] at hh
    omega
  have he : S = N^n := by simpa [hq1] using hq
  exact ⟨n,N,k,hn,hN,hk,hpair,he,fun ho => htest n k N ho hlo (by omega) he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R6
