import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! At an even exponent n, modulo 2^(2 + v₂(n)) the suffix sum counts
its odd bases. Together with the two- and three-term exclusions, this
gives a lower bound for the suffix length that grows with v₂(n). -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R4

open Finset

private theorem lt_pow_two_gap (n : ℕ) (hn : 5 ≤ n) : n < 2^(n-2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-2 = (n-2)+1 by omega, pow_succ]
    omega

private theorem val_bound {n : ℕ} (hn : 5 ≤ n) : padicValNat 2 n < n-2 := by
  by_contra! h
  have hd : 2^(n-2) ∣ n := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mpr h
  exact (not_le_of_gt (lt_pow_two_gap n hn)) (Nat.le_of_dvd (by omega) hd)

private theorem mod_power_bound {n : ℕ} (hn : 4 ≤ n) : padicValNat 2 n + 2 ≤ n := by
  by_cases h : n = 4
  · subst n
    rw [show (4:ℕ) = 2^2 by decide, padicValNat.pow, padicValNat_self]
    decide
  · have := val_bound (show 5 ≤ n by omega)
    omega

private theorem val_ne_zero {n : ℕ} (hn : 0 < n) (he : Even n) : 1 ≤ padicValNat 2 n := by
  apply (padicValNat_dvd_iff_le hn.ne').mp
  simpa using he.two_dvd

private theorem pow_dyadic (x : ℕ) {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    x^n ≡ x % 2 [MOD 2^(padicValNat 2 n+2)] := by
  let M := 2^(padicValNat 2 n+2)
  change x^n ≡ x%2 [MOD M]
  rcases Nat.mod_two_eq_zero_or_one x with hz | ho
  · rw [hz, Nat.modEq_zero_iff_dvd]
    exact (pow_dvd_pow 2 (mod_power_bound hn)).trans
      (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero hz) n)
  · rw [ho]
    by_cases h1 : x ≤ 1
    · have hxe : x = 1 := by omega
      simp [hxe, Nat.ModEq]
    have hx : ¬ 2 ∣ x := by intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
    have hxp : 1 < x^n := by
      simpa using Nat.pow_lt_pow_left (by omega : 1 < x) (by omega : n ≠ 0)
    have hdiv : M ∣ x^n-1 := (padicValNat_dvd_iff_le (by omega : x^n-1 ≠ 0)).mpr
      (padicValNat.pow_two_sub_one_ge (by omega) hx (by omega) he)
    exact ((Nat.modEq_iff_dvd' hxp.le).mpr hdiv).symm

private theorem count_odds (N : ℕ) : ∑ i ∈ range N, i%2 = N/2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; omega

/-- The number of odd bases in the suffix obeys a congruence whose
modulus grows with the 2-adic valuation of the exponent. -/
theorem length_congruence {n k N : ℕ} (hn : 4 ≤ n) (he : Even n) (hk : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    N/2-k/2 ≡ N%2 [MOD 2^(padicValNat 2 n+2)] := by
  let M := 2^(padicValNat 2 n+2)
  have hc : ∑ i ∈ Ico k N, i%2 = N/2-k/2 := by
    have h := Finset.sum_range_add (fun i : ℕ => i%2) k (N-k)
    rw [Nat.add_sub_of_le hk, count_odds, count_odds] at h
    rw [sum_Ico_eq_sum_range]
    change N/2 = k/2 + ∑ x ∈ range (N-k), (k+x)%2 at h
    change (∑ x ∈ range (N-k), (k+x)%2) = N/2-k/2
    omega
  have hsum : (∑ i ∈ Ico k N, i^n) ≡ (∑ i ∈ Ico k N, i%2) [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    push_cast
    apply sum_congr rfl
    intro i _
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ M).mpr (pow_dyadic i hn he)
  rw [hs, hc] at hsum
  exact hsum.symm.trans (pow_dyadic N hn he)

private theorem zmod_three_pow {n : ℕ} (hn : 0 < n) (he : Even n) (x : ZMod 3) :
    x^n = x^2 := by
  obtain ⟨q,hq⟩ := he
  have hq0 : q ≠ 0 := by omega
  rw [show n = 2*q by omega, pow_mul]
  fin_cases x
  · change ((0:ZMod 3)^2)^q = (0:ZMod 3)^2
    simp [zero_pow hq0]
  · change ((1:ZMod 3)^2)^q = (1:ZMod 3)^2
    simp
  · change ((2:ZMod 3)^2)^q = (2:ZMod 3)^2
    rw [show (2:ZMod 3)^2 = 1 by decide, one_pow]

private theorem no_three {n k : ℕ} (hn : 0 < n) (he : Even n)
    (hs : k^n+(k+1)^n+(k+2)^n = (k+3)^n) : False := by
  have h := congrArg (fun x : ℕ => (x : ZMod 3)) hs
  push_cast at h
  simp only [zmod_three_pow hn he] at h
  generalize (k : ZMod 3) = x at h
  fin_cases x <;> contradiction

private theorem no_two_even {n N : ℕ} (hn : 4 ≤ n) (he : Even n) (hN : 3 ≤ N)
    (hbound : N ≤ 3*n) (hs : (N-2)^n+(N-1)^n = N^n) : False := by
  by_cases h4 : n = 4
  · subst n
    have h12 : N ≤ 12 := by omega
    interval_cases N <;> norm_num at hs
  have hn5 : 5 ≤ n := by omega
  let M := 2^(padicValNat 2 n+2)
  have hm8 : 8 ≤ M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 3 ≤ padicValNat 2 n+2 by have := val_ne_zero (show 0 < n by omega) he; omega)
  have hS : ∑ i ∈ Ico (N-2) N, i^n = N^n := by
    rw [sum_Ico_eq_sum_range, show N-(N-2) = 2 by omega,
      show (2:ℕ) = 1+1 by decide, sum_range_succ, sum_range_one, add_zero,
      show N-2+1 = N-1 by omega]
    exact hs
  have hc := length_congruence hn he (by omega : N-2 ≤ N) hS
  have hc' : (1:ℕ) ≡ N%2 [MOD M] := by
    simpa only [show N/2-(N-2)/2 = 1 by omega] using hc
  have ho : N%2 = 1 := (hc'.eq_of_lt_of_lt (by omega) (by omega)).symm
  have htwo : 2 ∣ N-(N-2) := by rw [show N-(N-2) = 2 by omega]
  have hx : ¬ 2 ∣ N := by intro h; have := Nat.mod_eq_zero_of_dvd h; omega
  have hv := padicValNat.pow_two_sub_pow (show N-2 < N by omega) htwo hx
    (by omega : n ≠ 0) he
  have hd : N^n-(N-2)^n = (N-1)^n := by omega
  have hp : N + (N-2) = 2*(N-1) := by omega
  rw [hd, hp, show N-(N-2) = 2 by omega,
    padicValNat.mul (by decide : (2:ℕ) ≠ 0) (by omega : N-1 ≠ 0),
    padicValNat.pow (N-1) n] at hv
  have hval2 : padicValNat 2 2 = 1 := padicValNat_self
  rw [hval2] at hv
  have hV : 1 ≤ padicValNat 2 (N-1) := by
    apply (padicValNat_dvd_iff_le (by omega : N-1 ≠ 0)).mp
    simpa using (Nat.dvd_of_mod_eq_zero (by omega : (N-1)%2 = 0))
  have hlt := val_bound hn5
  have hh : n-1 ≤ (n-1)*padicValNat 2 (N-1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left (n-1) hV
  nlinarith only [hv, hlt, hh, show n-1+1 = n by omega, show n-2+2 = n by omega]


/-- The excluded lengths two and three and the dyadic congruence force
at least `2^(3 + v₂(n)) - 1` terms, or three more at an odd endpoint. -/
theorem even_length_bound {n k N : ℕ} (hn : 4 ≤ n) (he : Even n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N-2)) (hpair : (N-1)^n + (N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    2 * 2^(padicValNat 2 n+2) - 1 + 3*(N%2) ≤ N-k := by
  have ⟨hl,hh⟩ := mem_Icc.mp hk
  have h4 : 4 ≤ N-k := by
    by_contra! h
    have hu : N-k = 2 ∨ N-k = 3 := by omega
    rw [sum_Ico_eq_sum_range] at hs
    rcases hu with hu | hu
    · have hbn := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
      apply no_two_even hn he hN hbn
      rw [hu, show (2:ℕ) = 1+1 by decide, sum_range_succ, sum_range_one, add_zero,
        show k+1 = N-1 by omega, show k = N-2 by omega] at hs
      exact hs
    · apply no_three (by omega : 0 < n) he (k := k)
      rw [hu, show (3:ℕ) = 2+1 by decide, sum_range_succ, show (2:ℕ) = 1+1 by decide,
        sum_range_succ, sum_range_one, add_zero] at hs
      rwa [show k+3 = N by omega]
  let M := 2^(padicValNat 2 n+2)
  let c := N/2-k/2
  have hM : 8 ≤ M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 3 ≤ padicValNat 2 n+2 by have := val_ne_zero (show 0 < n by omega) he; omega)
  have hc : c ≡ N%2 [MOD M] := length_congruence hn he (by omega) hs
  have hmod : c%M = N%2 := by
    change c%M = (N%2)%M at hc
    rwa [Nat.mod_eq_of_lt (by omega : N%2 < M)] at hc
  have hC : 2 ≤ c := by dsimp [c]; omega
  have hcM : c ≥ M+N%2 := by
    have hq : 1 ≤ c/M := by
      by_cases hz : c/M = 0
      · have hf := Nat.mod_add_div c M
        simp only [hz,mul_zero,add_zero,hmod] at hf
        omega
      · exact Nat.pos_of_ne_zero hz
    have hf := Nat.mod_add_div c M
    have hh := Nat.mul_le_mul_left M hq
    rw [hmod] at hf
    omega
  change 2*M-1+3*(N%2) ≤ N-k
  dsimp only [c] at hcM
  omega

/-- The two last powers give a stronger endpoint bound when the exponent
is even: apply the linear power-drop estimate to each half power and square. -/
theorem even_endpoint_bound {n N : ℕ} (hn : 0 < n) (he : Even n) (hN : 0 < N)
    (hpair : (N-1)^n + (N-2)^n ≤ N^n) : 3*N < 8*n := by
  obtain ⟨m, hm⟩ := he
  have hmpos : 0 < m := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r+1 := ⟨m-1, by omega⟩
  have hn' : n = (r+1)*2 := by omega
  rw [hn', pow_mul, pow_mul, pow_mul] at hpair
  by_contra! h
  have h₁ := OMA.R_OeisA230718_conjecture_R1.power_drop N 1 r
  have h₂ := OMA.R_OeisA230718_conjecture_R1.power_drop N 2 r
  let V := N^(r+1)
  have heq : V = N * N^r := by unfold V; rw [pow_succ']
  have hb₁ := Nat.mul_le_mul_right (N^r) (show 16*(r+1) ≤ 3*N by omega)
  have hb₂ := Nat.mul_le_mul_right (N^r) (show 32*(r+1) ≤ 6*N by omega)
  have hc₁ : 13*V ≤ 16*(N-1)^(r+1) := by
    change V ≤ (N-1)^(r+1) + (r+1)*1*N^r at h₁
    nlinarith only [h₁, hb₁, heq]
  have hc₂ : 10*V ≤ 16*(N-2)^(r+1) := by
    change V ≤ (N-2)^(r+1) + (r+1)*2*N^r at h₂
    nlinarith only [h₂, hb₂, heq]
  have hsq₁ := Nat.pow_le_pow_left hc₁ 2
  have hsq₂ := Nat.pow_le_pow_left hc₂ 2
  have hV : 0 < V^2 := pow_pos (pow_pos hN _) _
  change ((N-1)^(r+1))^2 + ((N-2)^(r+1))^2 ≤ V^2 at hpair
  nlinarith only [hsq₁, hsq₂, hpair, hV]

/-- Even exponents that are powers of two or three times a power of two
cannot occur. More precisely, the odd part of the exponent exceeds three. -/
theorem even_exponent_bound {n k N : ℕ} (hn : 4 ≤ n) (he : Even n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N-2)) (hpair : (N-1)^n + (N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : 3*2^(padicValNat 2 n) < n := by
  have hlo := (mem_Icc.mp hk).1
  have hlen := even_length_bound hn he hN hk hpair hs
  have htop := even_endpoint_bound (by omega) he (by omega) hpair
  rw [pow_add] at hlen
  norm_num only [show (2:ℕ)^2 = 4 by decide] at hlen
  omega

-- Credit for the merged endpoint bound and divisibility reduction: @ArtemCherbaev.
private def EvenObstruction : Prop :=
  ∀ n k N : ℕ, 4 ≤ n → Even n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n + (N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    (N/2-k/2 ≡ N%2 [MOD 2^(padicValNat 2 n+2)]) ∧
    2 * 2^(padicValNat 2 n+2) - 1 + 3*(N%2) ≤ N-k ∧ 3*2^(padicValNat 2 n) < n

/-- The even-exponent length restriction. -/
def H1 : Prop := EvenObstruction

theorem even_test : H1 := by
  intro n k N hn he hN hk hp hs
  have hh := (mem_Icc.mp hk).2
  exact ⟨length_congruence hn he (by omega) hs, even_length_bound hn he hN hk hp hs,
    even_exponent_bound hn he hN hk hp hs⟩

/-- The witness search after imposing the congruence and length bound for
every even exponent. Odd exponents are left unchanged. -/
def H2 : Prop :=
  EvenObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (Even n → (N/2-k/2 ≡ N%2 [MOD 2^(padicValNat 2 n+2)]) ∧
      2 * 2^(padicValNat 2 n+2) - 1 + 3*(N%2) ≤ N-k ∧ 3*2^(padicValNat 2 n) < n)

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
  refine ⟨main even_test, ?_⟩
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
  exact ⟨n,N,k,hn,hN,hk,hpair,he,fun hev => htest n k N hn hev hN hk hpair he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R4
