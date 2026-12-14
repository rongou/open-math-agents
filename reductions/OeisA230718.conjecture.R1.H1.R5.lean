import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! A four-term endpoint bound when the exponent is divisible by 20.
Combined with the dyadic length test, this excludes the entire even
exponent family with odd part five, without waiting for another reduction. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R5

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

private theorem four_or_more {n k N : ℕ} (hn : 4 ≤ n) (he : Even n) (hd : 20 ∣ n)
    (hk : k ∈ Icc 1 (N-2)) (hs : (∑ i ∈ Ico k N, i^n) = N^n) : k+4 ≤ N := by
  have ⟨hl,hh⟩ := mem_Icc.mp hk
  by_contra! h
  have hu : N-k = 2 ∨ N-k = 3 := by omega
  rw [sum_Ico_eq_sum_range] at hs
  rcases hu with hu | hu
  · rw [hu, show (2:ℕ) = 1+1 by decide, sum_range_succ, sum_range_one, add_zero,
      show k+1 = N-1 by omega] at hs
    have hdn : 4 ∣ n := (by decide : 4 ∣ 20).trans hd
    obtain ⟨a, ha⟩ := hdn
    rw [ha, Nat.mul_comm 4 a, pow_mul, pow_mul, pow_mul] at hs
    exact fermatLastTheoremFour _ _ _ (pow_ne_zero _ (by omega))
      (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)) hs
  · apply no_three (by omega : 0 < n) he (k := k)
    rw [hu, show (3:ℕ) = 2+1 by decide, sum_range_succ, show (2:ℕ) = 1+1 by decide,
      sum_range_succ, sum_range_one, add_zero] at hs
    rwa [show k+3 = N by omega]

private theorem endpoint_lower {n k N : ℕ} (hn : 4 ≤ n) (he : Even n)
    (hk : k+4 ≤ N) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    8*2^(padicValNat 2 n) ≤ N := by
  let M := 2^(padicValNat 2 n+2)
  have hM : 8 ≤ M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 3 ≤ padicValNat 2 n+2 by have := val_ne_zero (show 0 < n by omega) he; omega)
  have hc : N/2-k/2 ≡ N%2 [MOD M] := length_congruence hn he (by omega) hs
  have hb : 2*M ≤ N := by
    by_contra! hf
    have heq := hc.eq_of_lt_of_lt (by omega : N/2-k/2 < M) (by omega : N%2 < M)
    omega
  dsimp only [M] at hb
  rw [pow_add] at hb
  norm_num only [show (2:ℕ)^2 = 4 by decide] at hb
  omega

/-- If the last four powers fit, an exponent divisible by 20 forces the
endpoint below eight fifths of the exponent. -/
theorem four_term_endpoint_bound {n N : ℕ} (hn : 0 < n) (hd : 20 ∣ n) (hN : 0 < N)
    (hs : (N-1)^n+(N-2)^n+(N-3)^n+(N-4)^n ≤ N^n) : 5*N < 8*n := by
  obtain ⟨m,hm⟩ := hd
  have hmpos : 0 < m := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r+1 := ⟨m-1, by omega⟩
  have hn' : n = (r+1)*20 := by omega
  by_contra! h
  have hrN : 32*(r+1) ≤ N := by omega
  let V := N^(r+1)
  have heq : V = N * N^r := by unfold V; rw [pow_succ']
  have hb (d : ℕ) (hd : d ≤ 4) : (32-d)*V ≤ 32*(N-d)^(r+1) := by
    have hc := OMA.R_OeisA230718_conjecture_R1.power_drop N d r
    change V ≤ (N-d)^(r+1) + (r+1)*d*N^r at hc
    have hw := Nat.mul_le_mul_right (d*N^r) hrN
    have hsub : 32-d+d = 32 := by omega
    nlinarith only [hc, hw, heq, hsub, congrArg (· * V) hsub,
      congrArg (d * ·) heq]
  have h₁ := Nat.pow_le_pow_left (hb 1 (by decide)) 20
  have h₂ := Nat.pow_le_pow_left (hb 2 (by decide)) 20
  have h₃ := Nat.pow_le_pow_left (hb 3 (by decide)) 20
  have h₄ := Nat.pow_le_pow_left (hb 4 (by decide)) 20
  simp only [mul_pow] at h₁ h₂ h₃ h₄
  norm_num only [Nat.reduceSub, Nat.reducePow] at h₁ h₂ h₃ h₄
  simp only [hn', pow_mul] at hs
  change ((N-1)^(r+1))^20 + ((N-2)^(r+1))^20 + ((N-3)^(r+1))^20 +
    ((N-4)^(r+1))^20 ≤ V^20 at hs
  have hV : 0 < V^20 := pow_pos (pow_pos hN _) _
  omega

private theorem four_terms_fit {n k N : ℕ} (hk : k+4 ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (N-1)^n+(N-2)^n+(N-3)^n+(N-4)^n ≤ N^n := by
  have hsub : Ico (N-4) N ⊆ Ico k N := by
    intro x hx
    have hx' := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨by omega,hx'.2⟩
  have hle : (∑ i ∈ Ico (N-4) N, i^n) ≤ ∑ i ∈ Ico k N, i^n :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [hs, sum_Ico_eq_sum_range, show N-(N-4) = 4 by omega, show (4:ℕ) = 3+1 by decide,
    sum_range_succ, show (3:ℕ) = 2+1 by decide, sum_range_succ, show (2:ℕ) = 1+1 by decide,
    sum_range_succ, sum_range_one, add_zero, show N-4+3 = N-1 by omega,
    show N-4+2 = N-2 by omega, show N-4+1 = N-3 by omega] at hle
  have he : (1+1+1+1 : ℕ) = 4 := by decide
  rw [he] at hle
  omega

private theorem no_ten_small :
    ∀ (N k : Fin 31), 3 ≤ N.val → 1 ≤ k.val → k.val + 2 ≤ N.val →
      (∑ i ∈ Ico k.val N.val, i^10) ≠ N.val^10 := by
  decide +kernel

/-- At each positive exponent divisible by 20, a solution requires an odd
part strictly greater than five. -/
theorem odd_part_gt_five_of_twenty_dvd {n k N : ℕ} (hn : 4 ≤ n) (he : Even n)
    (hd : 20 ∣ n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N-2))
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    5*2^(padicValNat 2 n) < n := by
  have h4 := four_or_more hn he hd hk hs
  have hbot := endpoint_lower hn he h4 hs
  have htop := four_term_endpoint_bound (by omega) hd (by omega) (four_terms_fit h4 hs)
  omega

/-- No even exponent of the form five times a power of two is possible. -/
theorem no_odd_part_five {n k N : ℕ} (hn : 4 ≤ n) (he : Even n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N-2)) (hpair : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : n ≠ 5*2^(padicValNat 2 n) := by
  intro h
  have hv := val_ne_zero (show 0 < n by omega) he
  by_cases hv1 : padicValNat 2 n = 1
  · have hn10 : n = 10 := by simpa [hv1] using h
    subst n
    have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by decide) (by omega) hpair
    have ⟨hlo,hhi⟩ := mem_Icc.mp hk
    have hk2 : k+2 ≤ N := by omega
    exact no_ten_small ⟨N,by omega⟩ ⟨k,by omega⟩ hN hlo hk2 hs
  · have hd : 20 ∣ n := by
      conv_rhs => rw [h]
      change 5 * 2^2 ∣ 5 * 2^(padicValNat 2 n)
      exact Nat.mul_dvd_mul_left 5 (pow_dvd_pow 2 (by omega))
    exact (ne_of_gt (odd_part_gt_five_of_twenty_dvd hn he hd hN hk hs)) h

-- Credit for the merged endpoint bound and divisibility reduction: @ArtemCherbaev.
private def OddPartFiveObstruction : Prop :=
  ∀ n k N : ℕ, 4 ≤ n → Even n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n + (N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    n ≠ 5*2^(padicValNat 2 n) ∧ (20 ∣ n → 5*N < 8*n)

/-- The four-term endpoint bound and the obstruction for odd part five. -/
def H1 : Prop := OddPartFiveObstruction

theorem five_test : H1 := by
  intro n k N hn he hN hk hp hs
  refine ⟨no_odd_part_five hn he hN hk hp hs, fun hd => ?_⟩
  exact four_term_endpoint_bound (by omega) hd (by omega)
    (four_terms_fit (four_or_more hn he hd hk hs) hs)

/-- Remaining witness search after the even-exponent restrictions. -/
def H2 : Prop :=
  OddPartFiveObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (Even n → n ≠ 5*2^(padicValNat 2 n) ∧ (20 ∣ n → 5*N < 8*n))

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
  refine ⟨main five_test, ?_⟩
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

end OMA.R_OeisA230718_conjecture_R1_H1_R5
