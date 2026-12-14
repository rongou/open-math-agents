import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! Pairing reflected bases at odd exponents forces a divisor coming from
the common pair sum. For two or three summands, this divisor can only be a
power of 3 or 2 respectively, and valuation bounds rule both cases out. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R3

open Finset

/-- Twice a sum of consecutive odd powers is divisible by the sum of its endpoints. -/
theorem reflection_dvd {n k N : ℕ} (hn : Odd n) (hk : k < N) :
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

/-- An odd prime dividing the reflected pair sum must divide both the
endpoint and one more than the number of summands. -/
theorem reflected_prime_dvd {p n k N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : Odd n) (hk : k < N) (hs : p ∣ k+N-1)
    (he : (∑ i ∈ Ico k N, i^n) = N^n) :
    p ∣ N ∧ p ∣ N-k+1 := by
  have hd := dvd_trans hs (reflection_dvd hn hk)
  rw [he] at hd
  have hN : p ∣ N := hp.dvd_of_dvd_pow
    ((hp.dvd_mul.mp hd).resolve_left (fun h => hp2 ((Nat.dvd_prime Nat.prime_two).mp h
      |>.resolve_left hp.ne_one)))
  refine ⟨hN, ?_⟩
  have ht := Nat.dvd_sub (dvd_trans hN (dvd_mul_left N 2)) hs
  rwa [show 2*N-(k+N-1) = N-k+1 by omega] at ht

private theorem dvd_small_power {d a b n : ℕ} (ha : a = d + b) (hd : d ∣ a^n) :
    d ∣ b^n := by
  have he : (a : ZMod d) = (b : ZMod d) := by
    rw [ha]
    push_cast
    simp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_pow, ← he, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

private theorem pow3_large (n : ℕ) (hn : 5 ≤ n) : 6*n^2 < 3^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    have h' : (n + 1)^2 < 3*n^2 := by
      have hh := Nat.mul_le_mul_left n (show 2 ≤ n by omega)
      nlinarith only [hh, hn]
    change 6*(n+1)^2 < 3^n*3
    omega

private theorem pow2_large (s : ℕ) (hs : 4 ≤ s) : 3*(s+1) < 2^s+2 := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ]
    omega

private theorem no_two {n N : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hN : 3 ≤ N)
    (hbound : N ≤ 3*n) (he : (N-2)^n + (N-1)^n = N^n) : False := by
  have hsum : (N-2)+(N-1) = 2*N-3 := by omega
  have hd := ho.nat_add_dvd_pow_add_pow (x := N-2) (y := N-1)
  rw [hsum, he] at hd
  have hd' : 2*N-3 ∣ 3^n := dvd_small_power (by omega : 2*N = (2*N-3)+3)
    (by rw [mul_pow]; exact dvd_mul_of_dvd_right hd _)
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd'
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs; omega
  have h3S : 3 ∣ (N-2)+(N-1) := by
    rw [hsum,hs]
    exact dvd_trans (by simp : 3 ∣ 3^1) (pow_dvd_pow 3 (by omega))
  have h3N : 3 ∣ N := by
    have hh : 3 ∣ 2*N-3+3 := dvd_add ((hsum ▸ h3S)) (dvd_refl 3)
    have hEq : 2*N-3+3 = 2*N := by omega
    rw [hEq] at hh
    exact (Nat.prime_three.dvd_mul.mp hh).resolve_left (by decide)
  have hx : ¬ 3 ∣ N-2 := by
    intro h
    have hh := Nat.dvd_sub h3N h
    rw [show N-(N-2)=2 by omega] at hh
    exact (by decide : ¬3 ∣ 2) hh
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hval := padicValNat.pow_add_pow (p := 3) (by decide : Odd 3) h3S hx ho
  rw [he, hsum, ← padicValNat.mul (by omega : 2*N-3 ≠ 0) (by omega : n ≠ 0)] at hval
  have hdn : 3^n ∣ (2*N-3)*n := by
    apply (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by omega) (by omega) : (2*N-3)*n ≠ 0)).mpr
    rw [← hval]
    exact (padicValNat_dvd_iff_le (pow_ne_zero _ (by omega : N ≠ 0))).mp (pow_dvd_pow_of_dvd h3N n)
  have hb : (2*N-3)*n ≤ 6*n^2 := by
    have hh := Nat.mul_le_mul_right n (show 2*N-3 ≤ 6*n by omega)
    exact hh.trans (by ring_nf; rfl)
  have hl := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega) : 0 < (2*N-3)*n) hdn
  exact (not_le_of_gt (pow3_large n hn)) (hl.trans hb)

private theorem emult_two_sum {x y n : ℕ} (hxy : 2 ∣ x+y) (hx : ¬ 2 ∣ x) (hn : Odd n) :
    emultiplicity (2:ℕ) (x^n+y^n) = emultiplicity (2:ℕ) (x+y) := by
  rw [← Int.natCast_emultiplicity 2 (x^n+y^n), ← Int.natCast_emultiplicity 2 (x+y)]
  push_cast
  change emultiplicity (2:ℤ) ((x:ℤ)^n+(y:ℤ)^n) = emultiplicity (2:ℤ) ((x:ℤ)+(y:ℤ))
  have hd : (2:ℤ) ∣ (x:ℤ) - (-(y:ℤ)) := by rw [sub_neg_eq_add]; exact_mod_cast hxy
  have hdx : ¬ (2:ℤ) ∣ (x:ℤ) := by exact_mod_cast hx
  have hdn : ¬ (2:ℤ) ∣ (n:ℤ) := by
    exact_mod_cast (show ¬ (2:ℕ) ∣ n from fun h => Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr h))
  simpa only [Odd.neg_pow hn, sub_neg_eq_add] using
    (emultiplicity_pow_sub_pow_of_prime Int.prime_two hd hdx hdn)

private theorem no_three {n N : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hN : 4 ≤ N)
    (hbound : N ≤ 3*n) (he : (N-3)^n + (N-2)^n + (N-1)^n = N^n) : False := by
  let m := N-2
  have hm : 2 ≤ m := by omega
  have hmN : N = m+2 := by omega
  have hsum : (N-3)+(N-1) = 2*m := by omega
  have hd := ho.nat_add_dvd_pow_add_pow (x := N-3) (y := N-1)
  rw [hsum] at hd
  have hmid : m ∣ m^n := dvd_trans (by simp : m ∣ m^1) (pow_dvd_pow m (by omega))
  have hmdiv : m ∣ N^n := by
    rw [← he, add_right_comm]
    exact dvd_add (dvd_trans (dvd_mul_left m 2) hd) hmid
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (dvd_small_power hmN hmdiv)
  have hspos : 0 < s := by
    by_contra! h
    have he0 : s = 0 := by omega
    simp [he0] at hs
    omega
  have hm2 : 2 ∣ m := by rw [hs]; exact dvd_trans (by simp : 2 ∣ 2^1) (pow_dvd_pow 2 hspos)
  have hNe : 2 ∣ N := by rw [hmN]; exact dvd_add hm2 (dvd_refl 2)
  have hxo : ¬ 2 ∣ N-3 := by
    intro h
    have hh := Nat.dvd_sub hNe h
    rw [show N-(N-3)=3 by omega] at hh
    exact (by decide : ¬2 ∣ 3) hh
  have hval := emult_two_sum (x := N-3) (y := N-1)
    (by rw [hsum]; exact dvd_mul_right 2 m) hxo ho
  rw [hsum,hs,← pow_succ'] at hval
  have hnle : n ≤ s+1 := by
    by_contra! h
    have h0 : 2^(s+2) ∣ N^n := dvd_trans (pow_dvd_pow 2 (by omega)) (pow_dvd_pow_of_dvd hNe n)
    have h1 : 2^(s+2) ∣ m^n := by
      rw [hs, ← pow_mul]
      apply pow_dvd_pow
      have hh := Nat.mul_le_mul_left s (show 3 ≤ n by omega)
      omega
    have hp : 2^(s+2) ∣ (N-3)^n+(N-1)^n := by
      have hh := Nat.dvd_sub h0 h1
      rwa [← he, add_right_comm, Nat.add_sub_cancel] at hh
    have hl := pow_dvd_iff_le_emultiplicity.mp hp
    rw [hval] at hl
    have hh : 2^(s+2) ∣ (2:ℕ)^(s+1) := pow_dvd_iff_le_emultiplicity.mpr hl
    have hh' := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hh
    rw [Nat.factorization_pow_self Nat.prime_two] at hh'
    omega
  have hs4 : 4 ≤ s := by omega
  have hh := pow2_large s hs4
  omega


/-- For odd exponents, the reflected pair sum divides twice the endpoint
power, and neither a two-term nor a three-term solution is possible. -/
theorem odd_exponent_obstruction {n k N : ℕ} (hn : 3 < n) (ho : Odd n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N-2))
    (hpair : (N-1)^n + (N-2)^n ≤ N^n)
    (heq : (∑ i ∈ Ico k N, i^n) = N^n) :
    k+N-1 ∣ 2*N^n ∧ k+4 ≤ N := by
  have ⟨hl, hh⟩ := mem_Icc.mp hk
  have hn5 : 5 ≤ n := by obtain ⟨a, ha⟩ := ho; omega
  have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
  refine ⟨heq ▸ reflection_dvd ho (by omega), ?_⟩
  by_contra! h
  have hkm : N-k = 2 ∨ N-k = 3 := by omega
  rw [sum_Ico_eq_sum_range] at heq
  rcases hkm with hh' | hh'
  · rw [hh'] at heq
    have hk0 : k = N-2 := by omega
    have hk1 : k+1 = N-1 := by omega
    have he : (N-2)^n + (N-1)^n = N^n := by
      rw [show (2:ℕ) = 1+1 by decide, sum_range_succ, sum_range_one, add_zero, hk1, hk0] at heq
      exact heq
    exact no_two hn5 ho hN hbound he
  · rw [hh'] at heq
    have hk0 : k = N-3 := by omega
    have hk1 : k+1 = N-2 := by omega
    have hk2 : k+2 = N-1 := by omega
    have he : (N-3)^n + (N-2)^n + (N-1)^n = N^n := by
      rw [show (3:ℕ) = 2+1 by decide, sum_range_succ, show (2:ℕ) = 1+1 by decide,
        sum_range_succ, sum_range_one, add_zero, hk2, hk1, hk0] at heq
      exact heq
    exact no_three hn5 ho (by omega) hbound he

-- The endpoint bound and the prime-factor formulation are due to @ArtemCherbaev.
private def OddObstruction : Prop :=
  ∀ n k N : ℕ, 3 < n → Odd n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n + (N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    k+N-1 ∣ 2*N^n ∧ k+4 ≤ N

/-- Symmetry and the short-suffix obstruction. -/
def H1 : Prop := OddObstruction

theorem symmetry_test : H1 := fun _ _ _ => odd_exponent_obstruction

/-- The remaining search retains only odd-exponent candidates that pass the
reflection test and have at least four summands. -/
def H2 : Prop :=
  OddObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧
    (∑ i ∈ Ico k N, i^n) = N^n ∧
    (Odd n → k+N-1 ∣ 2*N^n ∧ k+4 ≤ N)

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
  refine ⟨main symmetry_test, ?_⟩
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
  exact ⟨n,N,k,hn,hN,hk,hpair,he,fun ho => htest n k N hn ho hN hk hpair he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R3
