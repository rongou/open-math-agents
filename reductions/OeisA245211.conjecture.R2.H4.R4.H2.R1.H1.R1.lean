import OMAReductions.R_OeisA245211_conjecture_R2_H4_R4_H2_R1
import Mathlib

/-!
For the unique exponent e that is 2 modulo 4, let U be the product of the
other divisor-count factors. At a fixed point, the exact 2-adic order of
U - 1 equals that of e/2 + 1. In particular U cannot be one.

The local weighted-sum calculation is adapted from project PR #231022.
-/

-- Credit: @damred
namespace OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1

open OMA.R_OeisA245211_conjecture_R2_H4_R4 (W_pos master_prod v2_prod_finset card_prod)
open scoped BigOperators

private def pairedSum (p n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (p^2)^i * (p + 2*i*(p+1))

private theorem paired_sum_weighted (p m : ℕ) :
    pairedSum p (m+1) = p * ∑ j ∈ Finset.range (2*m+1), p^j * (j+1) := by
  induction m with
  | zero => simp [pairedSum]
  | succ m ih =>
    have hfirst : p * p^(2*m+1) = (p^2)^(m+1) := by
      rw [mul_comm, ← pow_succ, ← pow_mul]
      congr 1
    have hsecond : p * p^(2*m+2) = (p^2)^(m+1)*p := by
      rw [show 2*m+2 = (2*m+1)+1 by omega, pow_succ, ← mul_assoc, hfirst]
    have hPair : (p^2)^(m+1)*(p + 2*(m+1)*(p+1)) =
        p * (p^(2*m+1)*(2*m+2) + p^(2*m+2)*(2*m+3)) := by
      conv_rhs => rw [mul_add]
      rw [← mul_assoc p (p^(2*m+1)), ← mul_assoc p (p^(2*m+2)), hfirst, hsecond]
      ring
    calc
      pairedSum p (m+1+1) = pairedSum p (m+1) + (p^2)^(m+1) * (p + 2*(m+1)*(p+1)) := by
        exact Finset.sum_range_succ _ _
      _ = p * ∑ j ∈ Finset.range (2*(m+1)+1), p^j * (j+1) := by
        rw [ih, hPair]
        conv_rhs =>
          rw [show 2*(m+1)+1 = ((2*m+1)+1)+1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        rw [show (2*m+1)+1+1 = 2*m+3 by omega, show (2*m+1)+1 = 2*m+2 by omega]
        ring

private theorem paired_sum_double (p n : ℕ) :
    pairedSum p (2*n) = (1 + (p^2)^n) * pairedSum p n +
      2*n*(p+1)*(p^2)^n * ∑ j ∈ Finset.range n, (p^2)^j := by
  rw [show 2*n = n+n by omega, pairedSum, Finset.sum_range_add]
  have hpart :
      (∑ j ∈ Finset.range n, (p^2)^(n+j) * (p + 2*(n+j)*(p+1))) =
        (p^2)^n * pairedSum p n + 2*n*(p+1)*(p^2)^n * ∑ j ∈ Finset.range n, (p^2)^j := by
    calc
      _ = ∑ j ∈ Finset.range n, ((p^2)^n * ((p^2)^j * (p + 2*j*(p+1))) +
          (2*n*(p+1)*(p^2)^n) * (p^2)^j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, pairedSum]
  rw [hpart]
  change pairedSum p n + ((p^2)^n * pairedSum p n + _) = _
  ring

private theorem odd_square_congr {p : ℕ} (hp : Odd p) : p^2 ≡ 1 [MOD 4] := by
  have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp hp
    omega
  rw [Nat.ModEq, pow_two, Nat.mul_mod p p 4]
  rcases hpmod with h | h <;> norm_num [h]

private theorem paired_sum_mod_two {p : ℕ} (hp : Odd p) (n : ℕ) :
    pairedSum p n ≡ p * n [MOD 2] := by
  have hp1 : p ≡ 1 [MOD 2] := by
    simpa [Nat.ModEq] using Nat.odd_iff.mp hp
  induction n with
  | zero => simp [pairedSum, Nat.ModEq]
  | succ n ih =>
    rw [pairedSum, Finset.sum_range_succ, ← pairedSum]
    conv_rhs => rw [Nat.mul_succ]
    apply ih.add
    have hpow : (p^2)^n ≡ 1 [MOD 2] := by simpa using (hp1.pow 2).pow n
    have ht : p + 2*n*(p+1) ≡ p [MOD 2] := by
      rw [show 2*n*(p+1) = 2*(n*(p+1)) by ring, Nat.ModEq]
      omega
    simpa only [one_mul] using hpow.mul ht

private theorem paired_sum_mod_pow {p : ℕ} (hp : Odd p) (k n : ℕ) :
    pairedSum p (2^k*n) ≡ p*(2^k*n) [MOD 2^(k+1)] := by
  induction k with
  | zero => simpa using paired_sum_mod_two hp n
  | succ k ih =>
    let N := 2^k*n
    have hN : 2^k ∣ p*N := by
      refine ⟨p*n, ?_⟩
      dsimp [N]
      ring
    have hdiv : 2^k ∣ pairedSum p N :=
      (ih.dvd_iff (by rw [pow_succ]; exact dvd_mul_right _ _)).mpr hN
    have hm : (2 : ℕ)^(k+2) = 4*2^k := by
      rw [pow_add]
      ring
    have hq : 1 + (p^2)^N ≡ 2 [MOD 4] := by
      simpa using (show (1 : ℕ) ≡ 1 [MOD 4] from .rfl).add
        (by simpa using (odd_square_congr hp).pow N : (p^2)^N ≡ 1 [MOD 4])
    have hmove : (1 + (p^2)^N)*pairedSum p N ≡ 2*pairedSum p N [MOD 2^(k+2)] := by
      obtain ⟨a, ha⟩ := hdiv
      rw [ha, hm]
      simpa only [mul_assoc] using (hq.mul_right' (2^k)).mul_right a
    have herr : 2*N*(p+1)*(p^2)^N * (∑ j ∈ Finset.range N, (p^2)^j) ≡
        0 [MOD 2^(k+2)] := by
      obtain ⟨u, hu⟩ := hp
      apply Nat.modEq_zero_iff_dvd.mpr
      refine ⟨n*(u+1)*(p^2)^N * (∑ j ∈ Finset.range N, (p^2)^j), ?_⟩
      rw [hm, show p+1 = 2*(u+1) by omega]
      change 2*(2^k*n)*(2*(u+1))*(p^2)^N * _ = _
      ring
    have hLift : 2*pairedSum p N ≡ 2*(p*N) [MOD 2^(k+2)] := by
      rw [show (2 : ℕ)^(k+2) = 2*2^(k+1) by rw [show k+2=k+1+1 by omega, pow_succ']]
      exact ih.mul_left' 2
    have hinput : 2^(k+1)*n = 2*N := by dsimp [N]; rw [pow_succ']; ring
    change pairedSum p (2^(k+1)*n) ≡ p*(2^(k+1)*n) [MOD 2^(k+2)]
    rw [hinput, paired_sum_double]
    simpa only [add_zero, mul_left_comm p 2 N] using (hmove.add herr).trans hLift

/-- The valuation of the even-degree weighted sum depends only on the degree. -/
theorem weighted_even_v2 {p : ℕ} (hp : Odd p) (m : ℕ) :
    padicValNat 2 (∑ j ∈ Finset.range (2*m+1), p^j*(j+1)) =
      padicValNat 2 (m+1) := by
  let k := padicValNat 2 (m+1)
  have hk : 2^k ∣ m+1 :=
    (padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mpr le_rfl
  obtain ⟨u, hu⟩ := hk
  let W := ∑ j ∈ Finset.range (2*m+1), p^j*(j+1)
  have hW : W ≠ 0 := (W_pos p (2*m)).ne'
  have he := paired_sum_mod_pow hp k u
  rw [← hu, paired_sum_weighted] at he
  have hcop : ((2 : ℕ)^(k+1)).Coprime p :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr hp.not_two_dvd_nat).pow_left _
  have hmod : W ≡ m+1 [MOD 2^(k+1)] :=
    Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one he
  have hlow : k ≤ padicValNat 2 W :=
    (padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) hW).mp
      ((hmod.dvd_iff (by rw [pow_succ]; exact dvd_mul_right _ _)).mpr
        ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mpr le_rfl))
  have hupper : ¬ k+1 ≤ padicValNat 2 W := by
    intro ht
    have hd := (hmod.dvd_iff dvd_rfl).mp
      ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) hW).mpr ht)
    exact Nat.not_succ_le_self k
      ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mp hd)
  have hle : padicValNat 2 W ≤ k :=
    Nat.le_of_not_gt (fun h => hupper (Nat.succ_le_of_lt h))
  exact le_antisymm hle hlow

/-- The divisor-count factor contributed by the primes other than q. -/
private def cofactor (n q : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.erase q, (n.factorization p + 1)

private theorem tau_split {n q : ℕ} (hn : 0 < n) (hq : q ∈ n.primeFactors) :
    n.divisors.card = (n.factorization q + 1) * cofactor n q := by
  classical
  have hcop : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, a ≠ b →
      (a^n.factorization a).Coprime (b^n.factorization b) := by
    intro a ha b hb hab
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _
  have hp := Nat.prod_primeFactors_pow_factorization hn.ne'
  have ht : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
    conv_lhs => rw [hp]
    rw [card_prod _ _ hcop]
    exact Finset.prod_congr rfl fun p h => by
      rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors h), Finset.card_map,
        Finset.card_range]
  rw [ht, cofactor, ← Finset.mul_prod_erase _ _ hq]

private theorem w_order_even {p e : ℕ} (hp : Odd p) (he : 2 ∣ e) :
    padicValNat 2 (∑ j ∈ Finset.range (e+1), p^j*(j+1)) =
      padicValNat 2 (e/2+1) := by
  have h : 2*(e/2) = e := by omega
  simpa only [h] using weighted_even_v2 hp (e/2)

/-- The single contributing exponent determines the 2-adic order of
the divisor count plus one. -/
private theorem tau_order {n q : ℕ} (hn : 0 < n) (hodd : Odd n)
    (he : ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p)
    (hq : n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q})
    (hfix : OeisA245211.a n = n) :
    padicValNat 2 (n.divisors.card + 1) = padicValNat 2 (n.factorization q/2+1) := by
  classical
  have hqmem : q ∈ n.primeFactors := by
    have h : q ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) := by rw [hq]; simp
    exact (Finset.mem_filter.mp h).1
  let F (p : ℕ) := ∑ j ∈ Finset.range (n.factorization p+1), p^j*(j+1)
  have heq : (∏ p ∈ n.primeFactors, F p) = n*(n.divisors.card+1) :=
    master_prod n hn hfix
  have hv := congrArg (padicValNat 2) heq
  rw [v2_prod_finset n.primeFactors F (fun p _ => (W_pos p (n.factorization p)).ne'),
    padicValNat.mul hn.ne' (Nat.succ_ne_zero _),
    padicValNat.eq_zero_of_not_dvd hodd.not_two_dvd_nat, zero_add] at hv
  have local_eq (p : ℕ) (hp : p ∈ n.primeFactors) :
      padicValNat 2 (F p) = padicValNat 2 (n.factorization p/2+1) :=
    w_order_even (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) (he p hp)
  have hz (p : ℕ) (hp : p ∈ n.primeFactors.erase q) : padicValNat 2 (F p) = 0 := by
    obtain ⟨hpq, hpm⟩ := Finset.mem_erase.mp hp
    have hf : n.factorization p % 4 ≠ 2 := by
      intro h
      have hh : p ∈ n.primeFactors.filter (fun r => n.factorization r % 4 = 2) :=
        Finset.mem_filter.mpr ⟨hpm, h⟩
      rw [hq] at hh
      exact hpq (Finset.mem_singleton.mp hh)
    have hodd' : Odd (n.factorization p/2+1) := by
      have h := he p hpm
      refine ⟨n.factorization p/4, ?_⟩
      omega
    rw [local_eq p hpm, padicValNat.eq_zero_of_not_dvd hodd'.not_two_dvd_nat]
  rw [← Finset.add_sum_erase _ _ hqmem, Finset.sum_eq_zero hz, add_zero, local_eq q hqmem] at hv
  exact hv.symm

/-- At every odd fixed point with exactly one exponent 2 mod 4, the
other divisor-count factors are constrained at the exact same power of two. -/
theorem cofactor_order {n q : ℕ} (hn : 0 < n) (hodd : Odd n)
    (he : ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p)
    (hq : n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q})
    (hfix : OeisA245211.a n = n) :
    1 < cofactor n q ∧
      padicValNat 2 (cofactor n q - 1) = padicValNat 2 (n.factorization q/2+1) := by
  classical
  let t := padicValNat 2 (n.factorization q/2+1)
  let A := n.divisors.card + 1
  let U := cofactor n q
  have Upos : 0 < U := Finset.prod_pos (fun _ _ => by omega)
  have hqmem : q ∈ n.primeFactors := by
    have h : q ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) := by rw [hq]; simp
    exact (Finset.mem_filter.mp h).1
  have hA : padicValNat 2 A = t := tau_order hn hodd he hq hfix
  have hs : A + (U - 1) = (n.factorization q + 2)*U := by
    change n.divisors.card + 1 + (U-1) = _
    rw [tau_split hn hqmem]
    change (n.factorization q+1)*U+1+(U-1) = _
    rw [add_assoc, show 1+(U-1)=U by omega]
    ring
  have hd : 2^(t+1) ∣ A+(U-1) := by
    have hh := he q hqmem
    have hq' : n.factorization q+2 = 2*(n.factorization q/2+1) := by omega
    rw [hs, hq', pow_succ']
    apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (dvd_refl 2)
      (pow_padicValNat_dvd (p := 2) (n := n.factorization q/2+1))
  have hAnot : ¬2^(t+1) ∣ A := by
    rw [padicValNat_dvd_iff_le (by dsimp [A]; omega), hA]
    omega
  have hU : 1 < U := by
    by_contra! h
    exact hAnot (by simpa [show U-1=0 by omega] using hd)
  have hBnot : ¬2^(t+1) ∣ U-1 := by
    intro h
    exact hAnot ((Nat.dvd_add_iff_left h).mpr hd)
  have hAlow : 2^t ∣ A := by
    rw [padicValNat_dvd_iff_le (by dsimp [A]; omega), hA]
  have hBlow : 2^t ∣ U-1 :=
    (Nat.dvd_add_iff_right hAlow).mpr ((pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hd)
  refine ⟨hU, ?_⟩
  have hne : U-1 ≠ 0 := by omega
  rw [padicValNat_dvd_iff_le hne] at hBnot hBlow
  change padicValNat 2 (U-1) = t
  omega

/-- The smallest surviving exponent, retaining the exact cofactor restriction. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
    ∀ q : ℕ, n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q} →
      n.factorization q = 6 → 1 < cofactor n q →
      padicValNat 2 (cofactor n q - 1) = 2 → OeisA245211.a n ≠ n

/-- Larger surviving exponents, retaining the exact cofactor restriction. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
    ∀ q : ℕ, n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q} →
      14 ≤ n.factorization q → n.factorization q % 8 = 6 → 1 < cofactor n q →
      padicValNat 2 (cofactor n q - 1) = padicValNat 2 (n.factorization q/2+1) →
      OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1.H1 := by
  intro small large n hn ho hns he q hq hmod hfix
  obtain ⟨hU, ht⟩ := cofactor_order hn ho he hq hfix
  by_cases hs : n.factorization q = 6
  · have hsmall : padicValNat 2 (cofactor n q - 1) = 2 := by
      rw [ht, hs]
      change padicValNat 2 (2^2) = 2
      exact padicValNat.prime_pow (p := 2) 2
    exact small n hn ho hns he q hq hs hU hsmall hfix
  · exact large n hn ho hns he q hq (by omega) hmod hU ht hfix

end OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1
