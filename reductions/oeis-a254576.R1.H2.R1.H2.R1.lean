import OMAReductions.R_oeis_a254576_R1_H2_R1

/-!
# Euler product bounds for A254576

Credit: @drobison00

Write n = p − 2. In this branch n is squarefree and all its prime divisors
are at least five. Euler's formula gives n / φ(n) as the product of q / (q−1)
over these divisors. Among sets of at most 137 such primes, the product is
maximized by the primes from 5 to 797. Their product of ratios is at most 3.99.
Each additional prime contributes at most 809 / 808 to the extremal product.

Consequently n + 1 = c φ(n) needs at least 138 distinct prime divisors for
c = 4 and at least 318 for c ≥ 5. The equality also makes p − 1 divisible by
two to the power of the number of prime factors, and prohibits one prime
divisor of n from dividing the predecessor of another.
-/

namespace OMA.R_oeis_a254576_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators
private def smallPrimes := (range 809).filter fun q => 5 ≤ q ∧ Nat.Prime q
private def weight (q : ℕ) : ℚ≥0 := (q : ℚ≥0) / ((q - 1 : ℕ) : ℚ≥0)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma certificate : smallPrimes.card = 137 ∧
    100 * (∏ q ∈ smallPrimes, q) ≤ 399 * ∏ q ∈ smallPrimes, (q-1) := by
  decide +kernel

private lemma compare_products (A B : Finset ℕ) (w : ℕ → ℚ≥0) (t : ℚ≥0)
    (k : ℕ) (ht : 1 ≤ t) (hcard : A.card ≤ B.card+k)
    (hA : ∀ x ∈ A, x ∉ B → w x ≤ t) (hB : ∀ x ∈ B, t ≤ w x) :
    ∏ x ∈ A, w x ≤ (∏ x ∈ B, w x) * t^k := by
  let I := A ∩ B
  have ia : I ⊆ A := inter_subset_left
  have ib : I ⊆ B := inter_subset_right
  have hd : (A \ I).card ≤ (B \ I).card + k := by
    simp only [card_sdiff_of_subset ia, card_sdiff_of_subset ib]
    have := card_le_card ia
    have := card_le_card ib
    omega
  have pa := prod_le_pow_card (A \ I) w t (by
    intro x hx
    obtain ⟨xa,xi⟩ := mem_sdiff.1 hx
    exact hA x xa (fun xb => xi (mem_inter.2 ⟨xa,xb⟩)))
  have pb := pow_card_le_prod (B \ I) w t (fun x hx => hB x (mem_sdiff.1 hx).1)
  rw [← prod_sdiff (f := w) ia, ← prod_sdiff (f := w) ib]
  have hpow := pa.trans (pow_le_pow_right₀ ht hd)
  rw [pow_add] at hpow
  calc
    _ ≤ ((∏ x ∈ B \ I, w x) * t^k) * ∏ x ∈ I, w x := by
      gcongr
      exact hpow.trans (mul_le_mul_of_nonneg_right pb (zero_le))
    _ = _ := by ac_rfl

private lemma wmono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : weight b ≤ weight a := by
  have ha' : 0 < ((a-1:ℕ) : ℚ≥0) := by exact_mod_cast (show 0 < a-1 by omega)
  have hb' : 0 < ((b-1:ℕ) : ℚ≥0) := by exact_mod_cast (show 0 < b-1 by omega)
  apply (div_le_div_iff₀ hb' ha').2
  exact_mod_cast (show b*(a-1) ≤ a*(b-1) by
    have e := Nat.sub_add_cancel (show 1 ≤ a by omega)
    have g := Nat.sub_add_cancel (show 1 ≤ b by omega)
    nlinarith [Nat.mul_sub_left_distrib b a 1,Nat.mul_sub_left_distrib a b 1])

private lemma ratio (n : ℕ) (hn : 0 < n) (hs : Squarefree n) :
    (∏ q ∈ n.primeFactors, weight q) = (n : ℚ≥0) / n.totient := by
  have en := Nat.prod_primeFactors_of_squarefree hs
  have et := Nat.totient_eq_div_primeFactors_mul n
  rw [en,Nat.div_self hn,one_mul] at et
  simp only [weight,prod_div_distrib,← Nat.cast_prod,← et]
  congr 1
  rw [←Nat.cast_prod (fun q : ℕ => q) n.primeFactors,en]

private lemma small_product
    (cert : smallPrimes.card = 137 ∧
      100 * (∏ q ∈ smallPrimes, q) ≤ 399 * ∏ q ∈ smallPrimes, (q-1))
    (n : ℕ) (hn : 0 < n) (hs : Squarefree n)
    (hq : ∀ q ∈ n.primeFactors, 5 ≤ q) (k a : ℕ)
    (hc : n.primeFactors.card ≤ 137+k) (ha : a=4 ∨ a=5)
    (hcap : (399:ℚ≥0)/100 * weight 809^k ≤ (100*a-1:ℕ)/100) :
    n+1 < a*n.totient := by
  have hwt : 1 ≤ weight 809 := by decide +kernel
  have cmp := compare_products n.primeFactors smallPrimes weight (weight 809) k hwt
    (by rwa [cert.1]) (by
      intro q hqf hno
      apply wmono (by decide)
      by_contra! h
      exact hno (mem_filter.2 ⟨mem_range.2 h,hq q hqf,Nat.prime_of_mem_primeFactors hqf⟩))
    (by
      intro q hqf
      obtain ⟨r,lo⟩ := mem_filter.1 hqf
      exact wmono (by omega) (Nat.le_of_lt (mem_range.1 r)))
  have hden : 0 < (∏ q ∈ smallPrimes, (q-1) : ℕ) := prod_pos fun q h =>
    have hq5 := (mem_filter.1 h).2.1
    by omega
  have small : (∏ q ∈ smallPrimes, weight q) ≤ (399:ℚ≥0)/100 := by
    simp only [weight,prod_div_distrib]
    rw [← Nat.cast_prod (fun q : ℕ => q) smallPrimes, ← Nat.cast_prod (fun q : ℕ => q-1) smallPrimes]
    have hden' : 0 < ((∏ q ∈ smallPrimes, (q-1) : ℕ) : ℚ≥0) := by exact_mod_cast hden
    apply (div_le_div_iff₀ hden' (by norm_num)).2
    exact_mod_cast (by simpa only [Nat.mul_comm 100] using cert.2 :
      (∏ q ∈ smallPrimes, q)*100 ≤ 399*(∏ q ∈ smallPrimes, (q-1)))
  have ht := Nat.totient_pos.mpr hn
  have ht' : 0 < (n.totient : ℚ≥0) := by exact_mod_cast ht
  have large := cmp.trans ((mul_le_mul_of_nonneg_right small (zero_le)).trans hcap)
  rw [ratio n hn hs] at large
  have hnat : 100*n ≤ (100*a-1)*n.totient := by
    have e := (div_le_div_iff₀ ht' (by norm_num : 0 < (100:ℚ≥0))).1 large
    simpa only [Nat.mul_comm 100 n] using (by exact_mod_cast e : n*100 ≤ (100*a-1)*n.totient)
  by_contra! bad
  have tiny : n ≤ 499 := by rcases ha with rfl | rfl <;> norm_num at hnat <;> omega
  have cf := pow_card_le_prod n.primeFactors (fun q : ℕ => q) 5 hq
  rw [Nat.prod_primeFactors_of_squarefree hs] at cf
  have d : n.primeFactors.card ≤ 3 := by
    by_contra! too
    have powers := pow_le_pow_right₀ (by decide : 1 ≤ (5:ℕ)) (show 4 ≤ n.primeFactors.card by omega)
    norm_num at powers
    omega
  have cheap := prod_le_pow_card n.primeFactors weight (weight 5)
    (fun q h => wmono (by decide) (hq q h))
  have pw := pow_le_pow_right₀ (by decide +kernel : 1 ≤ weight 5) d
  have two := (cheap.trans pw).trans (by decide +kernel : weight 5^3 ≤ 2)
  rw [ratio n hn hs] at two
  have en : n ≤ 2*n.totient := by exact_mod_cast (div_le_iff₀ ht').1 two
  rcases ha with rfl | rfl <;> omega

private lemma restrictions (n c : ℕ) (hn : 0 < n) (hs : Squarefree n)
    (hq : ∀ q ∈ n.primeFactors, 5 ≤ q) (e : n+1=n.totient*c) :
    2^n.primeFactors.card ∣ n+1 ∧
      ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, ¬q ∣ r-1 := by
  have en := Nat.prod_primeFactors_of_squarefree hs
  have et := Nat.totient_eq_div_primeFactors_mul n
  rw [en,Nat.div_self hn,one_mul] at et
  have hφ : n.totient ∣ n+1 := e.symm ▸ dvd_mul_right n.totient c
  constructor
  · apply dvd_trans _ hφ
    rw [et]
    simpa using prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun q : ℕ => q-1) (s:=n.primeFactors)
      (by
        intro q h
        have h5 := hq q h
        have hp := (Nat.prime_of_mem_primeFactors h).eq_two_or_odd
        omega)
  · intro q hq' r hr dq
    have d := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr)
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hr)] at d
    have a := (dq.trans d).trans hφ
    have b := Nat.dvd_sub a (Nat.dvd_of_mem_primeFactors hq')
    exact (Nat.prime_of_mem_primeFactors hq').not_dvd_one (by simpa using b)

/-- The multiplier four with at least 138 distinct prime factors. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p-2) → ¬3 ∣ p-2 →
  138 ≤ (p-2).primeFactors.card →
  (2^(p-2).primeFactors.card ∣ p-1 ∧
  ∀ q ∈ (p-2).primeFactors, ∀ r ∈ (p-2).primeFactors, ¬q ∣ r-1) → p-1 ≠ (p-2).totient*4

/-- Larger multipliers require at least 318 distinct prime factors. -/
def H2 : Prop := ∀ p c : ℕ, p.Prime → 5 ≤ c → Squarefree (p-2) → ¬3 ∣ p-2 →
  318 ≤ (p-2).primeFactors.card →
  (2^(p-2).primeFactors.card ∣ p-1 ∧
  ∀ q ∈ (p-2).primeFactors, ∀ r ∈ (p-2).primeFactors, ¬q ∣ r-1) → p-1 ≠ (p-2).totient*c

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H2_R1.H2 := by
  intro four many p c hp hc hs h3 e
  have pn : 2 ≤ p := hp.two_le
  have more : 2 < p := by
    by_contra! h
    have : p = 2 := by omega
    simp [this] at h3
  have eqn : p-2+1 = (p-2).totient*c := by omega
  have pos : 0 < p-2 := by omega
  have hq (q : ℕ) (h : q ∈ (p-2).primeFactors) : 5 ≤ q := by
    have qprime := Nat.prime_of_mem_primeFactors h
    have dvd := Nat.dvd_of_mem_primeFactors h
    have odd := hp.eq_two_or_odd
    by_contra! small
    interval_cases q <;> first | omega | exact h3 dvd | norm_num at qprime
  have obs : 2^(p-2).primeFactors.card ∣ p-1 ∧
  ∀ q ∈ (p-2).primeFactors, ∀ r ∈ (p-2).primeFactors, ¬q ∣ r-1 := by
    convert restrictions (p-2) c pos hs hq eqn using 2 <;> omega
  by_cases isfour : c=4
  · subst c
    have card : 138 ≤ (p-2).primeFactors.card := by
      by_contra! small
      have cut := small_product certificate (p-2) pos hs hq 0 4
        (by omega) (Or.inl rfl) (by decide +kernel)
      omega
    exact four p hp hs h3 card obs e
  · have card : 318 ≤ (p-2).primeFactors.card := by
      by_contra! small
      have cut := small_product certificate (p-2) pos hs hq 180 5
        (by omega) (Or.inr rfl) (by decide +kernel)
      have prod := Nat.mul_le_mul_left (p-2).totient (show 5 ≤ c by omega)
      omega
    exact many p c hp (by omega) hs h3 card obs e

end OMA.R_oeis_a254576_R1_H2_R1_H2_R1
