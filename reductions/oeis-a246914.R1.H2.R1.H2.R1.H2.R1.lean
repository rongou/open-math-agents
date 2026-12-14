import OMAReductions.R_oeis_a246914_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

namespace OddSigmaCutoffs

private theorem ratio_antitone {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    (b : ℚ)/(b-1) ≤ (a : ℚ)/(a-1) := by
  have a1 : (1 : ℚ) < a := by exact_mod_cast ha
  have ab : (a : ℚ) ≤ b := by exact_mod_cast hab
  have b1 : (1 : ℚ) < b := a1.trans_le ab
  apply (div_le_div_iff₀ (sub_pos.mpr b1) (sub_pos.mpr a1)).2
  nlinarith

private theorem factor_bound (q a : ℕ) (hq : 1 < q) :
    (∑ j ∈ range (a+1), (q : ℚ)^j) ≤ ((q : ℚ)/(q-1))*(q : ℚ)^a := by
  have q1 : (1 : ℚ) < q := by exact_mod_cast hq
  calc
    _ ≤ (q : ℚ)^(a+1)/(q-1) := by
      apply (le_div_iff₀ (sub_pos.mpr q1)).2
      rw [geom_sum_mul]
      linarith
    _ = _ := by rw [pow_succ]; ring

theorem sharp_bound {n r b : ℕ} (ho : Odd n) (hc : n.primeFactors.card ≤ r)
    (hb : 1 < b) :
    (sigma 1 n : ℚ) ≤
      (((b : ℚ)/(b-1))^r *
        ∏ q ∈ (range b).filter (fun q : ℕ => q.Prime ∧ q%2=1),
          ((q : ℚ)/(q-1))/((b : ℚ)/(b-1))) * n := by
  let C : ℚ := (b : ℚ)/(b-1)
  let f (q : ℕ) : ℚ := (q : ℚ)/(q-1)
  let w (q : ℕ) : ℚ := if q < b then f q/C else 1
  let T := (range b).filter (fun q : ℕ => q.Prime ∧ q%2=1)
  have hb1 : (1 : ℚ) < b := by exact_mod_cast hb
  have Cpos : 0 < C := by dsimp [C]; exact div_pos (by linarith) (sub_pos.mpr hb1)
  have C1 : 1 ≤ C := by
    dsimp [C]
    apply (le_div_iff₀ (sub_pos.mpr hb1)).2
    linarith
  have Cne : C ≠ 0 := ne_of_gt Cpos
  have qprime {q : ℕ} (hq : q ∈ n.primeFactors) : q.Prime := Nat.prime_of_mem_primeFactors hq
  have qodd {q : ℕ} (hq : q ∈ n.primeFactors) : q%2=1 :=
    Nat.odd_iff.mp (Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hq))
  have wbound {q : ℕ} (hq : q.Prime) : 1 ≤ w q := by
    by_cases hq' : q < b
    · simp only [w, if_pos hq']
      apply (le_div_iff₀ Cpos).2
      simpa only [one_mul, C, f] using ratio_antitone hq.one_lt hq'.le
    · simp [w,hq']
  have wratio {q : ℕ} (hq : q ∈ n.primeFactors) : f q ≤ C*w q := by
    by_cases hq' : q < b
    · simp only [w,if_pos hq']
      rw [mul_comm C,div_mul_cancel₀ _ Cne]
    · simpa only [w,if_neg hq',mul_one,C,f] using
        ratio_antitone hb (Nat.le_of_not_gt hq')
  have wprod : (∏ q ∈ n.primeFactors, w q) ≤ ∏ q ∈ T, f q/C := by
    rw [show (∏ q ∈ n.primeFactors, w q) =
        ∏ q ∈ n.primeFactors.filter (fun q => q < b), f q/C by
      rw [Finset.prod_filter]]
    have subset : n.primeFactors.filter (fun q => q < b) ⊆ T := by
      intro q hq
      obtain ⟨hq,hlt⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_range.mpr hlt,qprime hq,qodd hq⟩
    have one_le {q : ℕ} (hq : q ∈ T) : 1 ≤ f q/C := by
      obtain ⟨hlt,hp,_⟩ := mem_filter.mp hq
      simpa only [w,if_pos (mem_range.mp hlt)] using wbound hp
    exact prod_le_prod_of_subset_of_one_le subset
      (fun _ hq => zero_le_one.trans (one_le (subset hq))) (fun _ hq _ => one_le hq)
  have wnonneg : (0 : ℚ) ≤ ∏ q ∈ n.primeFactors, w q :=
    prod_nonneg (fun _ hq => zero_le_one.trans (wbound (qprime hq)))
  have hpow : (∏ q ∈ n.primeFactors, (q : ℚ)^n.factorization q) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization ho.pos.ne').symm
  change (sigma 1 n : ℚ) ≤ (C^r * ∏ q ∈ T, f q/C) * n
  calc
    _ = ∏ q ∈ n.primeFactors, ∑ j ∈ range (n.factorization q + 1), (q : ℚ)^j := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul ho.pos.ne']
      push_cast
      simp
    _ ≤ ∏ q ∈ n.primeFactors, (C*w q)* (q : ℚ)^n.factorization q := by
      refine prod_le_prod (fun _ _ => by positivity) (fun q hq => ?_)
      refine (factor_bound _ _ (qprime hq).one_lt).trans ?_
      exact mul_le_mul_of_nonneg_right (wratio hq) (by positivity)
    _ = (C^n.primeFactors.card * ∏ q ∈ n.primeFactors, w q) * n := by
      rw [prod_mul_distrib,prod_mul_distrib,prod_const,hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ C1 hc) wprod wnonneg (by positivity)) (by positivity)

set_option maxRecDepth 16000 in
private theorem constant12 :
    ((41 : ℚ)/(41-1))^12 *
      ∏ q ∈ (range 41).filter (fun q : ℕ => q.Prime ∧ q%2=1),
        ((q : ℚ)/(q-1))/((41 : ℚ)/(41-1)) ≤ 69/20 := by decide +kernel

set_option maxRecDepth 16000 in
private theorem constant87 :
    ((457 : ℚ)/(457-1))^87 *
      ∏ q ∈ (range 457).filter (fun q : ℕ => q.Prime ∧ q%2=1),
        ((q : ℚ)/(q-1))/((457 : ℚ)/(457-1)) ≤ 5499/1000 := by decide +kernel

theorem sigma_le_12 {n : ℕ} (ho : Odd n) (hc : n.primeFactors.card ≤ 12) :
    (sigma 1 n : ℚ) ≤ (69/20)*n :=
  (sharp_bound ho hc (b := 41) (by decide)).trans
    (mul_le_mul_of_nonneg_right constant12 (by positivity))

theorem sigma_le_87 {n : ℕ} (ho : Odd n) (hc : n.primeFactors.card ≤ 87) :
    (sigma 1 n : ℚ) ≤ (5499/1000)*n :=
  (sharp_bound ho hc (b := 457) (by decide)).trans
    (mul_le_mul_of_nonneg_right constant87 (by positivity))

end OddSigmaCutoffs

open Finset ArithmeticFunction
open scoped BigOperators

namespace OddSigmaCutoffs

-- Complementary-divisor lemma and mod-four/mod-eight specializations adapted
-- from @saphitv's desk note on the parent step.
-- uses note #965195
private theorem sigma_dvd_of_pairs {m N : ℕ} {r : ZMod N} (hm0 : m ≠ 0)
    (hcast : (m : ZMod N) = r)
    (cancelPair : ∀ a b : ZMod N, a * b = r → a + b = 0)
    (noSquare : ∀ a : ZMod N, a * a ≠ r) :
    N ∣ sigma 1 m := by
  have hmul (d : ℕ) (hd : d ∈ m.divisors) : d * (m / d) = m :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hmem (d : ℕ) (hd : d ∈ m.divisors) : m / d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
  apply (ZMod.natCast_eq_zero_iff _ N).mp
  rw [sigma_one_apply, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ ↦ m / d) ?_ ?_ hmem ?_
  · intro d hd
    apply cancelPair
    rw [← Nat.cast_mul, hmul d hd, hcast]
  · intro d hd _ he
    have h := hmul d hd
    rw [he] at h
    apply noSquare (d : ZMod N)
    rw [← Nat.cast_mul, h, hcast]
  · intro d hd
    have h := hmul d hd
    have hd' : 0 < m / d := Nat.pos_of_ne_zero (by
      intro h0
      simp [h0] at h
      exact hm0 h.symm)
    calc
      m / (m / d) = (d * (m / d)) / (m / d) := congrArg (· / (m / d)) h.symm
      _ = d := Nat.mul_div_cancel d hd'

/-- When m is three modulo four, complementary divisors cancel modulo four. -/
theorem four_dvd_sigma_one {m : ℕ} (hm : m % 4 = 3) :
    4 ∣ sigma 1 m := by
  apply sigma_dvd_of_pairs (r := (3 : ZMod 4)) (by omega)
  · rw [← ZMod.natCast_mod m 4, hm]; norm_num
  · decide
  · decide

/-- Complementary divisors also cancel modulo eight when m is seven modulo eight. -/
theorem eight_dvd_sigma_one {m : ℕ} (hm : m % 8 = 7) :
    8 ∣ sigma 1 m := by
  apply sigma_dvd_of_pairs (r := (7 : ZMod 8)) (by omega)
  · rw [← ZMod.natCast_mod m 8, hm]; norm_num
  · decide
  · decide

private theorem three_dvd_sigma {m : ℕ} (hm : m%3=2) : 3 ∣ sigma 1 m := by
  apply sigma_dvd_of_pairs (r := (2 : ZMod 3)) (by omega)
  · rw [← ZMod.natCast_mod m 3, hm]
    norm_num
  · decide
  · decide

theorem prime_ge_five {p k : ℕ} (hp : p.Prime) (hk : 7 ≤ k)
    (he : sigma 1 (2*p+1) = p*k+3) : 5 ≤ p := by
  by_contra! h
  have hp0 := hp.two_le
  have lower := Nat.mul_le_mul_left p hk
  rcases (show p=2 ∨ p=3 ∨ p=4 by omega) with rfl|rfl|rfl
  · have hs : sigma 1 (2*2+1) = 6 := by decide +kernel
    rw [hs] at he
    omega
  · have hs : sigma 1 (2*3+1) = 8 := by decide +kernel
    rw [hs] at he
    omega
  · exact (by decide : ¬ Nat.Prime 4) hp

theorem mod_eight_seven {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : sigma 1 (2*p+1) = p*7+3) : p % 8 = 3 := by
  have hp2 := (hp.eq_two_or_odd).resolve_left (by omega)
  have h4 := Nat.dvd_iff_mod_eq_zero.mp (four_dvd_sigma_one (m := 2*p+1) (by omega))
  rw [he] at h4
  have h4p : p%4=3 := by omega
  have h8 := Nat.dvd_iff_mod_eq_zero.mp (eight_dvd_sigma_one (m := 2*p+1) (by omega))
  rw [he] at h8
  omega

theorem three_dvd_seven {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : sigma 1 (2*p+1) = p*7+3) : 3 ∣ (2*p+1) := by
  have hp3 : p%3≠0 := fun h => by
    have e := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hm2 : p%3≠2 := fun h => by
    have d := three_dvd_sigma (m := 2*p+1) (by omega)
    have ee := Nat.dvd_iff_mod_eq_zero.mp d
    rw [he] at ee
    omega
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem coprime_seven {p : ℕ} (he : sigma 1 (2*p+1) = p*7+3) :
    (2*p+1).Coprime (sigma 1 (2*p+1)) := by
  let g := (2*p+1).gcd (sigma 1 (2*p+1))
  have h1 : g ∣ 7*(2*p+1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have h2 : g ∣ 2*sigma 1 (2*p+1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have h3 := Nat.dvd_sub h1 h2
  rw [show 7*(2*p+1)-2*sigma 1 (2*p+1)=1 by rw [he]; omega] at h3
  exact Nat.dvd_one.mp h3

theorem even_factors_seven {m : ℕ} (hm : m ≠ 0) (h3 : 3 ∣ m)
    (hcop : m.Coprime (sigma 1 m)) (q : ℕ) (hq : q ∈ m.primeFactors) (hq3 : q%3=2) :
    Even (m.factorization q) := by
  by_contra! hn
  obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hn
  have hz : (q : ZMod 3)= -1 := by
    rw [← ZMod.natCast_mod q 3, hq3]
    decide
  have hpow : q ^ m.factorization q % 3 = 2 := by
    apply (ZMod.natCast_eq_natCast_iff' _ 2 3).mp
    rw [Nat.cast_pow, hz, ht, pow_add, pow_mul]
    norm_num; decide
  have h3q : 3 ∣ sigma 1 (q ^ m.factorization q) := three_dvd_sigma hpow
  have hdiv : sigma 1 (q ^ m.factorization q) ∣ sigma 1 m := by
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq),
      sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    simp only [mul_one]
    exact dvd_prod_of_mem
      (fun a => ∑ j ∈ range (m.factorization a + 1), a^j) hq
  have hG := Nat.dvd_gcd h3 (h3q.trans hdiv)
  rw [hcop] at hG
  omega

end OddSigmaCutoffs

open Finset ArithmeticFunction
open scoped BigOperators

namespace OddSigmaCutoffs

/-- The product of the odd primes below a cutoff is a lower bound on any
positive odd integer with at least that many distinct prime factors. -/
theorem primorial_bound {b n : ℕ} (ho : Odd n)
    (hc : ((range b).filter fun q : ℕ => q.Prime ∧ q%2=1).card ≤ n.primeFactors.card) :
    (∏ q ∈ (range b).filter (fun q : ℕ => q.Prime ∧ q%2=1), q) ≤ n := by
  let S := n.primeFactors
  let T := (range b).filter (fun q : ℕ => q.Prime ∧ q%2=1)
  let C := S ∩ T
  have cs : C ⊆ S := inter_subset_left
  have ct : C ⊆ T := inter_subset_right
  have hSize : (T \ C).card ≤ (S \ C).card := by
    change T.card ≤ S.card at hc
    have hs := card_sdiff_add_card_eq_card cs
    have ht := card_sdiff_add_card_eq_card ct
    omega
  have prodT : (∏ q ∈ T \ C,q) ≤ b^(T \ C).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    exact (mem_range.mp (mem_filter.mp (mem_sdiff.mp hq).1).1).le
  have prodS : b^(S \ C).card ≤ ∏ q ∈ S \ C,q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨hs,hc'⟩ := mem_sdiff.mp hq
    by_contra! hb
    have prime := Nat.prime_of_mem_primeFactors hs
    have qodd := Nat.odd_iff.mp (Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hs))
    exact hc' (mem_inter.mpr ⟨hs,mem_filter.mpr ⟨mem_range.mpr hb,prime,qodd⟩⟩)
  have bpos : 0 < b ∨ b = 0 := by omega
  rcases bpos with hb | rfl
  · have hp := prodT.trans ((Nat.pow_le_pow_right hb hSize).trans prodS)
    have hprod : (∏ q ∈ T,q) ≤ ∏ q ∈ S,q := by
      rw [← prod_sdiff ct, ← prod_sdiff cs]
      exact Nat.mul_le_mul_right _ hp
    apply hprod.trans
    calc
      (∏ q ∈ S,q) ≤ ∏ q ∈ S,q^n.factorization q := by
        apply prod_le_prod'
        intro q hq
        have hp := Nat.prime_of_mem_primeFactors hq
        have he := hp.factorization_pos_of_dvd ho.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
        simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ n.factorization q by omega)
      _ = n := (Nat.prod_primeFactors_pow_factorization ho.pos.ne').symm
  · simpa using (Nat.succ_le_of_lt ho.pos)

set_option maxRecDepth 16000 in
theorem size_13 {n : ℕ} (ho : Odd n) (hc : 13 ≤ n.primeFactors.card) :
    6541380665835015 ≤ n := by
  have lh : ((range 44).filter fun q : ℕ => q.Prime ∧ q%2=1).card = 13 := by decide +kernel
  have ph : (∏ q ∈ (range 44).filter (fun q : ℕ => q.Prime ∧ q%2=1), q) =
      6541380665835015 := by decide +kernel
  have h := primorial_bound ho (b := 44) (by rwa [lh])
  rwa [ph] at h

set_option maxRecDepth 16000 in
theorem size_88 {n : ℕ} (ho : Odd n) (hc : 88 ≤ n.primeFactors.card) :
    2*10^189+1 < n := by
  have lh : ((range 462).filter fun q : ℕ => q.Prime ∧ q%2=1).card = 88 := by decide +kernel
  have ph : 2*(10:ℕ)^189+1 <
      (∏ q ∈ (range 462).filter (fun q : ℕ => q.Prime ∧ q%2=1), q) := by decide +kernel
  exact ph.trans_le (primorial_bound ho (b := 462) (by rwa [lh]))

end OddSigmaCutoffs

/-!
A sharper reduction of the odd divisor-sum equation to the first possible odd
quotient and the very large quotients. The bounds come from the product of
the smallest allowed prime ratios. When the quotient is seven, the shifted
equation is 2σ(n) = 7n - 1 and restricts the factorization further.
-/

open Finset ArithmeticFunction OddSigmaCutoffs

namespace OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1

/-- The quotient-seven branch with its size and local restrictions. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3270690332917507 ≤ p → 13 ≤ (2*p+1).primeFactors.card →
    p%8=3 → 3 ∣ (2*p+1) → (2*p+1).Coprime (sigma 1 (2*p+1)) →
    (∀ q ∈ (2*p+1).primeFactors, q%3=2 → Even ((2*p+1).factorization q)) →
    sigma 1 (2*p+1) ≠ p*7+3

/-- The remaining quotients at least eleven, with their size restrictions. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 11 ≤ k → k%4=3 → (10 : ℕ)^189 < p →
    88 ≤ (2*p+1).primeFactors.card → sigma 1 (2*p+1) ≠ p*k+3

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R1_H2_R1.H2 := by
  intro hSeven hLarge p k hp hk hk4 _ he
  have hk7 : 7 ≤ k := by omega
  have hp5 : 5 ≤ p := prime_ge_five hp hk7 he
  have ho : Odd (2*p+1) := ⟨p,rfl⟩
  have h13 : 13 ≤ (2*p+1).primeFactors.card := by
    by_contra! hc
    have bound := sigma_le_12 ho (Nat.le_of_lt_succ hc)
    rw [he] at bound
    push_cast at bound
    have lower : (7 : ℚ)*p+3 ≤ (p : ℚ)*k+3 := by
      have hkr : (7 : ℚ) ≤ k := by exact_mod_cast hk7
      linarith [mul_le_mul_of_nonneg_left hkr (show (0 : ℚ) ≤ p by positivity)]
    have hpR : (5 : ℚ) ≤ p := by exact_mod_cast hp5
    linarith
  have hSize := size_13 ho h13
  by_cases hk7' : k=7
  · subst k
    have hm3 := three_dvd_seven hp hp5 he
    have cop := coprime_seven he
    exact hSeven p hp (by omega) h13 (mod_eight_seven hp hp5 he) hm3 cop
      (even_factors_seven (by omega) hm3 cop) he
  · have hk11 : 11 ≤ k := by omega
    have h88 : 88 ≤ (2*p+1).primeFactors.card := by
      by_contra! hc
      have bound := sigma_le_87 ho (Nat.le_of_lt_succ hc)
      rw [he] at bound
      push_cast at bound
      have lower : (11 : ℚ)*p+3 ≤ (p : ℚ)*k+3 := by
        have hkr : (11 : ℚ) ≤ k := by exact_mod_cast hk11
        linarith [mul_le_mul_of_nonneg_left hkr (show (0 : ℚ) ≤ p by positivity)]
      have hpR : (1250 : ℚ) ≤ p := by exact_mod_cast (show 1250 ≤ p by omega)
      linarith
    have hs := size_88 ho h88
    exact hLarge p k hp hk11 hk4 (by omega) h88 he

end OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1
