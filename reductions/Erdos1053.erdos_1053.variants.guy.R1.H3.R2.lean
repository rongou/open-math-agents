import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1

-- Reduction Erdos1053.erdos_1053.variants.guy.R1.H3.R2 of step Erdos1053.erdos_1053.variants.guy.R1.H3
-- Credit: @Eloitor

/-!
# Excess exponents in odd square multiperfect numbers

Write r for the number of distinct primes of n and d for the number of
prime factors of k with multiplicity. For an odd square n with σ(n) = kn
and k odd and at least three, we prove

* r ≥ 8 + 20(d - 1), by bounding each prime above 17 at the rate 19/18.
* 9(r - 7) < 20A + 25B + 10C. Here A is the excess of the exponent of 3
  over two, B is the total excess over two at primes congruent to one
  modulo three, and C counts primes congruent to two whose local divisor
  sum has no prime factor congruent to one.

For the second bound, if 3 divides e+1 then σ(p^e) contains a prime
congruent to one, and also a factor 3 when p is congruent to one.
The condition on e+1 in the definition of C thus makes explicit that
these exceptional primes have exponent at least four.

In particular a fourth power of a prime must divide n. More generally
one of the three contributions exceeds 3(r - 7). The three hypotheses
bound each statistic only in its corresponding case. A compactness
argument for the local abundancy ratios then gives finiteness.
-/

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The factor 3 by itself cannot account for the entire cubic sum. -/
theorem cubic_prime (p : ℕ) (hp : 1 < p) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 1 ∧ q ∣ p^2 + p + 1 := by
  have h9 : ¬ 9 ∣ p^2 + p + 1 := by
    have hh : ∀ x : ZMod 9, x^2 + x + 1 ≠ 0 := by decide
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hh _
  have hlarge : 3 < p^2 + p + 1 := by nlinarith
  obtain ⟨q, hq, hn, hd⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ∣ p^2 + p + 1 := by
    by_cases h : 3 ∣ p^2 + p + 1
    · obtain ⟨m, hm⟩ := h
      obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      refine ⟨q,hq,?_,hd.trans (hm.symm ▸ dvd_mul_left m 3)⟩
      rintro rfl
      apply h9
      rw [hm]
      exact Nat.mul_dvd_mul_left 3 hd
    · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show p^2 + p + 1 ≠ 1 by omega)
      exact ⟨q,hq,fun he => h (he ▸ hd),hd⟩
  have : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q)^2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he : (p : ZMod q)^3 = 1 := by
    linear_combination ((p : ZMod q) - 1) * hz
  have h0 : (p : ZMod q) ≠ 0 := by
    intro h
    simp [h] at he
  have h1 : (p : ZMod q) ≠ 1 := by
    intro h
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by rw [h] at hz; norm_num at hz ⊢; exact hz
    exact hn ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h3))
  have ho : orderOf (p : ZMod q) = 3 := orderOf_eq_prime he h1
  have ht := ZMod.orderOf_dvd_card_sub_one h0
  rw [ho] at ht
  have := hq.two_le
  exact ⟨q,hq,by omega,hd⟩

theorem cubic_dvd (p m : ℕ) (hm : 3 ∣ m) :
    p^2 + p + 1 ∣ ∑ i ∈ range m, p^i := by
  obtain ⟨t,rfl⟩ := hm
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add]
    refine dvd_add ih ?_
    refine ⟨p ^ (3*t), ?_⟩
    simp only [sum_range_succ, range_zero, sum_empty, pow_add, pow_zero, pow_one]
    ring

private theorem weight_one (m : ℕ) :
    Finsupp.weight (fun q : ℕ => if q % 3 = 1 then 1 else (0 : ℕ)) m.factorization =
      ∑ q ∈ m.primeFactors.filter (fun q => q % 3 = 1), m.factorization q := by
  rw [Finsupp.weight_apply, Finsupp.sum, sum_filter]
  change (∑ q ∈ m.primeFactors, m.factorization q • (if q % 3 = 1 then 1 else 0 : ℕ)) = _
  simp [smul_eq_mul, mul_ite]

/-- Every prime power with exponent one less than a multiple of three
supplies a prime congruent to one. Count all such suppliers, including
those known by inspection of their divisor sum, with repeated outputs
charged to separate copies in the factorization of the product. -/
theorem supply (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.filter (fun p => 3 ∣ n.factorization p + 1 ∨
      ∃ q ∈ (σ 1 (p ^ n.factorization p)).primeFactors, q % 3 = 1)).card ≤
      ∑ q ∈ (σ 1 n).primeFactors.filter (fun q => q % 3 = 1), (σ 1 n).factorization q := by
  let g (p : ℕ) := ∑ i ∈ range (n.factorization p + 1), p ^ i
  have hg (p : ℕ) : g p ≠ 0 := by
    exact (sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨0,mem_range.mpr (Nat.succ_pos _),by simp⟩).ne'
  let w (p : ℕ) : ℕ := if p % 3 = 1 then 1 else 0
  rw [← weight_one, sigma_one_apply n, Nat.sum_divisors hn.ne', Nat.factorization_prod
    (g := g) (fun p _ => hg p), map_sum, card_filter]
  apply sum_le_sum
  intro p hp
  split_ifs with h
  · have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨q,hq,hq1,hd⟩ : ∃ q : ℕ, q.Prime ∧ q % 3 = 1 ∧ q ∣ g p := by
      rcases h with h | ⟨q,hq,hq1⟩
      · obtain ⟨q,hq,hq1,hd⟩ := cubic_prime p hprime.one_lt
        exact ⟨q,hq,hq1,hd.trans (cubic_dvd p _ h)⟩
      · rw [sigma_one_apply_prime_pow hprime] at hq
        exact ⟨q,Nat.prime_of_mem_primeFactors hq,hq1,Nat.dvd_of_mem_primeFactors hq⟩
    have hpos := hq.factorization_pos_of_dvd (hg p) hd
    simpa [w,hq1] using Finsupp.le_weight_of_ne_zero' w hpos.ne'
  · exact Nat.zero_le _

theorem three_count (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ 3 ∣ n.factorization p + 1)).card ≤
      (σ 1 n).factorization 3 := by
  let g (p : ℕ) := ∑ i ∈ range (n.factorization p + 1), p ^ i
  have hg (p : ℕ) : g p ≠ 0 := by
    exact (sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨0,mem_range.mpr (Nat.succ_pos _),by simp⟩).ne'
  rw [sigma_one_apply, Nat.sum_divisors hn.ne', Nat.factorization_prod_apply
    (g := g) (fun p _ => hg p), card_filter]
  apply sum_le_sum
  intro p _
  split_ifs with h
  · have hc : (p : ZMod 3) = 1 := by
      simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff p 1 3).mpr
        (show p ≡ 1 [MOD 3] from h.1)
    apply Nat.prime_three.factorization_pos_of_dvd (hg p)
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [g, Nat.cast_sum, Nat.cast_pow, hc, one_pow, sum_const, card_range,
      nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h.2
  · exact Nat.zero_le _

private theorem budget (p e : ℕ) (hp : p.Prime) (he : 0 < e) (hev : Even e)
    (P : Prop) [Decidable P] :
    2 + 2 * (if p % 3 = 1 then e else 0) ≤
      2 * (if 3 ∣ e+1 ∨ P then 1 else 0) +
      4 * (if p % 3 = 1 ∧ 3 ∣ e+1 then 1 else 0) +
      5 * (if p % 3 = 1 then e-2 else 0) +
      2 * (if p % 3 = 2 ∧ ¬ 3 ∣ e+1 ∧ ¬ P then 1 else 0) +
      2 * (if p = 3 then 1 else 0) := by
  have h3 : p % 3 = 0 → p = 3 := fun h =>
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  obtain ⟨t,ht⟩ := hev
  by_cases h : p % 3 = 1
  · by_cases h2 : e = 2
    · simp [h,h2]
    · rw [if_pos h, if_pos h]
      omega
  · by_cases h0 : p % 3 = 0
    · simp [h3 h0]
    · have h' : p % 3 = 2 := by omega
      by_cases hc : 3 ∣ e + 1 <;> by_cases ht' : P <;> simp [h',hc,ht']

/-- A bound for twice the number of distinct primes. Only primes above
exponent two in the class one, and primes in the class two which send
no factor to the class one, incur an unbounded cost besides v₃(n). -/
theorem width_bound {k n : ℕ} (hk : k ≠ 0) (hn : Nat.IsPerfectFor n 1 k)
    (hs : IsSquare n) :
    2 * n.primeFactors.card ≤
      2 * (∑ q ∈ k.primeFactors.filter (fun q => q % 3 = 1), k.factorization q) +
      4 * (k.factorization 3 + n.factorization 3) +
      5 * (∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 1), (n.factorization p - 2)) +
      2 * (n.primeFactors.filter (fun p => p % 3 = 2 ∧ ¬ 3 ∣ n.factorization p + 1 ∧
        ¬ ∃ q ∈ (σ 1 (p ^ n.factorization p)).primeFactors, q % 3 = 1)).card + 2 := by
  have he (p : ℕ) : Even (n.factorization p) := by
    obtain ⟨a,ha⟩ := hs
    rw [ha, ← pow_two, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, two_mul]
    exact ⟨_,rfl⟩
  let P (p : ℕ) := ∃ q ∈ (σ 1 (p ^ n.factorization p)).primeFactors, q % 3 = 1
  have hsum := sum_le_sum (s := n.primeFactors) fun p hp =>
    budget p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
      ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.1.ne'
        (Nat.dvd_of_mem_primeFactors hp)) (he p) (P p)
  have hc := supply n hn.1
  have h3 := three_count n hn.1
  have hσ : σ 1 n = k * n := hn.2
  rw [← weight_one, hσ, Nat.factorization_mul hk hn.1.ne', map_add,
    weight_one, weight_one] at hc
  rw [hσ, Nat.factorization_mul hk hn.1.ne', Finsupp.add_apply] at h3
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, Nat.mul_comm _ 2,
    sum_ite_eq', P] at hsum
  rw [card_filter, sum_filter, sum_filter] at hc
  rw [card_filter] at h3
  rw [sum_filter, sum_filter, card_filter]
  split_ifs at hsum <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a336701.R1.lean#L236-L257 (via LTS Wiki)
private lemma sigma_ratio_le_prod {m : ℕ} (hm : Odd m) :
    (σ 1 m : ℚ) / m ≤ ∏ p ∈ m.primeFactors, (p : ℚ) / (p - 1 : ℚ) := by
  have hproduct : (σ 1 m : ℚ) =
      ∏ p ∈ m.primeFactors, (∑ i ∈ range (m.factorization p + 1), (p : ℚ)^i) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.pos.ne']
    push_cast
    simp only [mul_one]
  have hmProd : (m : ℚ) = ∏ p ∈ m.primeFactors, (p : ℚ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.pos.ne'
  rw [hproduct, hmProd, ← prod_div_distrib]
  apply prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    have hp2 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hq : (0 : ℚ) < p := by linarith
    apply (div_le_div_iff₀ (pow_pos hq _) (by linarith)).2
    rw [geom_sum_mul, pow_succ]
    linarith

/-- Charge every large prime at the rate 19/18 and pay separately for
the six smaller odd primes. The product for seven odd primes is below 3. -/
private theorem rate {n k : ℕ} (hn : Odd n) (h : Nat.IsPerfectFor n 1 k) :
    (k : ℚ) < (3 / (19/18)^7 : ℚ) * (19/18 : ℚ)^n.primeFactors.card := by
  let S : Finset ℕ := {3,5,7,11,13,17}
  let f (p : ℕ) : ℚ := ((p : ℚ) / (p - 1 : ℚ)) / (19/18)
  have hlo (p : ℕ) (hp : p ∈ S) : 1 ≤ f p := by
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [f]
  have hhi (p : ℕ) (hp : p ∈ n.primeFactors) (hout : p ∉ S) : f p ≤ 1 := by
    have h19 : 19 ≤ p := by
      by_contra! hlt
      have hh : ∀ i : Fin 19, i.val.Prime → Odd i.val → i.val ∈ S := by decide
      exact hout (hh ⟨p,hlt⟩ (Nat.prime_of_mem_primeFactors hp)
        (hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)))
    have h19' : (19 : ℚ) ≤ p := by exact_mod_cast h19
    unfold f
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 19/18),
      div_le_iff₀ (by linarith : 0 < (p : ℚ) - 1)]
    linarith
  have hf (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ f p := by
    have h1 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) (by norm_num)
  have ht : (∏ p ∈ n.primeFactors, f p) < (3 / (19/18)^7 : ℚ) := by
    calc
      _ ≤ ∏ p ∈ n.primeFactors ∩ S, f p :=
        prod_le_prod_of_subset_of_le_one inter_subset_left hf
          (fun p hp h' => hhi p hp (fun hS => h' (mem_inter.mpr ⟨hp,hS⟩)))
      _ ≤ ∏ p ∈ S, f p :=
        prod_le_prod_of_subset_of_one_le inter_subset_right
          (fun p hp => hf p (mem_inter.mp hp).1) (fun p hp _ => hlo p hp)
      _ < _ := by norm_num [S, f, prod_insert]
  unfold f at ht
  rw [prod_div_distrib, prod_const, div_lt_iff₀ (by positivity)] at ht
  have hσ := sigma_ratio_le_prod hn
  have heq : σ 1 n = k * n := h.2
  rw [heq, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast hn.pos.ne')] at hσ
  exact hσ.trans_lt ht

private theorem scale (d : ℕ) (hd : 1 ≤ d) :
    (3 / (19/18)^7 : ℚ) * (19/18 : ℚ)^(7 + 20 * (d - 1)) ≤ 3^d := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hd
  rw [ht, Nat.add_sub_cancel_left, pow_add, pow_mul, pow_add 3]
  have h : ((19/18 : ℚ)^20)^t ≤ (3 : ℚ)^t :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  linarith

/-- Each extra factor of the odd multiplier, counted with multiplicity,
requires at least twenty more places in this lower bound. -/
theorem width_lower {k n : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hn : Odd n)
    (h : Nat.IsPerfectFor n 1 k) :
    8 + 20 * ((∑ p ∈ k.primeFactors, k.factorization p) - 1) ≤ n.primeFactors.card := by
  let d := ∑ p ∈ k.primeFactors, k.factorization p
  have hd : 1 ≤ d := by
    obtain ⟨p,hp,hdv⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hdv,ho.pos.ne'⟩
    exact (hp.factorization_pos_of_dvd ho.pos.ne' hdv).trans_le
      (single_le_sum (f := k.factorization) (fun i _ => Nat.zero_le _) hmem)
  have hk3 : 3^d ≤ k := by
    calc
      _ = ∏ p ∈ k.primeFactors, 3^k.factorization p :=
        (prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ k.primeFactors, p^k.factorization p := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have htwo := (Nat.prime_of_mem_primeFactors hp).two_le
        exact Nat.pow_le_pow_left (by rw [Nat.odd_iff] at hodd; omega) _
      _ = k := (Nat.prod_primeFactors_pow_factorization ho.pos.ne').symm
  by_contra! hsmall
  have hle : n.primeFactors.card ≤ 7 + 20 * (d-1) := by unfold d; omega
  apply (rate hn h).not_ge
  calc
    _ ≤ (3 / (19/18)^7 : ℚ) * (19/18 : ℚ)^(7 + 20 * (d-1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hle) (by positivity)
    _ ≤ (3 : ℚ)^d := scale d hd
    _ ≤ k := by exact_mod_cast hk3

private theorem multiplier_count (k : ℕ) :
    (∑ p ∈ k.primeFactors.filter (fun p => p % 3 = 1), k.factorization p) +
    k.factorization 3 ≤ ∑ p ∈ k.primeFactors, k.factorization p := by
  have he : (∑ p ∈ k.primeFactors, if p = 3 then k.factorization p else 0) =
      k.factorization 3 := by
    rw [sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h).symm
  rw [← he, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases h : p = 3
  · subst p
    simp
  · simp only [if_neg h, add_zero]
    split <;> omega

/-- Write r for the number of distinct primes. The three exceptional
contributions together must strictly exceed 9(r-7), uniformly in k. -/
theorem excess_bound {k n : ℕ} (hk : 3 ≤ k) (ho : Odd k)
    (hn : Nat.IsPerfectFor n 1 k) (hodd : Odd n) (hs : IsSquare n) :
    9 * (n.primeFactors.card - 7) <
      20 * (n.factorization 3 - 2) +
      25 * (∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 1), (n.factorization p - 2)) +
      10 * (n.primeFactors.filter (fun p => p % 3 = 2 ∧ ¬ 3 ∣ n.factorization p + 1 ∧
        ¬ ∃ q ∈ (σ 1 (p ^ n.factorization p)).primeFactors, q % 3 = 1)).card := by
  have hu := width_bound ho.pos.ne' hn hs
  have hl := width_lower hk ho hodd hn
  have hm := multiplier_count k
  omega

/-- In particular, no odd square of a squarefree integer is k-perfect
for odd k at least three. -/
theorem fourth_power_factor {k n : ℕ} (hk : 3 ≤ k) (ho : Odd k)
    (hn : Nat.IsPerfectFor n 1 k) (hodd : Odd n) (hs : IsSquare n) :
    ∃ p ∈ n.primeFactors, 4 ≤ n.factorization p := by
  by_contra! h
  have h2 (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p = 2 := by
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.1.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    have hlt := h p hp
    obtain ⟨a,ha⟩ := hs
    rw [ha, ← pow_two, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hpos hlt ⊢
    omega
  have h3 : n.factorization 3 ≤ 2 := by
    by_cases hmem : 3 ∈ n.primeFactors
    · exact (h2 _ hmem).le
    · have hzero : n.factorization 3 = 0 := Finsupp.notMem_support_iff.mp hmem
      omega
  have hsum : (∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 1),
      (n.factorization p - 2)) = 0 :=
    sum_eq_zero fun p hp => by rw [h2 p (mem_filter.mp hp).1, Nat.sub_self]
  have hbad : n.primeFactors.filter (fun p => p % 3 = 2 ∧ ¬ 3 ∣ n.factorization p + 1 ∧
      ¬ ∃ q ∈ (σ 1 (p ^ n.factorization p)).primeFactors, q % 3 = 1) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro p hp hh
    exact hh.2.1 (by rw [h2 p hp])
  have he := excess_bound hk ho hn hodd hs
  rw [hsum,hbad,card_empty] at he
  omega

open Filter
open scoped Topology

/- The argument below adapts the fixed-width proof by grp06. Using an
ultrafilter and odd local sums lets us keep the constant coordinates
in the limit and dispense with induction on the number of primes.
The factorization of abundancy also follows physbuzz, PR 12742.
Chen and Luo, Bounds for odd k-perfect numbers, Theorem 1,
https://doi.org/10.1017/S0004972711002462. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos1053.erdos_1053.variants.guy.R1.H2.R1.H1.lean#L22-L322 (via LTS Wiki)

private theorem constant_or_large (U : Ultrafilter ℕ) (u : ℕ → ℕ) :
    (∃ c, ∀ᶠ m in U, u m = c) ∨ Tendsto u U atTop := by
  by_cases h : ∃ c, ∃ᶠ m in U, u m = c
  · obtain ⟨c,hc⟩ := h
    exact Or.inl ⟨c,hc.eventually⟩
  right
  apply tendsto_atTop.2
  intro b
  have hb : ∀ᶠ m in U, ∀ c ∈ range b, u m ≠ c :=
    (Filter.eventually_all_finset (range b)).2
      (fun c _ => Filter.not_frequently.mp (fun hc => h ⟨c, hc⟩))
  filter_upwards [hb] with m hm
  exact le_of_not_gt fun hlt => hm (u m) (mem_range.mpr hlt) rfl

private theorem ratio_closed {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (σ 1 (p^a) : ℝ) / (p : ℝ)^a = ((p : ℝ) - ((p : ℝ)^a)⁻¹) / ((p : ℝ) - 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpow := (pow_pos hp0 a).ne'
  simp only [sigma_one_apply_prime_pow hp, Nat.cast_sum, Nat.cast_pow]
  apply (div_eq_div_iff hpow (sub_pos.mpr hp1).ne').2
  rw [geom_sum_mul, pow_succ, sub_mul, inv_mul_cancel₀ hpow, mul_comm ((p : ℝ)^a)]

private theorem ratio_bounds {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    1 < (σ 1 (p^a) : ℝ) / (p : ℝ)^a ∧
    (σ 1 (p^a) : ℝ) / (p : ℝ)^a ≤ 1 + ((p : ℝ) - 1)⁻¹ := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hi := inv_lt_one_of_one_lt₀ (one_lt_pow₀ h ha.ne')
  rw [ratio_closed hp, lt_div_iff₀ (sub_pos.mpr h), one_mul,
    div_le_iff₀ (sub_pos.mpr h), add_mul, one_mul, inv_mul_cancel₀ (sub_pos.mpr h).ne']
  constructor
  · linarith
  · linarith [inv_nonneg.mpr (pow_pos (zero_lt_one.trans h) a).le]

/-- Each limiting local ratio has an odd numerator. If its denominator
is odd, the limit is a lower bound along the ultrafilter, with equality
only when the prime power has stabilized at the denominator. -/
private theorem local_limit (U : Ultrafilter ℕ) (p a : ℕ → ℕ)
    (hp : ∀ m, (p m).Prime) (ho : ∀ m, Odd (p m)) (ha : ∀ m, 0 < a m)
    (hs : ∀ m, Odd (σ 1 ((p m)^(a m)))) :
    ∃ b d : ℕ, Odd b ∧ 0 < d ∧
      Tendsto (fun m => (σ 1 (p m ^ a m) : ℝ) / (p m : ℝ)^a m) U (𝓝 ((b : ℝ) / d)) ∧
      (Odd d → ∀ᶠ m in U, (b : ℝ) / d ≤ (σ 1 (p m ^ a m) : ℝ) / (p m : ℝ)^a m ∧
        ((b : ℝ) / d = (σ 1 (p m ^ a m) : ℝ) / (p m : ℝ)^a m → p m ^ a m = d)) := by
  rcases constant_or_large U p with ⟨q,hq⟩ | hlarge
  · obtain ⟨m,hm⟩ := hq.exists
    have hprime : q.Prime := hm ▸ hp m
    have hodd : Odd q := hm ▸ ho m
    rcases constant_or_large U a with ⟨e,he⟩ | htop
    · obtain ⟨j,hj,hj'⟩ := (hq.and he).exists
      have hb := hs j
      rw [hj,hj'] at hb
      refine ⟨σ 1 (q^e), q^e, hb, pow_pos hprime.pos _, ?_, ?_⟩
      · apply tendsto_const_nhds.congr'
        filter_upwards [hq,he] with i hi hi'
        simp [hi,hi']
      · intro _
        filter_upwards [hq,he] with i hi hi'
        simp [hi,hi']
    · have hq1 : (1 : ℝ) < q := by exact_mod_cast hprime.one_lt
      have hpow : Tendsto (fun m => (q : ℝ)^a m) U atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hq1).comp htop
      refine ⟨q,q-1,hodd,Nat.sub_pos_of_lt hprime.one_lt,?_,
        fun h => (Nat.not_even_iff_odd.mpr h (hodd.tsub_odd odd_one)).elim⟩
      rw [Nat.cast_sub hprime.one_lt.le, Nat.cast_one]
      have ht : Tendsto (fun m => ((q : ℝ) - ((q : ℝ)^a m)⁻¹) / ((q : ℝ) - 1))
          U (𝓝 ((q : ℝ) / ((q : ℝ) - 1))) := by
        simpa only [sub_zero, Pi.inv_apply] using
          ((tendsto_const_nhds (x := (q : ℝ))).sub hpow.inv_tendsto_atTop).div_const ((q : ℝ) - 1)
      apply ht.congr'
      filter_upwards [hq] with i hi
      rw [hi, ratio_closed hprime]
  · have hcast : Tendsto (fun m => (p m : ℝ)) U atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp hlarge
    have hsub : Tendsto (fun m => (p m : ℝ) - 1) U atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ) hcast
    have hupper : Tendsto (fun m => 1 + ((p m : ℝ) - 1)⁻¹) U (𝓝 1) := by
      simpa only [add_zero, Pi.inv_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add hsub.inv_tendsto_atTop
    refine ⟨1,1,by decide,by decide,?_,?_⟩
    · simp only [Nat.cast_one, div_one]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun m => (ratio_bounds (hp m) (ha m)).1.le) (fun m => (ratio_bounds (hp m) (ha m)).2)
    · intro _
      simp only [Nat.cast_one, div_one]
      exact Eventually.of_forall fun m =>
        ⟨(ratio_bounds (hp m) (ha m)).1.le,fun h => ((ratio_bounds (hp m) (ha m)).1.ne h).elim⟩

private theorem finite_width (k r : ℕ) (hk : Odd k) :
    {n : ℕ | Nat.IsPerfectFor n 1 k ∧ Odd n ∧ n.primeFactors.card = r}.Finite := by
  classical
  by_contra hf
  let e := Set.Infinite.natEmbedding
    {n : ℕ | Nat.IsPerfectFor n 1 k ∧ Odd n ∧ n.primeFactors.card = r} hf
  let n (m : ℕ) := (e m).1
  have hn (m : ℕ) : Nat.IsPerfectFor (n m) 1 k ∧ Odd (n m) ∧ (n m).primeFactors.card = r :=
    (e m).2
  let E (m : ℕ) : Fin r ≃ (n m).primeFactors :=
    (Finset.equivFinOfCardEq (hn m).2.2).symm
  let p (i : Fin r) (m : ℕ) := (E m i).1
  let a (i : Fin r) (m : ℕ) := (n m).factorization (p i m)
  have hp (i : Fin r) (m : ℕ) : (p i m).Prime := Nat.prime_of_mem_primeFactors (E m i).2
  have hd (i : Fin r) (m : ℕ) : p i m ∣ n m := Nat.dvd_of_mem_primeFactors (E m i).2
  have ho (i : Fin r) (m : ℕ) : Odd (p i m) := (hn m).2.1.of_dvd_nat (hd i m)
  have ha (i : Fin r) (m : ℕ) : 0 < a i m :=
    (hp i m).factorization_pos_of_dvd (hn m).1.1.ne' (hd i m)
  have hnum (m : ℕ) : (∏ i, σ 1 (p i m ^ a i m)) = k * n m := by
    calc
      _ = ∏ q : (n m).primeFactors, σ 1 (q.val ^ (n m).factorization q.val) :=
        (E m).prod_comp (fun q => σ 1 (q.val ^ (n m).factorization q.val))
      _ = ∏ q ∈ (n m).primeFactors, σ 1 (q ^ (n m).factorization q) :=
        Finset.prod_coe_sort _ (fun q => σ 1 (q ^ (n m).factorization q))
      _ = σ 1 (n m) := by
        rw [sigma_one_apply (n m), Nat.sum_divisors (hn m).1.1.ne']
        exact prod_congr rfl fun q hq => sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)
      _ = _ := (hn m).1.2
  have hden (m : ℕ) : (∏ i, p i m ^ a i m) = n m := by
    calc
      _ = ∏ q : (n m).primeFactors, q.val ^ (n m).factorization q.val :=
        (E m).prod_comp (fun q => q.val ^ (n m).factorization q.val)
      _ = _ := (Nat.prod_primeFactors_coe_pow_factorization (hn m).1.1.ne').symm
  have hs (i : Fin r) (m : ℕ) : Odd (σ 1 (p i m ^ a i m)) := by
    apply (hk.mul (hn m).2.1).of_dvd_nat
    rw [← hnum m]
    exact dvd_prod_of_mem _ (mem_univ i)
  let R (i : Fin r) (m : ℕ) := (σ 1 (p i m ^ a i m) : ℝ) / (p i m : ℝ)^a i m
  have hR (m : ℕ) : (∏ i, R i m) = k := by
    have hm : (n m : ℝ) ≠ 0 := by exact_mod_cast (hn m).1.1.ne'
    simp only [R, prod_div_distrib, ← Nat.cast_pow, ← Nat.cast_prod, hnum, hden,
      Nat.cast_mul, mul_div_cancel_right₀ _ hm]
  let U := Ultrafilter.of (atTop : Filter ℕ)
  choose b d hb hpos hlim hlo using fun i => local_limit U (p i) (a i) (hp i) (ho i) (ha i) (hs i)
  have hprod : (∏ i, (b i : ℝ) / d i) = k := by
    have ht : Tendsto (fun m => ∏ i, R i m) U (𝓝 (∏ i, (b i : ℝ) / d i)) :=
      tendsto_finsetProd univ (fun i _ => hlim i)
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hR m).symm))
  have hdodd (i : Fin r) : Odd (d i) := by
    have hden0 : ((∏ j, d j : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (CanonicallyOrderedAdd.prod_pos.mpr fun j _ => hpos j).ne'
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, div_eq_iff hden0] at hprod
    have heq : (∏ j, b j) = k * ∏ j, d j := by exact_mod_cast hprod
    have hbodd : Odd (∏ j, b j) :=
      prod_induction b Odd (fun _ _ h₁ h₂ => h₁.mul h₂) odd_one (fun j _ => hb j)
    apply hbodd.of_dvd_nat
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) _
  have hfix : ∀ᶠ m in U, n m = ∏ i, d i := by
    filter_upwards [Filter.eventually_all.mpr (fun i => hlo i (hdodd i))] with m hm
    rw [← hden m]
    apply prod_congr rfl
    intro i hi
    apply (hm i).2
    apply (hm i).1.eq_or_lt.resolve_right
    intro hlt
    have hpos' (j : Fin r) : 0 < (b j : ℝ) / d j :=
      div_pos (by exact_mod_cast (hb j).pos) (by exact_mod_cast hpos j)
    have hlt' : (∏ j, (b j : ℝ) / d j) < ∏ j, R j m :=
      prod_lt_prod (fun j _ => hpos' j) (fun j _ => (hm j).1) ⟨i,hi,hlt⟩
    rw [hR, hprod] at hlt'
    exact lt_irrefl _ hlt'
  obtain ⟨i,hi⟩ := hfix.exists
  have hgt : ∀ᶠ j in U, i < j := (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le _)
  obtain ⟨j,hj,hij⟩ := (hfix.and hgt).exists
  exact hij.ne (e.injective (Subtype.ext (hi.trans hj.symm)))

/-- Bound the exponent of 3 only when its excess is large relative to
the number of distinct primes. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∃ A : ℕ, ∀ n : ℕ,
    Nat.IsPerfectFor n 1 k → Odd n → IsSquare n →
    3 * (n.primeFactors.card - 7) < 20 * (n.factorization 3 - 2) →
    n.factorization 3 ≤ A

/-- Bound the total excess over exponent two at primes congruent to
one, in the case where this contribution is large. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∃ B : ℕ, ∀ n : ℕ,
    Nat.IsPerfectFor n 1 k → Odd n → IsSquare n →
    let b := ∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 1), (n.factorization p - 2)
    3 * (n.primeFactors.card - 7) < 25 * b → b ≤ B

/-- Bound the count of exceptional primes congruent to two, only when
they form a large part of the support. Their exponents are unrestricted
apart from the displayed local conditions. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∃ C : ℕ, ∀ n : ℕ,
    Nat.IsPerfectFor n 1 k → Odd n → IsSquare n →
    let c := (n.primeFactors.filter (fun p => p % 3 = 2 ∧ ¬ 3 ∣ n.factorization p + 1 ∧
      ¬ ∃ q ∈ (σ 1 (p ^ n.factorization p)).primeFactors, q % 3 = 1)).card
    3 * (n.primeFactors.card - 7) < 10 * c → c ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1.H3 := by
  intro h1 h2 h3 k hk ho
  obtain ⟨A,ha⟩ := h1 k hk ho
  obtain ⟨B,hb⟩ := h2 k hk ho
  obtain ⟨C,hc⟩ := h3 k hk ho
  let M := 7 + max (20 * A) (max (25 * B) (10 * C)) / 3
  apply (Set.finite_iUnion (fun j : Fin (M + 1) => finite_width k j.val ho)).subset
  rintro n ⟨hn,hodd,hs⟩
  have he := excess_bound hk ho hn hodd hs
  specialize ha n hn hodd hs
  specialize hb n hn hodd hs
  specialize hc n hn hodd hs
  dsimp only at hb hc
  have hle : n.primeFactors.card ≤ M := by unfold M; omega
  exact Set.mem_iUnion.mpr ⟨⟨_,Nat.lt_succ_of_le hle⟩,hn,hodd,rfl⟩

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R2
