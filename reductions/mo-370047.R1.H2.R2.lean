import OMAReductions.R_mo_370047_R1

-- Reduction mo-370047.R1.H2.R2 of step mo-370047.R1.H2
-- Credit: @Ethant35

namespace OMA.R_mo_370047_R1_H2_R2

open ArithmeticFunction Finset

/-!
Write y = σ(x²). Two independent obstructions to an odd solution are proved here.

* The rational product for y/(xσ(x)) has a telescoping majorant along odd
  primes. Its value is below 6/5, and below 1152/1001 if 3 does not divide y.
  Comparing with σ(y)/y bounds the number of distinct prime divisors of y.
* If p occurs to exponent one in x = pm, the factor p²+p+1 cannot supply
  p in its own divisor sum. On adjoining z = σ(m²), any factor supplying p
  comes from a prime q of z. If f is the exponent of q in z, the exponent
  a of q in p²+p+1 satisfies a < 2f+2, and p < z⁴. Thus each fixed odd m
  gives a finite search even with no bound on p. The checked tables below
  exclude every such product with m ≤ 201.

These give four remaining cases, split by the small primes of y and
squarefreeness of x. The final case requires at least 33 different primes.
-/

def H1 : Prop :=
  ∀ x : ℕ, Odd x → 1 < x → ¬ IsSquare x → ¬ x.Prime →
    (∀ p m : ℕ, x = p*m → p.Prime → ¬ p ∣ m → 201 < m ∧ p < (sigma 1 (m^2))^4) →
    let y := sigma 1 (x^2)
    ¬ IsSquare y → sigma 1 y < 2*y → 3 ∣ y →
    3 ≤ y.primeFactors.card → sigma 1 y ≠ 2*x*sigma 1 x

def H2 : Prop :=
  ∀ x : ℕ, Odd x → 1 < x → ¬ IsSquare x → ¬ x.Prime →
    (∀ p m : ℕ, x = p*m → p.Prime → ¬ p ∣ m → 201 < m ∧ p < (sigma 1 (m^2))^4) →
    let y := sigma 1 (x^2)
    ¬ IsSquare y → sigma 1 y < 2*y → ¬ 3 ∣ y → 5 ∣ y →
    5 ≤ y.primeFactors.card → sigma 1 y ≠ 2*x*sigma 1 x

def H3 : Prop :=
  ∀ x : ℕ, Odd x → 1 < x → ¬ IsSquare x → ¬ x.Prime →
    (∀ p m : ℕ, x = p*m → p.Prime → ¬ p ∣ m → 201 < m ∧ p < (sigma 1 (m^2))^4) →
    let y := sigma 1 (x^2)
    ¬ IsSquare y → sigma 1 y < 2*y → ¬ 3 ∣ y → ¬ 5 ∣ y → ¬ Squarefree x →
    8 ≤ y.primeFactors.card → sigma 1 y ≠ 2*x*sigma 1 x

def H4 : Prop :=
  ∀ x : ℕ, Odd x → 1 < x → ¬ IsSquare x → ¬ x.Prime →
    (∀ p m : ℕ, x = p*m → p.Prime → ¬ p ∣ m → 201 < m ∧ p < (sigma 1 (m^2))^4) →
    let y := sigma 1 (x^2)
    ¬ IsSquare y → sigma 1 y < 2*y → ¬ 3 ∣ y → Squarefree x → (∀ q ∈ y.primeFactors, q % 3 = 1) →
    33 ≤ y.primeFactors.card → sigma 1 y ≠ 2*x*sigma 1 x

/-- The unnormalized factor for each prime power. -/
lemma sigma_prod_cast {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n : ℚ) =
      ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), (p : ℚ)^i := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]

lemma sigma_square_prod {n : ℕ} (hn : n ≠ 0) :
    sigma 1 (n^2) =
      ∏ p ∈ n.primeFactors, ∑ i ∈ range (2 * n.factorization p + 1), p^i := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hn),
    Nat.primeFactors_pow n (by decide : 2 ≠ 0), Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_one]

/-- The ratio is greatest at exponent one. The second bound applies from exponent two. -/
lemma local_ratio (p : ℚ) (hp : 2 ≤ p) (a : ℕ) (ha : 1 ≤ a) :
    let r := (∑ i ∈ range (2*a+1), p^i) / (p^a * ∑ i ∈ range (a+1), p^i)
    r ≤ 1 + 1/(p*(p+1)) ∧ (2 ≤ a → r ≤ 1 + 1/p^3) := by
  have h1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpow : p ≤ p^a := by
    simpa using pow_le_pow_right₀ h1.le ha
  have hs : 0 < ∑ i ∈ range (a+1), p^i := by
    exact sum_pos (fun i _ => pow_pos hp0 i) (nonempty_range_iff.mpr (by omega))
  intro r
  have hgen (b : ℚ) (hb : 0 < b)
      (h : (p^a - 1)*b ≤ p^a*(p^a*p - 1)) : r ≤ 1 + 1/b := by
    dsimp only [r]
    rw [div_le_iff₀ (mul_pos (pow_pos hp0 _) hs), ← mul_le_mul_iff_left₀ (sub_pos.mpr h1)]
    rw [geom_sum_mul, mul_assoc, mul_assoc, geom_sum_mul]
    rw [pow_succ, pow_succ, mul_comm 2 a, pow_mul]
    field_simp
    nlinarith only [h]
  constructor
  · apply hgen _ (by positivity)
    have hpa : 0 ≤ p*p^a-p-1 := by nlinarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpow) hpa]
  · intro ha2
    apply hgen _ (by positivity)
    have hp2 := pow_le_pow_right₀ h1.le ha2
    have haux : 0 ≤ (p^a - p^2)*(p*p^a-1) := by
      apply mul_nonneg (sub_nonneg.mpr hp2)
      nlinarith
    nlinarith only [haux, mul_nonneg (sq_nonneg p) (sub_nonneg.mpr h1.le)]

/-- A telescoping majorant along any increasing list of odd integers. -/
lemma tail_product (s : Finset ℕ) (m : ℕ) (hm : 2 ≤ m)
    (h : ∀ p ∈ s, m ≤ p ∧ Odd p) :
    (∏ p ∈ s, (1 + 1 / ((p : ℚ) * (p+1)))) ≤
      (2*(m : ℚ)-1)/(2*(m : ℚ)-2) := by
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    by_cases hs : s.Nonempty
    · let p := s.min' hs
      have hp : p ∈ s := s.min'_mem hs
      obtain ⟨hmp, hop⟩ := h p hp
      have hmp' : (m : ℚ) ≤ p := by exact_mod_cast hmp
      have hrest := ih (s.erase p) (erase_ssubset hp) (p+2) (by omega) (by
        intro q hq
        obtain ⟨hneq, hq'⟩ := mem_erase.mp hq
        have hle : p ≤ q := s.min'_le q hq'
        have hoq := (h q hq').2
        exact ⟨by obtain ⟨u,hu⟩ := hop; obtain ⟨v,hv⟩ := hoq; omega, hoq⟩)
      rw [← mul_prod_erase _ _ hp]
      refine (mul_le_mul_of_nonneg_left hrest (by positivity)).trans ?_
      push_cast
      have hpp : (2 : ℚ) ≤ p := hm'.trans hmp'
      calc
        _ ≤ (2*(p : ℚ)-1)/(2*(p : ℚ)-2) := by
          have hsub : 0 < 2*(p : ℚ)-2 := by linarith
          have hsub' : 0 < 2*((p : ℚ)+2)-2 := by linarith
          have hpos : (0 : ℚ) < p := by linarith
          have hp1 : 0 < (p : ℚ)-1 := by linarith
          have hp2 : 0 < (p : ℚ)+2-1 := by linarith
          field_simp
          nlinarith
        _ ≤ _ := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
    · rw [not_nonempty_iff_eq_empty.mp hs, prod_empty, one_le_div (by linarith)]
      linarith

lemma pos_factor {x p : ℕ} (hp : p ∈ x.primeFactors) : 1 ≤ x.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)

lemma prime_ge_three {x p : ℕ} (hx : Odd x) (hp : p ∈ x.primeFactors) : 3 ≤ p := by
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  have ho := hx.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨t,ht⟩ := ho
  omega

/-- Separate finitely many local estimates, then sum the remaining cost by telescoping. -/
lemma ratio_bound {x : ℕ} (hx : Odd x) (m : ℕ) (hm : 2 ≤ m)
    (s b : Finset ℕ)
    (hs : ∀ p ∈ x.primeFactors, p < m → p ∈ s)
    (hb : ∀ p ∈ x.primeFactors, p ∈ b → 2 ≤ x.factorization p) :
    (sigma 1 (x^2) : ℚ) / ((x : ℚ) * sigma 1 x) ≤
      (∏ p ∈ s, (1 + 1 / (if p ∈ b then (p : ℚ)^3 else (p : ℚ)*(p+1)))) *
      ((2*(m : ℚ)-1)/(2*(m : ℚ)-2)) := by
  let f := fun p : ℕ =>
    (∑ i ∈ range (2*x.factorization p+1), (p : ℚ)^i) /
    ((p : ℚ)^x.factorization p * ∑ i ∈ range (x.factorization p+1), (p : ℚ)^i)
  have hprod : (sigma 1 (x^2) : ℚ) / ((x : ℚ) * sigma 1 x) =
      ∏ p ∈ x.primeFactors, f p := by
    rw [sigma_square_prod hx.pos.ne', sigma_prod_cast hx.pos.ne']
    conv_lhs => rhs; lhs; rw [Nat.prod_primeFactors_pow_factorization hx.pos.ne']
    simp only [f, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow,
      prod_div_distrib, prod_mul_distrib]
  have hnon : ∀ p, 0 ≤ f p := by
    intro p
    dsimp only [f]
    positivity
  have hlocal (p : ℕ) (hp : p ∈ x.primeFactors) :=
    local_ratio (p : ℚ) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
      _ (pos_factor hp)
  let g := fun p : ℕ => (1 + 1 / (if p ∈ b then (p : ℚ)^3 else (p : ℚ)*(p+1)))
  have hg (p : ℕ) : 1 ≤ g p := by dsimp only [g]; split <;> exact le_add_of_nonneg_right (by positivity)
  rw [hprod, ← prod_filter_mul_prod_filter_not _ (fun p => p < m)]
  apply mul_le_mul _ _ (prod_nonneg fun p _ => hnon p)
    (prod_nonneg (f := g) (fun p _ => zero_le_one.trans (hg p)))
  · refine (prod_le_prod (s := x.primeFactors.filter (fun p => p < m)) (g := g)
      (fun p _ => hnon p) ?_).trans ?_
    · intro p hp
      have hmem := (mem_filter.mp hp).1
      dsimp only [g]
      split
      · rename_i hpb
        exact (hlocal p hmem).2 (hb p hmem hpb)
      · exact (hlocal p hmem).1
    · apply prod_le_prod_of_subset_of_one_le _ (fun p _ => zero_le_one.trans (hg p))
        (fun p _ _ => hg p)
      intro p hp
      exact hs p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  · refine le_trans ?_ (tail_product (x.primeFactors.filter (fun p => ¬ p < m)) m hm ?_)
    · refine prod_le_prod (fun p _ => hnon p) ?_
      intro p hp
      exact (hlocal p (mem_filter.mp hp).1).1
    · intro p hp
      obtain ⟨hp,hge⟩ := mem_filter.mp hp
      exact ⟨le_of_not_gt hge, hx.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩

lemma odd_ratio {x : ℕ} (hx : Odd x) :
    (sigma 1 (x^2) : ℚ) / ((x : ℚ)*sigma 1 x) < 6/5 := by
  refine lt_of_le_of_lt (ratio_bound hx 11 (by decide) {3,5,7} ∅ ?_ (by simp)) ?_
  · intro p hp hlt
    have hge := prime_ge_three hx hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    interval_cases p <;> first | decide | contradiction
  · decide +kernel

lemma away_three_ratio {x : ℕ} (hx : Odd x) (h3 : ¬ 3 ∣ x) :
    (sigma 1 (x^2) : ℚ) / ((x : ℚ)*sigma 1 x) ≤ 9/8 := by
  refine (ratio_bound hx 5 (by decide) ∅ ∅ ?_ (by simp)).trans (by decide +kernel)
  intro p hp hlt
  have hge := prime_ge_three hx hp
  obtain ⟨z,hz⟩ := hx.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  obtain rfl : p = 3 := by omega
  exact (h3 (Nat.dvd_of_mem_primeFactors hp)).elim

/-- A uniform prime-factor bound, with credit for a multiplicative template. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H2.R1.H2.R1.H1.lean#L3060-L3095 (via LTS Wiki)
lemma abundancy_cap {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n : ℚ) / n ≤ ∏ p ∈ n.primeFactors, (p : ℚ) / (p - 1 : ℚ) := by
  rw [sigma_prod_cast hn]
  conv_lhs => rhs; rw [Nat.prod_primeFactors_pow_factorization hn]
  simp only [Nat.cast_prod, Nat.cast_pow, ← prod_div_distrib]
  refine prod_le_prod (fun p _ => by positivity) ?_
  intro p hp
  have hpq : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq),
    geom_sum_mul, pow_succ]
  linarith

/-- Bound a product by replacing the exceptional small factors and using one ceiling on the rest. -/
lemma product_cap (s t : Finset ℕ) (k m : ℕ) (hk : 1 < k) (hc : s.card ≤ m)
    (hs : ∀ p ∈ s, 1 < p ∧ (p < k → p ∈ t))
    (ht : ∀ p ∈ t, 1 < p ∧ p ≤ k) :
    (∏ p ∈ s, (p : ℚ) / (p - 1 : ℚ)) ≤
      ((k : ℚ) / (k - 1 : ℚ))^m *
        ∏ p ∈ t, ((p : ℚ) / (p - 1 : ℚ)) / ((k : ℚ) / (k - 1 : ℚ)) := by
  let f (p : ℕ) : ℚ := (p : ℚ) / (p - 1 : ℚ)
  have hdec (p q : ℕ) (hp : 1 < p) (hpq : p ≤ q) : f q ≤ f p := by
    have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    dsimp only [f]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hf (p : ℕ) (hp : 1 < p) : 1 ≤ f p := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    exact (one_le_div (by linarith : (0 : ℚ) < p - 1)).mpr (by linarith)
  have hk1 := hf k hk
  have hk0 : 0 < f k := zero_lt_one.trans_le hk1
  let g := fun p => if p ∈ t then f p / f k else 1
  have hg (p : ℕ) : 1 ≤ g p := by
    dsimp only [g]
    split
    · rename_i hp
      exact (one_le_div hk0).mpr (hdec _ _ (ht p hp).1 (ht p hp).2)
    · exact le_rfl
  have hsub : (∏ p ∈ s, g p) ≤ ∏ p ∈ t, f p / f k := by
    have h := prod_le_prod_of_subset_of_one_le (f := g) (inter_subset_right (s₁ := s) (s₂ := t))
      (fun p _ => zero_le_one.trans (hg p)) (fun p _ _ => hg p)
    rw [show (∏ p ∈ s, g p) = ∏ p ∈ s ∩ t, g p by
      rw [eq_comm]
      apply prod_subset inter_subset_left
      intro p hp hpt
      have hm : p ∉ t := fun ht' => hpt (mem_inter.mpr ⟨hp,ht'⟩)
      simp [g,hm]]
    exact h.trans_eq (prod_congr rfl (fun p hp => if_pos hp))
  calc
    _ ≤ ∏ p ∈ s, f k * g p := by
      refine prod_le_prod (fun p hp => zero_le_one.trans (hf p (hs p hp).1)) ?_
      intro p hp
      dsimp only [g]
      split
      · exact le_of_eq (mul_div_cancel₀ (f p) hk0.ne').symm
      · rename_i hpt
        rw [mul_one]
        exact hdec _ _ hk (le_of_not_gt (fun hlt => hpt ((hs p hp).2 hlt)))
    _ = f k ^ s.card * ∏ p ∈ s, g p := by rw [prod_mul_distrib, prod_const]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hk1 hc) hsub
      (prod_nonneg fun p _ => zero_le_one.trans (hg p)) (pow_nonneg hk0.le _)

/-- In the absence of 3 in the output, every input prime congruent to 1 modulo 3
must occur at least twice. -/
lemma exponent_two {x p : ℕ} (hx : Odd x) (h3 : ¬ 3 ∣ sigma 1 (x^2))
    (hp : p ∈ x.primeFactors) (hmod : p % 3 = 1) : 2 ≤ x.factorization p := by
  have hpos := pos_factor hp
  by_contra! hlt
  have h1 : x.factorization p = 1 := by omega
  apply h3
  rw [sigma_square_prod hx.pos.ne']
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hp)
  rw [h1]
  norm_num [sum_range_succ]
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.add_mod 1 p, Nat.pow_mod, hmod]

/-- A larger cutoff is needed to exclude four prime divisors when the output is prime to 3. -/
lemma sharp_ratio {x : ℕ} (hx : Odd x) (h3 : ¬ 3 ∣ sigma 1 (x^2)) :
    (sigma 1 (x^2) : ℚ) / ((x : ℚ)*sigma 1 x) < 1152/1001 := by
  let s : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53}
  let b : Finset ℕ := {7,13,19,31,37,43}
  have hs : ∀ p ∈ x.primeFactors, p < 59 → p ∈ s := by
    intro p hp hlt
    have htest : ∀ q ∈ range 59, q.Prime → 3 ≤ q → q ∈ s := by
      dsimp only [s]
      decide +kernel
    exact htest p (mem_range.mpr hlt) (Nat.prime_of_mem_primeFactors hp) (prime_ge_three hx hp)
  have hb : ∀ p ∈ x.primeFactors, p ∈ b → 2 ≤ x.factorization p := by
    intro p hp hpb
    have htest : ∀ q ∈ b, q % 3 = 1 := by dsimp only [b]; decide +kernel
    exact exponent_two hx h3 hp (htest p hpb)
  refine (ratio_bound hx 59 (by decide) s b hs hb).trans_lt ?_
  dsimp only [s,b]
  decide +kernel

lemma output_lower {x : ℕ} (hx : Odd x)
    (he : sigma 1 (sigma 1 (x^2)) = 2*x*sigma 1 x)
    (a : ℚ) (ha : 0 < a)
    (hr : (sigma 1 (x^2) : ℚ) / ((x : ℚ)*sigma 1 x) < 2/a) :
    a < (sigma 1 (sigma 1 (x^2)) : ℚ) / sigma 1 (x^2) := by
  have ho := OMA.R_mo_370047_R1.sigma_sq_odd hx
  have hs : (0 : ℚ) < sigma 1 x := by
    have aux : 0 < sigma 1 x := by
      rw [sigma_one_apply]
      exact sum_pos (fun i hi => Nat.pos_of_mem_divisors hi)
        ⟨1,Nat.one_mem_divisors.mpr hx.pos.ne'⟩
    exact_mod_cast aux
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx.pos
  rw [div_lt_div_iff₀ (mul_pos hx' hs) ha] at hr
  rw [he, lt_div_iff₀ (show (0 : ℚ) < sigma 1 (x^2) by exact_mod_cast ho.pos)]
  push_cast
  linarith

/-- When 3 does not divide the inner divisor sum, four prime factors cannot suffice. -/
lemma five_factors {x : ℕ} (hx : Odd x) (h3 : ¬ 3 ∣ sigma 1 (x^2))
    (he : sigma 1 (sigma 1 (x^2)) = 2*x*sigma 1 x) :
    5 ≤ (sigma 1 (x^2)).primeFactors.card := by
  let y := sigma 1 (x^2)
  have ho : Odd y := OMA.R_mo_370047_R1.sigma_sq_odd hx
  have hl := output_lower hx he (1001/576) (by norm_num)
    ((sharp_ratio hx h3).trans_le (by norm_num))
  by_contra! hlt
  have hs : ∀ p ∈ y.primeFactors, 1 < p ∧ (p < 13 → p ∈ ({5,7,11} : Finset ℕ)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp.one_lt,?_⟩
    intro hp13
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpge := prime_ge_three ho hp
    have htest : ∀ p ∈ range 13, p.Prime → 3 ≤ p → p ≠ 3 → p ∈ ({5,7,11} : Finset ℕ) := by
      decide +kernel
    exact htest p (mem_range.mpr hp13) hpp hpge hp3
  refine hl.not_ge ((abundancy_cap ho.pos.ne').trans ?_)
  refine (product_cap _ {5,7,11} 13 4 (by decide) (by unfold y; omega) hs (by decide +kernel)).trans ?_
  decide +kernel

/-- If 3 and 5 are absent then at least eight different primes are needed. -/
lemma eight_factors {x : ℕ} (hx : Odd x) (h3 : ¬ 3 ∣ sigma 1 (x^2))
    (h5 : ¬ 5 ∣ sigma 1 (x^2))
    (he : sigma 1 (sigma 1 (x^2)) = 2*x*sigma 1 x) :
    8 ≤ (sigma 1 (x^2)).primeFactors.card := by
  let y := sigma 1 (x^2)
  have ho : Odd y := OMA.R_mo_370047_R1.sigma_sq_odd hx
  have hl := output_lower hx he (1001/576) (by norm_num)
    ((sharp_ratio hx h3).trans_le (by norm_num))
  by_contra! hlt
  have hs : ∀ p ∈ y.primeFactors, 1 < p ∧
      (p < 29 → p ∈ ({7,11,13,17,19,23} : Finset ℕ)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp.one_lt,?_⟩
    intro hp29
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hp5 : p ≠ 5 := fun h => h5 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpge := prime_ge_three ho hp
    have htest : ∀ p ∈ range 29, p.Prime → 3 ≤ p → p ≠ 3 → p ≠ 5 →
        p ∈ ({7,11,13,17,19,23} : Finset ℕ) := by decide +kernel
    exact htest p (mem_range.mpr hp29) hpp hpge hp3 hp5
  refine hl.not_ge ((abundancy_cap ho.pos.ne').trans ?_)
  refine (product_cap _ {7,11,13,17,19,23} 29 7 (by decide) (by unfold y; omega)
    hs (by decide +kernel)).trans ?_
  decide +kernel

/-- A divisor of a geometric sum forces the corresponding power to be one. -/
lemma pow_one_of_geom {p t q : ℕ} (h : q ∣ ∑ i ∈ range t, p^i) :
    (p : ZMod q)^t = 1 := by
  have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr h
  push_cast at h0
  apply sub_eq_zero.mp
  rw [← geom_sum_mul, h0, zero_mul]

/-- When 3 divides the inner sum, a nontrivial factor of a third cyclotomic
value gives a prime at least 7. -/
lemma seven_factor {x : ℕ} (hx : Odd x) (h3 : 3 ∣ sigma 1 (x^2)) :
    ∃ q ∈ (sigma 1 (x^2)).primeFactors, 7 ≤ q := by
  have ho := OMA.R_mo_370047_R1.sigma_sq_odd hx
  rw [sigma_square_prod hx.pos.ne'] at h3
  obtain ⟨p,hp,hg⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3
  let a := x.factorization p
  have hpow : (p : ZMod 3)^(2*a+1) = 1 := pow_one_of_geom hg
  have hid : ∀ r : ℕ, (p : ZMod 3)^(2*r+1) = p := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2*(r+1)+1 = 2*r+1+2 by omega, pow_add, ih, ← pow_succ',
        show 2+1 = 3 by rfl, ZMod.pow_card]
  have hp1 : (p : ZMod 3) = 1 := (hid a).symm.trans hpow
  have hdiv : 3 ∣ 2*a+1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ 3).mpr hg
    push_cast at h0
    simp only [hp1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h0
    exact (ZMod.natCast_eq_zero_iff _ 3).mp h0
  have hmod : p % 3 = 1 := by
    simpa [ZMod.val_natCast, show (1 : ZMod 3).val = 1 by decide] using congrArg ZMod.val hp1
  have hp3 := prime_ge_three hx hp
  have hcyc : p^2 + p + 1 ∣ sigma 1 (x^2) := by
    rw [sigma_square_prod hx.pos.ne']
    refine dvd_trans ?_ (dvd_prod_of_mem _ hp)
    have hgeom : (∑ i ∈ range 3, p^i) ∣ ∑ i ∈ range (2*a+1), p^i := by
      rw [Nat.geomSum_eq (show 2 ≤ p by omega), Nat.geomSum_eq (show 2 ≤ p by omega)]
      exact Nat.div_dvd_div (Nat.sub_one_dvd_pow_sub_one p 3) (Nat.pow_sub_one_dvd_pow_sub_one p hdiv)
    simpa [sum_range_succ, add_comm, add_left_comm, add_assoc, a] using hgeom
  let u := p / 3
  have hu : 1 ≤ u := by unfold u; omega
  have hpu : p = 3*u+1 := by unfold u; omega
  have hu' : 3*u^2+3*u+1 ≠ 1 := by omega
  obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hu'
  have hd : q ∣ p^2+p+1 := by
    rw [show p^2+p+1 = 3*(3*u^2+3*u+1) by rw [hpu]; ring]
    exact dvd_mul_of_dvd_right hqu _
  have hqmem := Nat.mem_primeFactors.mpr ⟨hq, hd.trans hcyc, ho.pos.ne'⟩
  refine ⟨q,hqmem,?_⟩
  have hq3 := prime_ge_three ho hqmem
  have h3n : q ≠ 3 := by intro he; subst q; omega
  have h5n : q ≠ 5 := by
    intro he
    subst q
    have h0 := (ZMod.natCast_eq_zero_iff _ 5).mpr hd
    push_cast at h0
    exact (show ∀ z : ZMod 5, z^2+z+1 ≠ 0 by decide) _ h0
  obtain ⟨k,hk⟩ := ho.of_dvd_nat (hd.trans hcyc)
  omega

/-- If the input is a multiple of 3, then a geometric sum of odd length
in base 3 divides the output and avoids every prime below 11. -/
lemma eleven_factor {x : ℕ} (hx : Odd x) (h3 : 3 ∣ x) :
    ∃ q ∈ (sigma 1 (x^2)).primeFactors, 11 ≤ q := by
  have ho := OMA.R_mo_370047_R1.sigma_sq_odd hx
  have hp := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hx.pos.ne'⟩
  let a := x.factorization 3
  have ha : 1 ≤ a := pos_factor hp
  let g := ∑ i ∈ range (2*a+1), 3^i
  have hg : 3 ≤ g := by
    have h := single_le_sum (s := range (2*a+1)) (f := fun i => (3 : ℕ)^i)
      (fun _ _ => Nat.zero_le _) (show 1 ∈ range (2*a+1) by rw [mem_range]; omega)
    simpa [g] using h
  obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd (show g ≠ 1 by omega)
  have hd : q ∣ sigma 1 (x^2) := by
    rw [sigma_square_prod hx.pos.ne']
    exact hqg.trans (dvd_prod_of_mem _ hp)
  have hqmem := Nat.mem_primeFactors.mpr ⟨hq, hd, ho.pos.ne'⟩
  refine ⟨q,hqmem,?_⟩
  have hq3 := prime_ge_three ho hqmem
  have heq : (3 : ZMod q)^(2*a+1) = 1 := by
    simpa using (pow_one_of_geom (p := 3) (t := 2*a+1) hqg)
  rw [pow_succ, pow_mul] at heq
  have h9 : q ≠ 9 := by intro h; subst q; norm_num at hq
  have h3n : q ≠ 3 := by
    intro h
    subst q
    rw [show (3 : ZMod 3) = 0 by decide, mul_zero] at heq
    exact zero_ne_one heq
  have h5n : q ≠ 5 := by
    intro h
    subst q
    rw [← pow_mul, mul_comm 2 a, pow_mul] at heq
    exact (show ∀ z : ZMod 5, z^2*3 ≠ 1 by decide) _ heq
  have h7n : q ≠ 7 := by
    intro h
    subst q
    rw [← pow_mul, mul_comm 2 a, pow_mul] at heq
    exact (show ∀ z : ZMod 7, z^2*3 ≠ 1 by decide) _ heq
  obtain ⟨k,hk⟩ := ho.of_dvd_nat hd
  omega

lemma two_factor_upper {y u : ℕ} (hy : Odd y) (hu : 1 < u)
    (h : ∃ q ∈ y.primeFactors, u ≤ q) (hc : y.primeFactors.card ≤ 2) :
    (sigma 1 y : ℚ) / y ≤ (u : ℚ) / (u - 1 : ℚ) * (3/2) := by
  obtain ⟨q,hq,hqu⟩ := h
  refine (abundancy_cap hy.pos.ne').trans ?_
  rw [← mul_prod_erase _ _ hq]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · have hu' : (1 : ℚ) < u := by exact_mod_cast hu
    have hq' : (u : ℚ) ≤ q := by exact_mod_cast hqu
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have hc' : (y.primeFactors.erase q).card ≤ 1 := by rw [card_erase_of_mem hq]; omega
    refine (product_cap _ ∅ 3 1 (by decide) hc' ?_ (by simp)).trans (by decide +kernel)
    intro p hp
    have h3 := prime_ge_three hy (mem_of_mem_erase hp)
    exact ⟨by omega,fun hlt => (not_lt_of_ge h3 hlt).elim⟩
  · refine prod_nonneg ?_
    intro p hp
    have hp' : (1 : ℚ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).one_lt
    exact div_nonneg (by positivity) (by linarith)
  · have : (1 : ℚ) < u := by exact_mod_cast hu
    exact div_nonneg (by positivity) (by linarith)

lemma three_factors {x : ℕ} (hx : Odd x) (h3 : 3 ∣ sigma 1 (x^2))
    (he : sigma 1 (sigma 1 (x^2)) = 2*x*sigma 1 x) :
    3 ≤ (sigma 1 (x^2)).primeFactors.card := by
  have ho := OMA.R_mo_370047_R1.sigma_sq_odd hx
  by_contra! hlt
  by_cases h : 3 ∣ x
  · have hl := output_lower hx he (5/3) (by norm_num) ((odd_ratio hx).trans_le (by norm_num))
    exact hl.not_ge ((two_factor_upper ho (by decide : 1 < 11)
      (eleven_factor hx h) (by omega)).trans (by norm_num))
  · have hl := output_lower hx he (7/4) (by norm_num) ((away_three_ratio hx h).trans_lt (by norm_num))
    exact hl.not_ge ((two_factor_upper ho (by decide : 1 < 7)
      (seven_factor hx h3) (by omega)).trans (by norm_num))

/-- Odd congruent numbers are either equal or separated by at least twice the odd modulus. -/
lemma odd_mod_gap {p r q : ℕ} (hp : Odd p) (hr : Odd r) (hq : Odd q)
    (hm : q ≡ r [MOD p]) (hlt : q < r) : q + 2*p ≤ r := by
  have hd := (Nat.modEq_iff_dvd' hlt.le).mp hm
  obtain ⟨k,hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra! hh
    interval_cases k
    · simp at hk; omega
    · rw [mul_one] at hk
      obtain ⟨a,ha⟩ := hr
      obtain ⟨b,hb⟩ := hq
      obtain ⟨c,hc⟩ := hp
      omega
  have := Nat.mul_le_mul_left p hk2
  omega

lemma geometric_lt_twice {q : ℕ} (hq : 2 ≤ q) (e : ℕ) :
    ∑ i ∈ range (e+1), q^i < 2*q^e := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [sum_range_succ, pow_succ]
      have := Nat.mul_le_mul_left (q^e) hq
      omega

/-- For a prime input, even a repeated prime factor of the inner sum cannot
supply the required divisibility by the input prime. -/
lemma prime_impossible {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ¬ p ∣ sigma 1 (sigma 1 (p^2)) := by
  intro hd
  let y := sigma 1 (p^2)
  have hy : y = p^2+p+1 := by
    dsimp only [y]
    rw [sigma_one_apply_prime_pow hp]
    norm_num [sum_range_succ]
    ring
  have hyo : Odd y := OMA.R_mo_370047_R1.sigma_sq_odd ho
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨z,hz⟩ := ho; omega
  change p ∣ sigma 1 y at hd
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hyo.pos.ne'] at hd
  simp only [mul_one] at hd
  obtain ⟨q,hq,hdq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  have hq3 := prime_ge_three hyo hq
  have hqo := hyo.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  let e := y.factorization q
  have he : 1 ≤ e := pos_factor hq
  have hd' : q^e ∣ y := Nat.ordProj_dvd y q
  obtain ⟨r,hr⟩ := hd'
  have hr0 : 0 < r := by by_contra! h; have := hyo.pos; rw [hr, show r = 0 by omega, mul_zero] at this; omega
  have hro := hyo.of_dvd_nat (show r ∣ y from ⟨q^e, hr.trans (mul_comm _ _)⟩)
  have hmul : q^e*r = p^2+p+1 := hr.symm.trans hy
  have hne : q ≠ r := by
    intro hh
    apply Nat.pow_succ_factorization_not_dvd hyo.pos.ne' (Nat.prime_of_mem_primeFactors hq)
    rw [pow_succ]
    exact dvd_of_eq (by change q^e*q = y; rw [hr,← hh])
  let : Fact p.Prime := ⟨hp⟩
  have hm : q ≡ r [MOD p] := by
    have hqr : (q : ZMod p)^e*r = 1 := by
      have aux := congrArg (fun n : ℕ => (n : ZMod p)) hmul
      push_cast at aux
      simpa using aux
    have hqq : (q : ZMod p)^e*q = 1 := by
      rw [← pow_succ]
      exact pow_one_of_geom hdq
    apply (ZMod.natCast_eq_natCast_iff q r p).mp
    have hne0 : (q : ZMod p)^e ≠ 0 := by intro h; rw [h, zero_mul] at hqq; exact zero_ne_one hqq
    exact mul_left_cancel₀ hne0 (hqq.trans hqr.symm)
  have hg : 0 < ∑ i ∈ range (e+1), q^i :=
    sum_pos (fun _ _ => Nat.pow_pos (by omega)) (nonempty_range_iff.mpr (by omega))
  have hlt := (Nat.le_of_dvd hg hdq).trans_lt (geometric_lt_twice (by omega : 2 ≤ q) e)
  rcases lt_or_gt_of_ne hne with hqr | hrq
  · have hgap := odd_mod_gap ho hro hqo hm hqr
    have h1 := Nat.mul_lt_mul_of_pos_right hlt hr0
    have h2 := Nat.mul_le_mul_left p hgap
    nlinarith
  · have hgap := odd_mod_gap ho hqo hro hm.symm hrq
    have he1 : e = 1 := by
      by_contra! hn
      have hsq := Nat.pow_le_pow_right (by omega : 0 < q) (show 2 ≤ e by omega)
      have hle := Nat.le_mul_of_pos_right (q^e) hr0
      nlinarith
    change p ∣ ∑ i ∈ range (e+1), q^i at hdq
    rw [he1] at hdq hmul
    norm_num [sum_range_succ] at hdq
    have hdr : p ∣ r+1 := ((hm.add_right 1).dvd_iff (dvd_refl p)).mp (by simpa [add_comm] using hdq)
    have hpr := Nat.le_of_dvd (by omega : 0 < r+1) hdr
    rw [pow_one] at hmul
    nlinarith
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a372457.R1.lean#L31-L77 (via LTS Wiki)
lemma prime_dvd_sq_add_add_one_mod_three {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hdvd : p ∣ k ^ 2 + k + 1) : p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by
    rintro rfl
    have := Nat.dvd_iff_mod_eq_zero.mp hdvd
    have hmod : ((k % 2) ^ 2 + k % 2 + 1) % 2 = 0 := by
      simpa [Nat.add_mod, Nat.pow_mod] using this
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0] at hmod
    · simp [h1] at hmod
  have hz : ((k : ZMod p) ^ 2 + (k : ZMod p) + 1) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (k ^ 2 + k + 1) p).mpr hdvd
    simpa using this
  have hcube : (k : ZMod p) ^ 3 = 1 := by
    have hmul : ((k : ZMod p) - 1) * ((k : ZMod p) ^ 2 + (k : ZMod p) + 1) = (k : ZMod p) ^ 3 - 1 := by
      ring
    rw [hz, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hne1 : (k : ZMod p) ≠ 1 := by
    intro hk1
    rw [hk1] at hz
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      norm_num at hz ⊢
      exact hz
    have hp_dvd_3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hp_dvd_3 |>.resolve_left hp.ne_one)
  have hk_ne0 : (k : ZMod p) ≠ 0 := by
    intro hk0
    rw [hk0] at hz
    norm_num at hz
  let u : (ZMod p)ˣ := Units.mk0 (k : ZMod p) hk_ne0
  have hu3 : u ^ 3 = 1 := by
    ext; simpa [u] using hcube
  have hu1 : u ≠ 1 := by
    intro h
    apply hne1
    simpa [u] using congrArg Units.val h
  have hord : orderOf u = 3 :=
    orderOf_eq_prime hu3 hu1
  have hdvd_card : 3 ∣ p - 1 := by
    rw [← hord, ← ZMod.card_units p]
    exact orderOf_dvd_card
  have hp_ge : 3 < p := by
    have := hp.two_le
    omega
  omega

/-- For squarefree input each local factor is a third cyclotomic value.
Without 3, all output primes are congruent to 1 modulo 3. -/
lemma restricted_primes {x : ℕ} (hx : Odd x) (hs : Squarefree x)
    (h3 : ¬ 3 ∣ sigma 1 (x^2)) :
    ∀ q ∈ (sigma 1 (x^2)).primeFactors, q % 3 = 1 := by
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hn : q ≠ 3 := fun h => h3 (h ▸ hd)
  rw [sigma_square_prod hx.pos.ne'] at hd
  obtain ⟨p,hpx,hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hpx)
    (Nat.dvd_of_mem_primeFactors hpx)] at hpq
  apply prime_dvd_sq_add_add_one_mod_three (k := p) hp hn
  simpa [sum_range_succ, add_comm, add_left_comm, add_assoc] using hpq

/- Exhaust the first thirty-two possible prime divisors by a single product bound. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma thirty_three_factors {x : ℕ} (hx : Odd x) (hs : Squarefree x)
    (h3 : ¬ 3 ∣ sigma 1 (x^2))
    (he : sigma 1 (sigma 1 (x^2)) = 2*x*sigma 1 x) :
    33 ≤ (sigma 1 (x^2)).primeFactors.card := by
  let y := sigma 1 (x^2)
  have ho : Odd y := OMA.R_mo_370047_R1.sigma_sq_odd hx
  have hl := output_lower hx he (1001/576) (by norm_num)
    ((sharp_ratio hx h3).trans_le (by norm_num))
  by_contra! hlt
  let t : Finset ℕ := {7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,
      157,163,181,193,199,211,223,229,241,271,277,283,307,313,331}
  have htest : ∀ p ∈ range 337, p % 3 = 1 → p.Prime → p ∈ t := by
    dsimp only [t]
    decide +kernel
  have hmem : ∀ p ∈ y.primeFactors, 1 < p ∧ (p < 337 → p ∈ t) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨hpp.one_lt,fun h => htest p (mem_range.mpr h) (restricted_primes hx hs h3 p hp) hpp⟩
  refine hl.not_ge ((abundancy_cap ho.pos.ne').trans ?_)
  refine (product_cap _ t 337 32 (by decide) (by unfold y; omega)
    hmem (by dsimp only [t]; decide +kernel)).trans ?_
  dsimp only [t]
  decide +kernel

/-- Elimination for a shared prime divisor. If QR = p²+p+1 and BQ = 1 mod p,
then R = B mod p. When Q is large this makes R > p and hence Q ≤ p.
Writing BQ = Kp+1 then entails Q ∣ K²-K+1 with K < B. -/
lemma elimination {p Q R B : ℕ} (hp : p.Prime) (hQ : 0 < Q) (hB : 1 < B)
    (hR : R ≠ B) (hy : Q * R = p^2+p+1) (he : (Q : ZMod p)*B = 1) :
    Q < B^2 ∧ p < B^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hRpos : 0 < R := by
    by_contra! hn
    rw [show R = 0 by omega, mul_zero] at hy
    omega
  have hQR : (Q : ZMod p)*R = 1 := by
    have hh := congrArg (fun x : ℕ => (x : ZMod p)) hy
    push_cast at hh
    simpa using hh
  have hm : B ≡ R [MOD p] := by
    have hne : (Q : ZMod p) ≠ 0 := by intro hh; rw [hh, zero_mul] at he; exact zero_ne_one he
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (mul_left_cancel₀ hne (he.trans hQR.symm))
  by_cases hBp : B ≤ p
  case neg =>
    have := Nat.le_mul_of_pos_right Q hRpos
    constructor <;> nlinarith [Nat.pow_le_pow_left (show p+1 ≤ B by omega) 2]
  have hRp : p < R := by
    rcases lt_or_gt_of_ne hR with hr | hr
    · have hd := (Nat.modEq_iff_dvd' hr.le).mp hm.symm
      have := Nat.le_of_dvd (show 0 < B-R by omega) hd
      omega
    · have hd := (Nat.modEq_iff_dvd' hr.le).mp hm
      have := Nat.le_of_dvd (show 0 < R-B by omega) hd
      omega
  have hQp : Q ≤ p := by
    by_contra! h
    nlinarith [Nat.mul_le_mul (show p+1 ≤ Q by omega) (show p+1 ≤ R by omega)]
  have hdiv : p ∣ Q*B-1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub (show 1 ≤ Q*B by nlinarith), Nat.cast_mul, Nat.cast_one, he, sub_self]
  obtain ⟨K,hK⟩ := hdiv
  have hk : Q*B = p*K+1 := by
    have : 1 < Q*B := by nlinarith
    omega
  have hkb : K < B := by nlinarith
  have hpoly : Q ∣ K^2+1-K := by
    have ha : (p : ZMod Q)^2 + p + 1 = 0 := by
      have hh := (ZMod.natCast_eq_zero_iff _ Q).mpr (show Q ∣ p^2+p+1 from ⟨R,hy.symm⟩)
      push_cast at hh
      exact hh
    have hb : (p : ZMod Q)*K+1 = 0 := by
      have hh := (ZMod.natCast_eq_zero_iff _ Q).mpr (show Q ∣ p*K+1 from ⟨B,hk.symm⟩)
      push_cast at hh
      exact hh
    apply (ZMod.natCast_eq_zero_iff _ Q).mp
    rw [Nat.cast_sub (by nlinarith : K ≤ K^2+1)]
    push_cast
    linear_combination (K : ZMod Q)^2*ha - ((p : ZMod Q)*K+K-1)*hb
  have hpos : 0 < K^2+1-K := by
    have : K < K^2 + 1 := by nlinarith
    omega
  have hle := Nat.le_of_dvd hpos hpoly
  have hkb' : K^2+1 < B^2 := by
    by_cases h : K = 0
    · subst K; nlinarith
    · nlinarith [Nat.pow_le_pow_left (show K+1 ≤ B by omega) 2]
  have hkpos : 0 < K := by
    by_contra! hn
    rw [show K = 0 by omega, mul_zero] at hk
    nlinarith
  refine ⟨by omega, ?_⟩
  have hQK : Q ≤ K^2 := by omega
  apply (Nat.mul_lt_mul_right hkpos).mp
  calc
    p*K < Q*B := by omega
    _ ≤ K^2*B := Nat.mul_le_mul_right B hQK
    _ = K*B*K := by ring
    _ ≤ B^2*K := Nat.mul_le_mul_right K (by rw [sq]; exact Nat.mul_le_mul_right B hkb.le)

/-- A prime occurring exactly once in the input must come from a prime
already present in the cofactor's inner divisor sum. Its search has bounded
length even when the input prime itself is unbounded. -/
lemma chain {p m : ℕ} (hp : p.Prime) (hop : Odd p) (hom : Odd m) (hpm : ¬ p ∣ m)
    (hd : p ∣ sigma 1 (sigma 1 ((p*m)^2))) :
    let z := sigma 1 (m^2)
    p < z^4 ∧ ∃ q ∈ z.primeFactors, ∃ a : ℕ, a < 2*z.factorization q+2 ∧
      q^a ∣ p^2+p+1 ∧ p ∣ ∑ i ∈ range (a+z.factorization q+1), q^i := by
  intro z
  let A := sigma 1 (p^2)
  have hA : A = p^2+p+1 := by
    dsimp only [A]
    rw [sigma_one_apply_prime_pow hp]
    norm_num [sum_range_succ]
    ring
  have hoA : Odd A := OMA.R_mo_370047_R1.sigma_sq_odd hop
  have hoz : Odd z := OMA.R_mo_370047_R1.sigma_sq_odd hom
  have hAz : sigma 1 ((p*m)^2) = A*z := by
    rw [mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime
      (((hp.coprime_iff_not_dvd.mpr hpm).pow_left 2).pow_right 2)
  rw [hAz, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (mul_ne_zero hoA.pos.ne' hoz.pos.ne')] at hd
  simp only [mul_one, Nat.factorization_mul hoA.pos.ne' hoz.pos.ne', Finsupp.add_apply] at hd
  obtain ⟨q,hq,hg⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqz : q ∣ z := by
    by_contra h
    have hqa := (hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)).resolve_right h
    rw [Nat.factorization_eq_zero_of_not_dvd h, add_zero] at hg
    apply prime_impossible hp hop
    change p ∣ sigma 1 A
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hoA.pos.ne']
    simp only [mul_one]
    exact hg.trans (dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hqp,hqa,hoA.pos.ne'⟩))
  let a := A.factorization q
  let f := z.factorization q
  have hqa : q^a ∣ A := Nat.ordProj_dvd _ _
  have hqaA : q^a ∣ p^2+p+1 := hA ▸ hqa
  obtain ⟨R,hR⟩ := hqa
  have hne : R ≠ q^(f+1) := by
    intro hr
    apply Nat.pow_succ_factorization_not_dvd hoA.pos.ne' hqp
    refine ⟨q^f, ?_⟩
    change A = q^(a+1) * q^f
    rw [hR,hr,pow_succ,pow_succ]
    ring
  have he : ((q^a : ℕ) : ZMod p) * ((q^(f+1) : ℕ) : ZMod p) = 1 := by
    rw [← Nat.cast_mul, ← pow_add, Nat.cast_pow, ← add_assoc]
    exact pow_one_of_geom hg
  obtain ⟨hlt,hpB⟩ := elimination hp (Nat.pow_pos hqp.pos) (Nat.one_lt_pow (Nat.succ_ne_zero _) hqp.one_lt)
    hne (hR.symm.trans hA) he
  have hqmem := Nat.mem_primeFactors.mpr ⟨hqp,hqz,hoz.pos.ne'⟩
  refine ⟨?_,q,hqmem,a,?_,hqaA,hg⟩
  · have hf : 1 ≤ f := pos_factor hqmem
    have hfz : q^f ≤ z := Nat.le_of_dvd hoz.pos (Nat.ordProj_dvd z q)
    calc
      p < (q^(f+1))^2 := hpB
      _ = q^((f+1)*2) := (pow_mul _ _ _).symm
      _ ≤ q^(f*4) := Nat.pow_le_pow_right hqp.pos (by omega)
      _ = (q^f)^4 := pow_mul _ _ _
      _ ≤ z^4 := Nat.pow_le_pow_left hfz _
  rw [← pow_mul, Nat.pow_lt_pow_iff_right hqp.one_lt] at hlt
  change a < 2*f+2
  omega


/- The chain bound reduces all prime multiples of a fixed cofactor to finite
tables. Each row factors one geometric sum. A valid row must account
for every prime divisor by parity, common factors, failure of q^a ∣ p²+p+1,
or an explicit check on the resulting candidate. -/
lemma foldr_mem {P : ℕ → Prop} {s : List ℕ}
    (h : s.foldr (fun k rest => P k ∧ rest) True) : ∀ k ∈ s, P k := by
  induction s with
  | nil => simp
  | cons a l ih =>
    change P a ∧ _ at h
    intro k hk
    rcases List.mem_cons.mp hk with hka | hkl
    · exact hka ▸ h.1
    · exact ih h.2 k hkl

lemma check_cofactor (m z : ℕ) (primes bad : List ℕ) (fs : List (ℕ × ℕ)) (rows : List (List ℕ))
    (hz : sigma 1 (m^2) = z)
    (hp : primes.foldr (fun k rest => Nat.Prime k ∧ rest) True)
    (hb : bad.foldr (fun k rest =>
      sigma 1 (sigma 1 (k^2)) ≠ 2*k*sigma 1 k ∧ rest) True)
    (ht : (fs.map (fun v => v.1^v.2)).prod = z ∧
      ∀ v ∈ fs, v.1 ∈ primes ∧ v.1^v.2 ∣ z ∧ ¬ v.1^(v.2+1) ∣ z ∧
      ∀ a ∈ range (2*v.2+2), ∃ row ∈ rows,
        row.prod = ∑ i ∈ range (a+v.2+1), v.1^i ∧
        ∀ k ∈ row, k ∈ primes ∧ (k = 2 ∨ k ∣ m ∨ ¬ v.1^a ∣ k^2+k+1 ∨ k*m ∈ bad)) :
    ∀ p : ℕ, p.Prime → Odd p → Odd m → ¬ p ∣ m →
      sigma 1 (sigma 1 ((p*m)^2)) ≠ 2*(p*m)*sigma 1 (p*m) := by
  intro p hpp hop hom hpm he
  have hd : p ∣ sigma 1 (sigma 1 ((p*m)^2)) := by
    rw [he]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_mul_right p m) 2) _
  have hc := (chain hpp hop hom hpm hd).2
  change ∃ q ∈ (sigma 1 (m^2)).primeFactors, ∃ a : ℕ, a < 2*(sigma 1 (m^2)).factorization q+2 ∧
    q^a ∣ p^2+p+1 ∧ p ∣ ∑ i ∈ range (a+(sigma 1 (m^2)).factorization q+1), q^i at hc
  rw [hz] at hc
  obtain ⟨q,hq,a,ha,hqa,hg⟩ := hc
  obtain ⟨hq',hdz,hz0⟩ := Nat.mem_primeFactors.mp hq
  have hdprod : q ∣ (fs.map (fun v => v.1^v.2)).prod := ht.1.symm ▸ hdz
  obtain ⟨r,hr,hqr⟩ := (Prime.dvd_prod_iff hq'.prime).mp hdprod
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hv1,hv2,hv3,hv4⟩ := ht.2 v hv
  have hvp := foldr_mem (P := Nat.Prime) hp _ hv1
  have heq := (Nat.prime_dvd_prime_iff_eq hq' hvp).mp (hq'.dvd_of_dvd_pow hqr)
  subst q
  rw [hvp.pow_dvd_iff_le_factorization hz0] at hv2 hv3
  have hf : z.factorization v.1 = v.2 := by omega
  rw [hf] at ha hg
  obtain ⟨row,_,hr,hh⟩ := hv4 a (mem_range.mpr ha)
  rw [← hr] at hg
  obtain ⟨k,hk,hpk⟩ := (Prime.dvd_prod_iff hpp.prime).mp hg
  obtain ⟨hm,hal⟩ := hh k hk
  have hkprime := foldr_mem (P := Nat.Prime) hp k hm
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hpp hkprime).mp hpk
  rcases hal with h | h | h | h
  · obtain ⟨t,ht'⟩ := hop
    omega
  · exact hpm h
  · exact h hqa
  · exact (foldr_mem (P := fun k => sigma 1 (sigma 1 (k^2)) ≠ 2*k*sigma 1 k)
      hb (p*m) h) he

lemma sigma_cert (p a m : ℕ) (hp : p.Prime) (hc : (p^a).gcd m = 1) {z : ℕ}
    (hz : sigma 1 m = z) : sigma 1 (p^a*m) = ((p^(a+1)-1)/(p-1))*z := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hp,
    Nat.geomSum_eq hp.two_le, hz]

lemma sigma_unit : sigma 1 1 = 1 := by simp

lemma test_value (x y s t : ℕ) (hy : sigma 1 (x^2) = y)
    (hs : sigma 1 x = s) (ht : sigma 1 y = t) (hne : t ≠ 2*x*s) :
    sigma 1 (sigma 1 (x^2)) ≠ 2*x*sigma 1 x := by rwa [hy,hs,ht]

/- Lucas certificates. The modular exponentiation uses a local recursor with a
bit budget for each prime. Adapted from CubeIntervalWitnesses by @SaveEnergy,
following @Dolcruz and @zarnab222-dev. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/OeisA216265.conjecture.R1.H2.R1.H1.lean#L12-L71 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-173036.R1.lean#L442-L452 (via LTS Wiki)
private theorem certify (q g bits : ℕ) (fs : List (ℕ × ℕ))
    (hs : fs.foldr (fun x rest => x.1.Prime ∧ rest) True) :
    let aux : ℕ → ℕ → ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
        (fun _ prev b e acc => if e = 0 then acc
          else prev (b*b % q) (e/2) (if e % 2 = 1 then acc*b % q else acc))
    let power := fun e => aux bits g e 1 % q
    1 < q ∧ q < 2^bits ∧ (fs.map (fun t => t.1 ^ t.2)).prod = q-1 ∧
      power (q-1) = 1 ∧ (fs.all fun t => decide (power ((q-1)/t.1) ≠ 1)) = true →
    q.Prime := by
  intro aux power hh
  obtain ⟨hq,hbound,hprod,hfull,hparts⟩ := hh
  have spec : ∀ f b e acc : ℕ, e < 2^f → aux f b e acc % q = acc*b^e % q := by
    intro f
    induction f with
    | zero =>
      intro b e acc he
      have : e = 0 := by simpa using he
      subst e
      simp [aux]
    | succ f ih =>
      intro b e acc he
      change (if e = 0 then acc else aux f (b*b % q) (e/2)
        (if e % 2 = 1 then acc*b % q else acc)) % q = _
      by_cases h0 : e = 0
      · simp [h0]
      rw [if_neg h0, ih _ _ _ (by rw [pow_succ] at he; omega)]
      change _ ≡ _ [MOD q]
      have hb : (b*b % q)^(e/2) ≡ b^(2*(e/2)) [MOD q] := by
        rw [pow_mul, pow_two]
        exact (Nat.mod_modEq _ _).pow _
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        have he2 : e = 2*(e/2) + 1 := by omega
        calc acc*b % q * (b*b % q)^(e/2) ≡ acc*b * b^(2*(e/2)) [MOD q] :=
              (Nat.mod_modEq _ _).mul hb
          _ = acc * b^(2*(e/2)+1) := by ring
          _ = acc * b^e := by rw [← he2]
      · rw [if_neg h1]
        have he2 : e = 2*(e/2) := by omega
        calc acc * (b*b % q)^(e/2) ≡ acc * b^(2*(e/2)) [MOD q] := (Nat.ModEq.refl _).mul hb
          _ = acc * b^e := by rw [← he2]
  have equiv : ∀ e : ℕ, e < 2^bits → (power e = 1 ↔ (g : ZMod q)^e = 1) := by
    intro e he
    unfold power
    rw [spec _ _ _ _ he, one_mul, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod q),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq]
  have prime_mem : ∀ x ∈ fs, x.1.Prime := by
    clear hparts hprod
    induction fs with
    | nil => simp
    | cons a l ih =>
      change a.1.Prime ∧ _ at hs
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs.1
      · exact ih hs.2 x hx
  have hb : q-1 < 2^bits := by omega
  apply lucas_primality q (g : ZMod q) ((equiv _ hb).mp hfull)
  intro p hp hd heq
  rw [← hprod] at hd
  obtain ⟨y, hy, hpy⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hpx := (Nat.prime_dvd_prime_iff_eq hp (prime_mem x hx)).mp (hp.dvd_of_dvd_pow hpy)
  subst p
  have hne := of_decide_eq_true ((List.all_eq_true.mp hparts) x hx)
  exact hne ((equiv _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb)).mpr heq)

private theorem small_prime (p : ℕ)
    (h : 2 ≤ p ∧ p.gcd p.sqrt.factorial = 1) : p.Prime := by
  have hm := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp
    (Nat.coprime_iff_gcd_eq_one.mpr h.2)
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1, fun z hz hs hd =>
    (not_le.mpr hm) ((Nat.minFac_le_of_dvd hz hd).trans hs)⟩
private theorem pr2 : Nat.Prime 2 :=
  small_prime 2 (by decide +kernel)
private theorem pr3 : Nat.Prime 3 :=
  small_prime 3 (by decide +kernel)
private theorem pr5 : Nat.Prime 5 :=
  small_prime 5 (by decide +kernel)
private theorem pr7 : Nat.Prime 7 :=
  small_prime 7 (by decide +kernel)
private theorem pr11 : Nat.Prime 11 :=
  small_prime 11 (by decide +kernel)
private theorem pr13 : Nat.Prime 13 :=
  small_prime 13 (by decide +kernel)
private theorem pr17 : Nat.Prime 17 :=
  small_prime 17 (by decide +kernel)
private theorem pr19 : Nat.Prime 19 :=
  small_prime 19 (by decide +kernel)
private theorem pr23 : Nat.Prime 23 :=
  small_prime 23 (by decide +kernel)
private theorem pr29 : Nat.Prime 29 :=
  small_prime 29 (by decide +kernel)
private theorem pr31 : Nat.Prime 31 :=
  small_prime 31 (by decide +kernel)
private theorem pr37 : Nat.Prime 37 :=
  small_prime 37 (by decide +kernel)
private theorem pr41 : Nat.Prime 41 :=
  small_prime 41 (by decide +kernel)
private theorem pr43 : Nat.Prime 43 :=
  small_prime 43 (by decide +kernel)
private theorem pr47 : Nat.Prime 47 :=
  small_prime 47 (by decide +kernel)
private theorem pr53 : Nat.Prime 53 :=
  small_prime 53 (by decide +kernel)
private theorem pr59 : Nat.Prime 59 :=
  small_prime 59 (by decide +kernel)
private theorem pr61 : Nat.Prime 61 :=
  small_prime 61 (by decide +kernel)
private theorem pr67 : Nat.Prime 67 :=
  small_prime 67 (by decide +kernel)
private theorem pr71 : Nat.Prime 71 :=
  small_prime 71 (by decide +kernel)
private theorem pr73 : Nat.Prime 73 :=
  small_prime 73 (by decide +kernel)
private theorem pr79 : Nat.Prime 79 :=
  small_prime 79 (by decide +kernel)
private theorem pr83 : Nat.Prime 83 :=
  small_prime 83 (by decide +kernel)
private theorem pr89 : Nat.Prime 89 :=
  small_prime 89 (by decide +kernel)
private theorem pr97 : Nat.Prime 97 :=
  small_prime 97 (by decide +kernel)
private theorem pr101 : Nat.Prime 101 :=
  small_prime 101 (by decide +kernel)
private theorem pr103 : Nat.Prime 103 :=
  small_prime 103 (by decide +kernel)
private theorem pr107 : Nat.Prime 107 :=
  small_prime 107 (by decide +kernel)
private theorem pr109 : Nat.Prime 109 :=
  small_prime 109 (by decide +kernel)
private theorem pr113 : Nat.Prime 113 :=
  small_prime 113 (by decide +kernel)
private theorem pr127 : Nat.Prime 127 :=
  small_prime 127 (by decide +kernel)
private theorem pr131 : Nat.Prime 131 :=
  small_prime 131 (by decide +kernel)
private theorem pr137 : Nat.Prime 137 :=
  small_prime 137 (by decide +kernel)
private theorem pr139 : Nat.Prime 139 :=
  small_prime 139 (by decide +kernel)
private theorem pr149 : Nat.Prime 149 :=
  small_prime 149 (by decide +kernel)
private theorem pr151 : Nat.Prime 151 :=
  small_prime 151 (by decide +kernel)
private theorem pr157 : Nat.Prime 157 :=
  small_prime 157 (by decide +kernel)
private theorem pr163 : Nat.Prime 163 :=
  small_prime 163 (by decide +kernel)
private theorem pr167 : Nat.Prime 167 :=
  small_prime 167 (by decide +kernel)
private theorem pr173 : Nat.Prime 173 :=
  small_prime 173 (by decide +kernel)
private theorem pr179 : Nat.Prime 179 :=
  small_prime 179 (by decide +kernel)
private theorem pr181 : Nat.Prime 181 :=
  small_prime 181 (by decide +kernel)
private theorem pr191 : Nat.Prime 191 :=
  small_prime 191 (by decide +kernel)
private theorem pr193 : Nat.Prime 193 :=
  small_prime 193 (by decide +kernel)
private theorem pr197 : Nat.Prime 197 :=
  small_prime 197 (by decide +kernel)
private theorem pr199 : Nat.Prime 199 :=
  small_prime 199 (by decide +kernel)
private theorem pr211 : Nat.Prime 211 :=
  small_prime 211 (by decide +kernel)
private theorem pr223 : Nat.Prime 223 :=
  small_prime 223 (by decide +kernel)
private theorem pr233 : Nat.Prime 233 :=
  small_prime 233 (by decide +kernel)
private theorem pr257 : Nat.Prime 257 :=
  small_prime 257 (by decide +kernel)
private theorem pr263 : Nat.Prime 263 :=
  small_prime 263 (by decide +kernel)
private theorem pr269 : Nat.Prime 269 :=
  small_prime 269 (by decide +kernel)
private theorem pr271 : Nat.Prime 271 :=
  small_prime 271 (by decide +kernel)
private theorem pr277 : Nat.Prime 277 :=
  small_prime 277 (by decide +kernel)
private theorem pr281 : Nat.Prime 281 :=
  small_prime 281 (by decide +kernel)
private theorem pr307 : Nat.Prime 307 :=
  small_prime 307 (by decide +kernel)
private theorem pr313 : Nat.Prime 313 :=
  small_prime 313 (by decide +kernel)
private theorem pr317 : Nat.Prime 317 :=
  small_prime 317 (by decide +kernel)
private theorem pr331 : Nat.Prime 331 :=
  small_prime 331 (by decide +kernel)
private theorem pr353 : Nat.Prime 353 :=
  small_prime 353 (by decide +kernel)
private theorem pr359 : Nat.Prime 359 :=
  small_prime 359 (by decide +kernel)
private theorem pr367 : Nat.Prime 367 :=
  small_prime 367 (by decide +kernel)
private theorem pr379 : Nat.Prime 379 :=
  small_prime 379 (by decide +kernel)
private theorem pr383 : Nat.Prime 383 :=
  small_prime 383 (by decide +kernel)
private theorem pr389 : Nat.Prime 389 :=
  small_prime 389 (by decide +kernel)
private theorem pr397 : Nat.Prime 397 :=
  small_prime 397 (by decide +kernel)
private theorem pr409 : Nat.Prime 409 :=
  small_prime 409 (by decide +kernel)
private theorem pr431 : Nat.Prime 431 :=
  small_prime 431 (by decide +kernel)
private theorem pr433 : Nat.Prime 433 :=
  small_prime 433 (by decide +kernel)
private theorem pr449 : Nat.Prime 449 :=
  small_prime 449 (by decide +kernel)
private theorem pr467 : Nat.Prime 467 :=
  small_prime 467 (by decide +kernel)
private theorem pr499 : Nat.Prime 499 :=
  small_prime 499 (by decide +kernel)
private theorem pr547 : Nat.Prime 547 :=
  small_prime 547 (by decide +kernel)
private theorem pr571 : Nat.Prime 571 :=
  small_prime 571 (by decide +kernel)
private theorem pr577 : Nat.Prime 577 :=
  small_prime 577 (by decide +kernel)
private theorem pr599 : Nat.Prime 599 :=
  small_prime 599 (by decide +kernel)
private theorem pr613 : Nat.Prime 613 :=
  small_prime 613 (by decide +kernel)
private theorem pr617 : Nat.Prime 617 :=
  small_prime 617 (by decide +kernel)
private theorem pr631 : Nat.Prime 631 :=
  small_prime 631 (by decide +kernel)
private theorem pr701 : Nat.Prime 701 :=
  small_prime 701 (by decide +kernel)
private theorem pr719 : Nat.Prime 719 :=
  small_prime 719 (by decide +kernel)
private theorem pr733 : Nat.Prime 733 :=
  small_prime 733 (by decide +kernel)
private theorem pr757 : Nat.Prime 757 :=
  small_prime 757 (by decide +kernel)
private theorem pr761 : Nat.Prime 761 :=
  small_prime 761 (by decide +kernel)
private theorem pr787 : Nat.Prime 787 :=
  small_prime 787 (by decide +kernel)
private theorem pr821 : Nat.Prime 821 :=
  small_prime 821 (by decide +kernel)
private theorem pr827 : Nat.Prime 827 :=
  small_prime 827 (by decide +kernel)
private theorem pr829 : Nat.Prime 829 :=
  small_prime 829 (by decide +kernel)
private theorem pr857 : Nat.Prime 857 :=
  small_prime 857 (by decide +kernel)
private theorem pr881 : Nat.Prime 881 :=
  small_prime 881 (by decide +kernel)
private theorem pr911 : Nat.Prime 911 :=
  small_prime 911 (by decide +kernel)
private theorem pr941 : Nat.Prime 941 :=
  small_prime 941 (by decide +kernel)
private theorem pr991 : Nat.Prime 991 :=
  small_prime 991 (by decide +kernel)
private theorem pr1009 : Nat.Prime 1009 :=
  small_prime 1009 (by decide +kernel)
private theorem pr1031 : Nat.Prime 1031 :=
  small_prime 1031 (by decide +kernel)
private theorem pr1039 : Nat.Prime 1039 :=
  small_prime 1039 (by decide +kernel)
private theorem pr1051 : Nat.Prime 1051 :=
  small_prime 1051 (by decide +kernel)
private theorem pr1061 : Nat.Prime 1061 :=
  small_prime 1061 (by decide +kernel)
private theorem pr1087 : Nat.Prime 1087 :=
  small_prime 1087 (by decide +kernel)
private theorem pr1093 : Nat.Prime 1093 :=
  small_prime 1093 (by decide +kernel)
private theorem pr1129 : Nat.Prime 1129 :=
  small_prime 1129 (by decide +kernel)
private theorem pr1151 : Nat.Prime 1151 :=
  small_prime 1151 (by decide +kernel)
private theorem pr1181 : Nat.Prime 1181 :=
  small_prime 1181 (by decide +kernel)
private theorem pr1201 : Nat.Prime 1201 :=
  small_prime 1201 (by decide +kernel)
private theorem pr1237 : Nat.Prime 1237 :=
  small_prime 1237 (by decide +kernel)
private theorem pr1279 : Nat.Prime 1279 :=
  small_prime 1279 (by decide +kernel)
private theorem pr1319 : Nat.Prime 1319 :=
  small_prime 1319 (by decide +kernel)
private theorem pr1433 : Nat.Prime 1433 :=
  small_prime 1433 (by decide +kernel)
private theorem pr1511 : Nat.Prime 1511 :=
  small_prime 1511 (by decide +kernel)
private theorem pr1531 : Nat.Prime 1531 :=
  small_prime 1531 (by decide +kernel)
private theorem pr1607 : Nat.Prime 1607 :=
  small_prime 1607 (by decide +kernel)
private theorem pr1613 : Nat.Prime 1613 :=
  small_prime 1613 (by decide +kernel)
private theorem pr1621 : Nat.Prime 1621 :=
  small_prime 1621 (by decide +kernel)
private theorem pr1723 : Nat.Prime 1723 :=
  small_prime 1723 (by decide +kernel)
private theorem pr1741 : Nat.Prime 1741 :=
  small_prime 1741 (by decide +kernel)
private theorem pr1753 : Nat.Prime 1753 :=
  small_prime 1753 (by decide +kernel)
private theorem pr1783 : Nat.Prime 1783 :=
  small_prime 1783 (by decide +kernel)
private theorem pr1801 : Nat.Prime 1801 :=
  small_prime 1801 (by decide +kernel)
private theorem pr1831 : Nat.Prime 1831 :=
  small_prime 1831 (by decide +kernel)
private theorem pr1861 : Nat.Prime 1861 :=
  small_prime 1861 (by decide +kernel)
private theorem pr1889 : Nat.Prime 1889 :=
  small_prime 1889 (by decide +kernel)
private theorem pr2003 : Nat.Prime 2003 :=
  small_prime 2003 (by decide +kernel)
private theorem pr2053 : Nat.Prime 2053 :=
  small_prime 2053 (by decide +kernel)
private theorem pr2081 : Nat.Prime 2081 :=
  small_prime 2081 (by decide +kernel)
private theorem pr2137 : Nat.Prime 2137 :=
  small_prime 2137 (by decide +kernel)
private theorem pr2221 : Nat.Prime 2221 :=
  small_prime 2221 (by decide +kernel)
private theorem pr2377 : Nat.Prime 2377 :=
  small_prime 2377 (by decide +kernel)
private theorem pr2423 : Nat.Prime 2423 :=
  small_prime 2423 (by decide +kernel)
private theorem pr2521 : Nat.Prime 2521 :=
  small_prime 2521 (by decide +kernel)
private theorem pr2557 : Nat.Prime 2557 :=
  small_prime 2557 (by decide +kernel)
private theorem pr2579 : Nat.Prime 2579 :=
  small_prime 2579 (by decide +kernel)
private theorem pr2789 : Nat.Prime 2789 :=
  small_prime 2789 (by decide +kernel)
private theorem pr2801 : Nat.Prime 2801 :=
  small_prime 2801 (by decide +kernel)
private theorem pr3121 : Nat.Prime 3121 :=
  small_prime 3121 (by decide +kernel)
private theorem pr3169 : Nat.Prime 3169 :=
  small_prime 3169 (by decide +kernel)
private theorem pr3187 : Nat.Prime 3187 :=
  small_prime 3187 (by decide +kernel)
private theorem pr3221 : Nat.Prime 3221 :=
  small_prime 3221 (by decide +kernel)
private theorem pr3463 : Nat.Prime 3463 :=
  small_prime 3463 (by decide +kernel)
private theorem pr3541 : Nat.Prime 3541 :=
  small_prime 3541 (by decide +kernel)
private theorem pr3571 : Nat.Prime 3571 :=
  small_prime 3571 (by decide +kernel)
private theorem pr3673 : Nat.Prime 3673 :=
  small_prime 3673 (by decide +kernel)
private theorem pr3767 : Nat.Prime 3767 :=
  small_prime 3767 (by decide +kernel)
private theorem pr3833 : Nat.Prime 3833 :=
  small_prime 3833 (by decide +kernel)
private theorem pr3967 : Nat.Prime 3967 :=
  small_prime 3967 (by decide +kernel)
private theorem pr4271 : Nat.Prime 4271 :=
  small_prime 4271 (by decide +kernel)
private theorem pr4603 : Nat.Prime 4603 :=
  small_prime 4603 (by decide +kernel)
private theorem pr4649 : Nat.Prime 4649 :=
  small_prime 4649 (by decide +kernel)
private theorem pr4651 : Nat.Prime 4651 :=
  small_prime 4651 (by decide +kernel)
private theorem pr4733 : Nat.Prime 4733 :=
  small_prime 4733 (by decide +kernel)
private theorem pr4751 : Nat.Prime 4751 :=
  small_prime 4751 (by decide +kernel)
private theorem pr4799 : Nat.Prime 4799 :=
  small_prime 4799 (by decide +kernel)
private theorem pr4813 : Nat.Prime 4813 :=
  small_prime 4813 (by decide +kernel)
private theorem pr4933 : Nat.Prime 4933 :=
  small_prime 4933 (by decide +kernel)
private theorem pr5101 : Nat.Prime 5101 :=
  small_prime 5101 (by decide +kernel)
private theorem pr5113 : Nat.Prime 5113 :=
  small_prime 5113 (by decide +kernel)
private theorem pr5231 : Nat.Prime 5231 :=
  small_prime 5231 (by decide +kernel)
private theorem pr5233 : Nat.Prime 5233 :=
  small_prime 5233 (by decide +kernel)
private theorem pr5419 : Nat.Prime 5419 :=
  small_prime 5419 (by decide +kernel)
private theorem pr5737 : Nat.Prime 5737 :=
  small_prime 5737 (by decide +kernel)
private theorem pr5827 : Nat.Prime 5827 :=
  small_prime 5827 (by decide +kernel)
private theorem pr6029 : Nat.Prime 6029 :=
  small_prime 6029 (by decide +kernel)
private theorem pr6053 : Nat.Prime 6053 :=
  small_prime 6053 (by decide +kernel)
private theorem pr6073 : Nat.Prime 6073 :=
  small_prime 6073 (by decide +kernel)
private theorem pr6101 : Nat.Prime 6101 :=
  small_prime 6101 (by decide +kernel)
private theorem pr7321 : Nat.Prime 7321 :=
  small_prime 7321 (by decide +kernel)
private theorem pr7669 : Nat.Prime 7669 :=
  small_prime 7669 (by decide +kernel)
private theorem pr7937 : Nat.Prime 7937 :=
  small_prime 7937 (by decide +kernel)
private theorem pr8011 : Nat.Prime 8011 :=
  small_prime 8011 (by decide +kernel)
private theorem pr8101 : Nat.Prime 8101 :=
  small_prime 8101 (by decide +kernel)
private theorem pr8269 : Nat.Prime 8269 :=
  small_prime 8269 (by decide +kernel)
private theorem pr8581 : Nat.Prime 8581 :=
  small_prime 8581 (by decide +kernel)
private theorem pr8647 : Nat.Prime 8647 :=
  small_prime 8647 (by decide +kernel)
private theorem pr8971 : Nat.Prime 8971 :=
  small_prime 8971 (by decide +kernel)
private theorem pr9661 : Nat.Prime 9661 :=
  small_prime 9661 (by decide +kernel)
private theorem pr10303 : Nat.Prime 10303 :=
  small_prime 10303 (by decide +kernel)
private theorem pr11503 : Nat.Prime 11503 :=
  small_prime 11503 (by decide +kernel)
private theorem pr12289 : Nat.Prime 12289 :=
  small_prime 12289 (by decide +kernel)
private theorem pr12373 : Nat.Prime 12373 :=
  small_prime 12373 (by decide +kernel)
private theorem pr12421 : Nat.Prime 12421 :=
  small_prime 12421 (by decide +kernel)
private theorem pr12953 : Nat.Prime 12953 :=
  small_prime 12953 (by decide +kernel)
private theorem pr13267 : Nat.Prime 13267 :=
  small_prime 13267 (by decide +kernel)
private theorem pr13469 : Nat.Prime 13469 :=
  small_prime 13469 (by decide +kernel)
private theorem pr14029 : Nat.Prime 14029 :=
  small_prime 14029 (by decide +kernel)
private theorem pr14083 : Nat.Prime 14083 :=
  small_prime 14083 (by decide +kernel)
private theorem pr14281 : Nat.Prime 14281 :=
  small_prime 14281 (by decide +kernel)
private theorem pr14401 : Nat.Prime 14401 :=
  small_prime 14401 (by decide +kernel)
private theorem pr14713 : Nat.Prime 14713 :=
  small_prime 14713 (by decide +kernel)
private theorem pr15377 : Nat.Prime 15377 :=
  small_prime 15377 (by decide +kernel)
private theorem pr15493 : Nat.Prime 15493 :=
  small_prime 15493 (by decide +kernel)
private theorem pr16369 : Nat.Prime 16369 :=
  small_prime 16369 (by decide +kernel)
private theorem pr16651 : Nat.Prime 16651 :=
  small_prime 16651 (by decide +kernel)
private theorem pr17293 : Nat.Prime 17293 :=
  small_prime 17293 (by decide +kernel)
private theorem pr17351 : Nat.Prime 17351 :=
  small_prime 17351 (by decide +kernel)
private theorem pr19073 : Nat.Prime 19073 :=
  small_prime 19073 (by decide +kernel)
private theorem pr19427 : Nat.Prime 19427 :=
  small_prime 19427 (by decide +kernel)
private theorem pr19531 : Nat.Prime 19531 :=
  small_prime 19531 (by decide +kernel)
private theorem pr21491 : Nat.Prime 21491 :=
  small_prime 21491 (by decide +kernel)
private theorem pr21589 : Nat.Prime 21589 :=
  small_prime 21589 (by decide +kernel)
private theorem pr23893 : Nat.Prime 23893 :=
  small_prime 23893 (by decide +kernel)
private theorem pr24571 : Nat.Prime 24571 :=
  small_prime 24571 (by decide +kernel)
private theorem pr24793 : Nat.Prime 24793 :=
  small_prime 24793 (by decide +kernel)
private theorem pr26017 : Nat.Prime 26017 :=
  small_prime 26017 (by decide +kernel)
private theorem pr26371 : Nat.Prime 26371 :=
  small_prime 26371 (by decide +kernel)
private theorem pr26881 : Nat.Prime 26881 :=
  small_prime 26881 (by decide +kernel)
private theorem pr28057 : Nat.Prime 28057 :=
  small_prime 28057 (by decide +kernel)
private theorem pr30103 : Nat.Prime 30103 :=
  small_prime 30103 (by decide +kernel)
private theorem pr30241 : Nat.Prime 30241 :=
  small_prime 30241 (by decide +kernel)
private theorem pr30941 : Nat.Prime 30941 :=
  small_prime 30941 (by decide +kernel)
private theorem pr32801 : Nat.Prime 32801 :=
  small_prime 32801 (by decide +kernel)
private theorem pr37861 : Nat.Prime 37861 :=
  small_prime 37861 (by decide +kernel)
private theorem pr38971 : Nat.Prime 38971 :=
  small_prime 38971 (by decide +kernel)
private theorem pr44041 : Nat.Prime 44041 :=
  certify 44041 11 16 [(2,3),(3,1),(5,1),(367,1)]
    ⟨pr2, pr3, pr5, pr367, trivial⟩ (by decide +kernel)
private theorem pr45319 : Nat.Prime 45319 :=
  certify 45319 3 16 [(2,1),(3,1),(7,1),(13,1),(83,1)]
    ⟨pr2, pr3, pr7, pr13, pr83, trivial⟩ (by decide +kernel)
private theorem pr46601 : Nat.Prime 46601 :=
  certify 46601 3 16 [(2,3),(5,2),(233,1)]
    ⟨pr2, pr5, pr233, trivial⟩ (by decide +kernel)
private theorem pr49201 : Nat.Prime 49201 :=
  certify 49201 7 16 [(2,4),(3,1),(5,2),(41,1)]
    ⟨pr2, pr3, pr5, pr41, trivial⟩ (by decide +kernel)
private theorem pr51787 : Nat.Prime 51787 :=
  certify 51787 3 16 [(2,1),(3,3),(7,1),(137,1)]
    ⟨pr2, pr3, pr7, pr137, trivial⟩ (by decide +kernel)
private theorem pr55897 : Nat.Prime 55897 :=
  certify 55897 5 16 [(2,3),(3,1),(17,1),(137,1)]
    ⟨pr2, pr3, pr17, pr137, trivial⟩ (by decide +kernel)
private theorem pr62081 : Nat.Prime 62081 :=
  certify 62081 6 16 [(2,7),(5,1),(97,1)]
    ⟨pr2, pr5, pr97, trivial⟩ (by decide +kernel)
private theorem pr63541 : Nat.Prime 63541 :=
  certify 63541 2 16 [(2,2),(3,2),(5,1),(353,1)]
    ⟨pr2, pr3, pr5, pr353, trivial⟩ (by decide +kernel)
private theorem pr63601 : Nat.Prime 63601 :=
  certify 63601 7 16 [(2,4),(3,1),(5,2),(53,1)]
    ⟨pr2, pr3, pr5, pr53, trivial⟩ (by decide +kernel)
private theorem pr64303 : Nat.Prime 64303 :=
  certify 64303 6 16 [(2,1),(3,1),(7,1),(1531,1)]
    ⟨pr2, pr3, pr7, pr1531, trivial⟩ (by decide +kernel)
private theorem pr64621 : Nat.Prime 64621 :=
  certify 64621 6 16 [(2,2),(3,2),(5,1),(359,1)]
    ⟨pr2, pr3, pr5, pr359, trivial⟩ (by decide +kernel)
private theorem pr67271 : Nat.Prime 67271 :=
  certify 67271 14 17 [(2,1),(5,1),(7,1),(31,2)]
    ⟨pr2, pr5, pr7, pr31, trivial⟩ (by decide +kernel)
private theorem pr70841 : Nat.Prime 70841 :=
  certify 70841 3 17 [(2,3),(5,1),(7,1),(11,1),(23,1)]
    ⟨pr2, pr5, pr7, pr11, pr23, trivial⟩ (by decide +kernel)
private theorem pr83641 : Nat.Prime 83641 :=
  certify 83641 7 17 [(2,3),(3,1),(5,1),(17,1),(41,1)]
    ⟨pr2, pr3, pr5, pr17, pr41, trivial⟩ (by decide +kernel)
private theorem pr117701 : Nat.Prime 117701 :=
  certify 117701 2 17 [(2,2),(5,2),(11,1),(107,1)]
    ⟨pr2, pr5, pr11, pr107, trivial⟩ (by decide +kernel)
private theorem pr124633 : Nat.Prime 124633 :=
  certify 124633 5 17 [(2,3),(3,3),(577,1)]
    ⟨pr2, pr3, pr577, trivial⟩ (by decide +kernel)
private theorem pr151169 : Nat.Prime 151169 :=
  certify 151169 3 18 [(2,7),(1181,1)]
    ⟨pr2, pr1181, trivial⟩ (by decide +kernel)
private theorem pr154543 : Nat.Prime 154543 :=
  certify 154543 3 18 [(2,1),(3,1),(43,1),(599,1)]
    ⟨pr2, pr3, pr43, pr599, trivial⟩ (by decide +kernel)
private theorem pr163021 : Nat.Prime 163021 :=
  certify 163021 6 18 [(2,2),(3,1),(5,1),(11,1),(13,1),(19,1)]
    ⟨pr2, pr3, pr5, pr11, pr13, pr19, trivial⟩ (by decide +kernel)
private theorem pr170293 : Nat.Prime 170293 :=
  certify 170293 2 18 [(2,2),(3,1),(23,1),(617,1)]
    ⟨pr2, pr3, pr23, pr617, trivial⟩ (by decide +kernel)
private theorem pr181457 : Nat.Prime 181457 :=
  certify 181457 3 18 [(2,4),(11,1),(1031,1)]
    ⟨pr2, pr11, pr1031, trivial⟩ (by decide +kernel)
private theorem pr199081 : Nat.Prime 199081 :=
  certify 199081 17 18 [(2,3),(3,2),(5,1),(7,1),(79,1)]
    ⟨pr2, pr3, pr5, pr7, pr79, trivial⟩ (by decide +kernel)
private theorem pr208511 : Nat.Prime 208511 :=
  certify 208511 7 18 [(2,1),(5,1),(29,1),(719,1)]
    ⟨pr2, pr5, pr29, pr719, trivial⟩ (by decide +kernel)
private theorem pr214891 : Nat.Prime 214891 :=
  certify 214891 14 18 [(2,1),(3,1),(5,1),(13,1),(19,1),(29,1)]
    ⟨pr2, pr3, pr5, pr13, pr19, pr29, trivial⟩ (by decide +kernel)
private theorem pr240059 : Nat.Prime 240059 :=
  certify 240059 2 18 [(2,1),(7,1),(13,1),(1319,1)]
    ⟨pr2, pr7, pr13, pr1319, trivial⟩ (by decide +kernel)
private theorem pr240517 : Nat.Prime 240517 :=
  certify 240517 6 18 [(2,2),(3,3),(17,1),(131,1)]
    ⟨pr2, pr3, pr17, pr131, trivial⟩ (by decide +kernel)
private theorem pr262321 : Nat.Prime 262321 :=
  certify 262321 13 19 [(2,4),(3,1),(5,1),(1093,1)]
    ⟨pr2, pr3, pr5, pr1093, trivial⟩ (by decide +kernel)
private theorem pr290999 : Nat.Prime 290999 :=
  certify 290999 7 19 [(2,1),(83,1),(1753,1)]
    ⟨pr2, pr83, pr1753, trivial⟩ (by decide +kernel)
private theorem pr361033 : Nat.Prime 361033 :=
  certify 361033 5 19 [(2,3),(3,1),(7,2),(307,1)]
    ⟨pr2, pr3, pr7, pr307, trivial⟩ (by decide +kernel)
private theorem pr384481 : Nat.Prime 384481 :=
  certify 384481 7 19 [(2,5),(3,3),(5,1),(89,1)]
    ⟨pr2, pr3, pr5, pr89, trivial⟩ (by decide +kernel)
private theorem pr387727 : Nat.Prime 387727 :=
  certify 387727 3 19 [(2,1),(3,1),(64621,1)]
    ⟨pr2, pr3, pr64621, trivial⟩ (by decide +kernel)
private theorem pr398581 : Nat.Prime 398581 :=
  certify 398581 2 19 [(2,2),(3,1),(5,1),(7,1),(13,1),(73,1)]
    ⟨pr2, pr3, pr5, pr7, pr13, pr73, trivial⟩ (by decide +kernel)
private theorem pr427001 : Nat.Prime 427001 :=
  certify 427001 6 19 [(2,3),(5,3),(7,1),(61,1)]
    ⟨pr2, pr5, pr7, pr61, trivial⟩ (by decide +kernel)
private theorem pr491041 : Nat.Prime 491041 :=
  certify 491041 7 19 [(2,5),(3,2),(5,1),(11,1),(31,1)]
    ⟨pr2, pr3, pr5, pr11, pr31, trivial⟩ (by decide +kernel)
private theorem pr683447 : Nat.Prime 683447 :=
  certify 683447 5 20 [(2,1),(71,1),(4813,1)]
    ⟨pr2, pr71, pr4813, trivial⟩ (by decide +kernel)
private theorem pr684757 : Nat.Prime 684757 :=
  certify 684757 5 20 [(2,2),(3,2),(23,1),(827,1)]
    ⟨pr2, pr3, pr23, pr827, trivial⟩ (by decide +kernel)
private theorem pr863693 : Nat.Prime 863693 :=
  certify 863693 2 20 [(2,2),(263,1),(821,1)]
    ⟨pr2, pr263, pr821, trivial⟩ (by decide +kernel)
private theorem pr920741 : Nat.Prime 920741 :=
  certify 920741 2 20 [(2,2),(5,1),(19,1),(2423,1)]
    ⟨pr2, pr5, pr19, pr2423, trivial⟩ (by decide +kernel)
private theorem pr990151 : Nat.Prime 990151 :=
  certify 990151 12 20 [(2,1),(3,1),(5,2),(7,1),(23,1),(41,1)]
    ⟨pr2, pr3, pr5, pr7, pr23, pr41, trivial⟩ (by decide +kernel)
private theorem pr1009153 : Nat.Prime 1009153 :=
  certify 1009153 5 20 [(2,9),(3,3),(73,1)]
    ⟨pr2, pr3, pr73, trivial⟩ (by decide +kernel)
private theorem pr1088053 : Nat.Prime 1088053 :=
  certify 1088053 2 21 [(2,2),(3,1),(7,1),(12953,1)]
    ⟨pr2, pr3, pr7, pr12953, trivial⟩ (by decide +kernel)
private theorem pr1170349 : Nat.Prime 1170349 :=
  certify 1170349 6 21 [(2,2),(3,1),(17,1),(5737,1)]
    ⟨pr2, pr3, pr17, pr5737, trivial⟩ (by decide +kernel)
private theorem pr1645747 : Nat.Prime 1645747 :=
  certify 1645747 2 21 [(2,1),(3,1),(59,1),(4649,1)]
    ⟨pr2, pr3, pr59, pr4649, trivial⟩ (by decide +kernel)
private theorem pr1682101 : Nat.Prime 1682101 :=
  certify 1682101 22 21 [(2,2),(3,3),(5,2),(7,1),(89,1)]
    ⟨pr2, pr3, pr5, pr7, pr89, trivial⟩ (by decide +kernel)
private theorem pr1956611 : Nat.Prime 1956611 :=
  certify 1956611 6 21 [(2,1),(5,1),(23,1),(47,1),(181,1)]
    ⟨pr2, pr5, pr23, pr47, pr181, trivial⟩ (by decide +kernel)
private theorem pr1988689 : Nat.Prime 1988689 :=
  certify 1988689 11 21 [(2,4),(3,1),(13,1),(3187,1)]
    ⟨pr2, pr3, pr13, pr3187, trivial⟩ (by decide +kernel)
private theorem pr2398471 : Nat.Prime 2398471 :=
  certify 2398471 3 22 [(2,1),(3,1),(5,1),(31,1),(2579,1)]
    ⟨pr2, pr3, pr5, pr31, pr2579, trivial⟩ (by decide +kernel)
private theorem pr3256411 : Nat.Prime 3256411 :=
  certify 3256411 11 22 [(2,1),(3,1),(5,1),(19,1),(29,1),(197,1)]
    ⟨pr2, pr3, pr5, pr19, pr29, pr197, trivial⟩ (by decide +kernel)
private theorem pr3348577 : Nat.Prime 3348577 :=
  certify 3348577 13 22 [(2,5),(3,2),(7,1),(11,1),(151,1)]
    ⟨pr2, pr3, pr7, pr11, pr151, trivial⟩ (by decide +kernel)
private theorem pr3500201 : Nat.Prime 3500201 :=
  certify 3500201 3 22 [(2,3),(5,2),(11,1),(37,1),(43,1)]
    ⟨pr2, pr5, pr11, pr37, pr43, trivial⟩ (by decide +kernel)
private theorem pr4609393 : Nat.Prime 4609393 :=
  certify 4609393 5 23 [(2,4),(3,1),(109,1),(881,1)]
    ⟨pr2, pr3, pr109, pr881, trivial⟩ (by decide +kernel)
private theorem pr4629817 : Nat.Prime 4629817 :=
  certify 4629817 10 23 [(2,3),(3,2),(64303,1)]
    ⟨pr2, pr3, pr64303, trivial⟩ (by decide +kernel)
private theorem pr4760281 : Nat.Prime 4760281 :=
  certify 4760281 23 23 [(2,3),(3,2),(5,1),(7,1),(1889,1)]
    ⟨pr2, pr3, pr5, pr7, pr1889, trivial⟩ (by decide +kernel)
private theorem pr4849081 : Nat.Prime 4849081 :=
  certify 4849081 11 23 [(2,3),(3,1),(5,1),(17,1),(2377,1)]
    ⟨pr2, pr3, pr5, pr17, pr2377, trivial⟩ (by decide +kernel)
private theorem pr5229043 : Nat.Prime 5229043 :=
  certify 5229043 26 23 [(2,1),(3,1),(7,1),(13,1),(61,1),(157,1)]
    ⟨pr2, pr3, pr7, pr13, pr61, pr157, trivial⟩ (by decide +kernel)
private theorem pr5591899 : Nat.Prime 5591899 :=
  certify 5591899 2 23 [(2,1),(3,2),(13,1),(23,1),(1039,1)]
    ⟨pr2, pr3, pr13, pr23, pr1039, trivial⟩ (by decide +kernel)
private theorem pr5885051 : Nat.Prime 5885051 :=
  certify 5885051 2 23 [(2,1),(5,2),(117701,1)]
    ⟨pr2, pr5, pr117701, trivial⟩ (by decide +kernel)
private theorem pr6294091 : Nat.Prime 6294091 :=
  certify 6294091 10 23 [(2,1),(3,1),(5,1),(11,1),(19073,1)]
    ⟨pr2, pr3, pr5, pr11, pr19073, trivial⟩ (by decide +kernel)
private theorem pr6376021 : Nat.Prime 6376021 :=
  certify 6376021 2 23 [(2,2),(3,1),(5,1),(7,1),(17,1),(19,1),(47,1)]
    ⟨pr2, pr3, pr5, pr7, pr17, pr19, pr47, trivial⟩ (by decide +kernel)
private theorem pr7668337 : Nat.Prime 7668337 :=
  certify 7668337 5 23 [(2,4),(3,1),(13,1),(12289,1)]
    ⟨pr2, pr3, pr13, pr12289, trivial⟩ (by decide +kernel)
private theorem pr8715961 : Nat.Prime 8715961 :=
  certify 8715961 17 24 [(2,3),(3,2),(5,1),(11,1),(31,1),(71,1)]
    ⟨pr2, pr3, pr5, pr11, pr31, pr71, trivial⟩ (by decide +kernel)
private theorem pr9170881 : Nat.Prime 9170881 :=
  certify 9170881 19 24 [(2,6),(3,1),(5,1),(41,1),(233,1)]
    ⟨pr2, pr3, pr5, pr41, pr233, trivial⟩ (by decide +kernel)
private theorem pr10332211 : Nat.Prime 10332211 :=
  certify 10332211 2 24 [(2,1),(3,1),(5,1),(7,1),(49201,1)]
    ⟨pr2, pr3, pr5, pr7, pr49201, trivial⟩ (by decide +kernel)
private theorem pr10378063 : Nat.Prime 10378063 :=
  certify 10378063 11 24 [(2,1),(3,2),(179,1),(3221,1)]
    ⟨pr2, pr3, pr179, pr3221, trivial⟩ (by decide +kernel)
private theorem pr11631811 : Nat.Prime 11631811 :=
  certify 11631811 2 24 [(2,1),(3,1),(5,1),(387727,1)]
    ⟨pr2, pr3, pr5, pr387727, trivial⟩ (by decide +kernel)
private theorem pr13931563 : Nat.Prime 13931563 :=
  certify 13931563 2 24 [(2,1),(3,1),(151,1),(15377,1)]
    ⟨pr2, pr3, pr151, pr15377, trivial⟩ (by decide +kernel)
private theorem pr20185213 : Nat.Prime 20185213 :=
  certify 20185213 2 25 [(2,2),(3,1),(1682101,1)]
    ⟨pr2, pr3, pr1682101, trivial⟩ (by decide +kernel)
private theorem pr27656359 : Nat.Prime 27656359 :=
  certify 27656359 3 25 [(2,1),(3,1),(4609393,1)]
    ⟨pr2, pr3, pr4609393, trivial⟩ (by decide +kernel)
private theorem pr28792661 : Nat.Prime 28792661 :=
  certify 28792661 2 25 [(2,2),(5,1),(13,1),(37,1),(41,1),(73,1)]
    ⟨pr2, pr5, pr13, pr37, pr41, pr73, trivial⟩ (by decide +kernel)
private theorem pr32009891 : Nat.Prime 32009891 :=
  certify 32009891 2 25 [(2,1),(5,1),(11,1),(290999,1)]
    ⟨pr2, pr5, pr11, pr290999, trivial⟩ (by decide +kernel)
private theorem pr34188181 : Nat.Prime 34188181 :=
  certify 34188181 7 26 [(2,2),(3,1),(5,1),(13,1),(53,1),(827,1)]
    ⟨pr2, pr3, pr5, pr13, pr53, pr827, trivial⟩ (by decide +kernel)
private theorem pr37066717 : Nat.Prime 37066717 :=
  certify 37066717 2 26 [(2,2),(3,2),(53,1),(19427,1)]
    ⟨pr2, pr3, pr53, pr19427, trivial⟩ (by decide +kernel)
private theorem pr39449441 : Nat.Prime 39449441 :=
  certify 39449441 7 26 [(2,5),(5,1),(79,1),(3121,1)]
    ⟨pr2, pr5, pr79, pr3121, trivial⟩ (by decide +kernel)
private theorem pr49100489 : Nat.Prime 49100489 :=
  certify 49100489 3 26 [(2,3),(17,1),(361033,1)]
    ⟨pr2, pr17, pr361033, trivial⟩ (by decide +kernel)
private theorem pr55918991 : Nat.Prime 55918991 :=
  certify 55918991 7 26 [(2,1),(5,1),(5591899,1)]
    ⟨pr2, pr5, pr5591899, trivial⟩ (by decide +kernel)
private theorem pr69617111 : Nat.Prime 69617111 :=
  certify 69617111 11 27 [(2,1),(5,1),(29,1),(240059,1)]
    ⟨pr2, pr5, pr29, pr240059, trivial⟩ (by decide +kernel)
private theorem pr73659281 : Nat.Prime 73659281 :=
  certify 73659281 3 27 [(2,4),(5,1),(920741,1)]
    ⟨pr2, pr5, pr920741, trivial⟩ (by decide +kernel)
private theorem pr127159831 : Nat.Prime 127159831 :=
  certify 127159831 6 27 [(2,1),(3,2),(5,1),(7,1),(17,1),(31,1),(383,1)]
    ⟨pr2, pr3, pr5, pr7, pr17, pr31, pr383, trivial⟩ (by decide +kernel)
private theorem pr239371661 : Nat.Prime 239371661 :=
  certify 239371661 2 28 [(2,2),(5,1),(11,1),(1088053,1)]
    ⟨pr2, pr5, pr11, pr1088053, trivial⟩ (by decide +kernel)
private theorem pr262209281 : Nat.Prime 262209281 :=
  certify 262209281 3 28 [(2,8),(5,1),(127,1),(1613,1)]
    ⟨pr2, pr5, pr127, pr1613, trivial⟩ (by decide +kernel)
private theorem pr1445413861 : Nat.Prime 1445413861 :=
  certify 1445413861 2 31 [(2,2),(3,2),(5,1),(11,1),(59,1),(12373,1)]
    ⟨pr2, pr3, pr5, pr11, pr59, pr12373, trivial⟩ (by decide +kernel)
private theorem pr4189129561 : Nat.Prime 4189129561 :=
  certify 4189129561 13 32 [(2,3),(3,2),(5,1),(7,2),(11,1),(21589,1)]
    ⟨pr2, pr3, pr5, pr7, pr11, pr21589, trivial⟩ (by decide +kernel)
private theorem pr9295132387 : Nat.Prime 9295132387 :=
  certify 9295132387 3 34 [(2,1),(3,1),(19,1),(41,1),(1988689,1)]
    ⟨pr2, pr3, pr19, pr41, pr1988689, trivial⟩ (by decide +kernel)
private theorem pr9352230341 : Nat.Prime 9352230341 :=
  certify 9352230341 2 34 [(2,2),(5,1),(101,1),(4629817,1)]
    ⟨pr2, pr5, pr101, pr4629817, trivial⟩ (by decide +kernel)
private theorem pr13080080081 : Nat.Prime 13080080081 :=
  certify 13080080081 3 34 [(2,4),(5,1),(71,1),(1433,1),(1607,1)]
    ⟨pr2, pr5, pr71, pr1433, pr1607, trivial⟩ (by decide +kernel)
private theorem pr20845133501 : Nat.Prime 20845133501 :=
  certify 20845133501 2 35 [(2,2),(5,3),(61,1),(683447,1)]
    ⟨pr2, pr5, pr61, pr683447, trivial⟩ (by decide +kernel)
private theorem pr26383494491 : Nat.Prime 26383494491 :=
  certify 26383494491 2 35 [(2,1),(5,1),(15493,1),(170293,1)]
    ⟨pr2, pr5, pr15493, pr170293, trivial⟩ (by decide +kernel)
private theorem pr193091463181 : Nat.Prime 193091463181 :=
  certify 193091463181 10 38 [(2,2),(3,2),(5,1),(7,1),(11,1),(13931563,1)]
    ⟨pr2, pr3, pr5, pr7, pr11, pr13931563, trivial⟩ (by decide +kernel)
private theorem pr232611722621 : Nat.Prime 232611722621 :=
  certify 232611722621 2 38 [(2,2),(5,1),(389,1),(3767,1),(7937,1)]
    ⟨pr2, pr5, pr389, pr3767, pr7937, trivial⟩ (by decide +kernel)
private theorem pr322099207841 : Nat.Prime 322099207841 :=
  certify 322099207841 3 39 [(2,5),(5,1),(41,1),(49100489,1)]
    ⟨pr2, pr5, pr41, pr49100489, trivial⟩ (by decide +kernel)
private theorem pr372649725281 : Nat.Prime 372649725281 :=
  certify 372649725281 3 39 [(2,5),(5,1),(7,1),(31,1),(71,1),(151169,1)]
    ⟨pr2, pr5, pr7, pr31, pr71, pr151169, trivial⟩ (by decide +kernel)
private theorem pr836561914831 : Nat.Prime 836561914831 :=
  certify 836561914831 6 40 [(2,1),(3,2),(5,1),(9295132387,1)]
    ⟨pr2, pr3, pr5, pr9295132387, trivial⟩ (by decide +kernel)
private theorem pr1653850268201 : Nat.Prime 1653850268201 :=
  certify 1653850268201 3 41 [(2,3),(5,2),(13,1),(23,1),(27656359,1)]
    ⟨pr2, pr5, pr13, pr23, pr27656359, trivial⟩ (by decide +kernel)
private theorem pr1957650063931 : Nat.Prime 1957650063931 :=
  certify 1957650063931 2 41 [(2,1),(3,2),(5,1),(11,1),(107,1),(1129,1),(16369,1)]
    ⟨pr2, pr3, pr5, pr11, pr107, pr1129, pr16369, trivial⟩ (by decide +kernel)
private theorem pr5695679040941 : Nat.Prime 5695679040941 :=
  certify 5695679040941 2 43 [(2,2),(5,1),(7,1),(2137,1),(3967,1),(4799,1)]
    ⟨pr2, pr5, pr7, pr2137, pr3967, pr4799, trivial⟩ (by decide +kernel)
private theorem pr76653970756001 : Nat.Prime 76653970756001 :=
  certify 76653970756001 3 47 [(2,5),(5,3),(11,1),(47,1),(37066717,1)]
    ⟨pr2, pr5, pr11, pr47, pr37066717, trivial⟩ (by decide +kernel)

private theorem failed21 : sigma 1 (sigma 1 (21^2)) ≠ 2*21*sigma 1 21 :=
  test_value 21 741 32 1120
    (sigma_cert 3 2 49 pr3 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 7 pr3 (by decide +kernel) (sigma_cert 7 1 1 pr7 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 247 pr3 (by decide +kernel) (sigma_cert 13 1 19 pr13 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed35 : sigma 1 (sigma 1 (35^2)) ≠ 2*35*sigma 1 35 :=
  test_value 35 1767 48 2560
    (sigma_cert 5 2 49 pr5 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 7 pr5 (by decide +kernel) (sigma_cert 7 1 1 pr7 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 589 pr3 (by decide +kernel) (sigma_cert 19 1 31 pr19 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed55 : sigma 1 (sigma 1 (55^2)) ≠ 2*55*sigma 1 55 :=
  test_value 55 4123 72 5120
    (sigma_cert 5 2 121 pr5 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 11 pr5 (by decide +kernel) (sigma_cert 11 1 1 pr11 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 589 pr7 (by decide +kernel) (sigma_cert 19 1 31 pr19 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed63 : sigma 1 (sigma 1 (63^2)) ≠ 2*63*sigma 1 63 :=
  test_value 63 6897 104 10640
    (sigma_cert 3 4 49 pr3 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 7 pr3 (by decide +kernel) (sigma_cert 7 1 1 pr7 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 2299 pr3 (by decide +kernel) (sigma_cert 11 2 19 pr11 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed75 : sigma 1 (sigma 1 (75^2)) ≠ 2*75*sigma 1 75 :=
  test_value 75 10153 124 12096
    (sigma_cert 3 2 625 pr3 (by decide +kernel) (sigma_cert 5 4 1 pr5 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 25 pr3 (by decide +kernel) (sigma_cert 5 2 1 pr5 (by decide +kernel) sigma_unit))
    (sigma_cert 11 1 923 pr11 (by decide +kernel) (sigma_cert 13 1 71 pr13 (by decide +kernel) (sigma_cert 71 1 1 pr71 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed87 : sigma 1 (sigma 1 (87^2)) ≠ 2*87*sigma 1 87 :=
  test_value 87 11323 120 12444
    (sigma_cert 3 2 841 pr3 (by decide +kernel) (sigma_cert 29 2 1 pr29 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 29 pr3 (by decide +kernel) (sigma_cert 29 1 1 pr29 (by decide +kernel) sigma_unit))
    (sigma_cert 13 2 67 pr13 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit)) (by decide +kernel)
private theorem failed91 : sigma 1 (sigma 1 (91^2)) ≠ 2*91*sigma 1 91 :=
  test_value 91 10431 112 16120
    (sigma_cert 7 2 169 pr7 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 13 pr7 (by decide +kernel) (sigma_cert 13 1 1 pr13 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 1159 pr3 (by decide +kernel) (sigma_cert 19 1 61 pr19 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed105 : sigma 1 (sigma 1 (105^2)) ≠ 2*105*sigma 1 105 :=
  test_value 105 22971 192 35840
    (sigma_cert 3 2 1225 pr3 (by decide +kernel) (sigma_cert 5 2 49 pr5 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 35 pr3 (by decide +kernel) (sigma_cert 5 1 7 pr5 (by decide +kernel) (sigma_cert 7 1 1 pr7 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 7657 pr3 (by decide +kernel) (sigma_cert 13 1 589 pr13 (by decide +kernel) (sigma_cert 19 1 31 pr19 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed115 : sigma 1 (sigma 1 (115^2)) ≠ 2*115*sigma 1 115 :=
  test_value 115 17143 144 20480
    (sigma_cert 5 2 529 pr5 (by decide +kernel) (sigma_cert 23 2 1 pr23 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 23 pr5 (by decide +kernel) (sigma_cert 23 1 1 pr23 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 2449 pr7 (by decide +kernel) (sigma_cert 31 1 79 pr31 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed119 : sigma 1 (sigma 1 (119^2)) ≠ 2*119*sigma 1 119 :=
  test_value 119 17499 144 24640
    (sigma_cert 7 2 289 pr7 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 17 pr7 (by decide +kernel) (sigma_cert 17 1 1 pr17 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 5833 pr3 (by decide +kernel) (sigma_cert 19 1 307 pr19 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed147 : sigma 1 (sigma 1 (147^2)) ≠ 2*147*sigma 1 147 :=
  test_value 147 36413 228 39228
    (sigma_cert 3 2 2401 pr3 (by decide +kernel) (sigma_cert 7 4 1 pr7 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 49 pr3 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 2801 pr13 (by decide +kernel) (sigma_cert 2801 1 1 pr2801 (by decide +kernel) sigma_unit)) (by decide +kernel)
private theorem failed165 : sigma 1 (sigma 1 (165^2)) ≠ 2*165*sigma 1 165 :=
  test_value 165 53599 288 71680
    (sigma_cert 3 2 3025 pr3 (by decide +kernel) (sigma_cert 5 2 121 pr5 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 55 pr3 (by decide +kernel) (sigma_cert 5 1 11 pr5 (by decide +kernel) (sigma_cert 11 1 1 pr11 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 7657 pr7 (by decide +kernel) (sigma_cert 13 1 589 pr13 (by decide +kernel) (sigma_cert 19 1 31 pr19 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed171 : sigma 1 (sigma 1 (171^2)) ≠ 2*171*sigma 1 171 :=
  test_value 171 46101 260 68096
    (sigma_cert 3 4 361 pr3 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 19 pr3 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 15367 pr3 (by decide +kernel) (sigma_cert 11 2 127 pr11 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed183 : sigma 1 (sigma 1 (183^2)) ≠ 2*183*sigma 1 183 :=
  test_value 183 49179 248 71736
    (sigma_cert 3 2 3721 pr3 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 61 pr3 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 16393 pr3 (by decide +kernel) (sigma_cert 13 2 97 pr13 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed187 : sigma 1 (sigma 1 (187^2)) ≠ 2*187*sigma 1 187 :=
  test_value 187 40831 216 49280
    (sigma_cert 11 2 289 pr11 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit))
    (sigma_cert 11 1 17 pr11 (by decide +kernel) (sigma_cert 17 1 1 pr17 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 5833 pr7 (by decide +kernel) (sigma_cert 19 1 307 pr19 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed201 : sigma 1 (sigma 1 (201^2)) ≠ 2*201*sigma 1 201 :=
  test_value 201 59241 272 102144
    (sigma_cert 3 2 4489 pr3 (by decide +kernel) (sigma_cert 67 2 1 pr67 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 67 pr3 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 19747 pr3 (by decide +kernel) (sigma_cert 7 2 403 pr7 (by decide +kernel) (sigma_cert 13 1 31 pr13 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed203 : sigma 1 (sigma 1 (203^2)) ≠ 2*203*sigma 1 203 :=
  test_value 203 49647 240 76160
    (sigma_cert 7 2 841 pr7 (by decide +kernel) (sigma_cert 29 2 1 pr29 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 29 pr7 (by decide +kernel) (sigma_cert 29 1 1 pr29 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 16549 pr3 (by decide +kernel) (sigma_cert 13 1 1273 pr13 (by decide +kernel) (sigma_cert 19 1 67 pr19 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed231 : sigma 1 (sigma 1 (231^2)) ≠ 2*231*sigma 1 231 :=
  test_value 231 98553 384 170688
    (sigma_cert 3 2 5929 pr3 (by decide +kernel) (sigma_cert 7 2 121 pr7 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 77 pr3 (by decide +kernel) (sigma_cert 7 1 11 pr7 (by decide +kernel) (sigma_cert 11 1 1 pr11 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 32851 pr3 (by decide +kernel) (sigma_cert 7 1 4693 pr7 (by decide +kernel) (sigma_cert 13 1 361 pr13 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed237 : sigma 1 (sigma 1 (237^2)) ≠ 2*237*sigma 1 237 :=
  test_value 237 82173 320 140448
    (sigma_cert 3 2 6241 pr3 (by decide +kernel) (sigma_cert 79 2 1 pr79 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 79 pr3 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 27391 pr3 (by decide +kernel) (sigma_cert 7 2 559 pr7 (by decide +kernel) (sigma_cert 13 1 43 pr13 (by decide +kernel) (sigma_cert 43 1 1 pr43 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed247 : sigma 1 (sigma 1 (247^2)) ≠ 2*247*sigma 1 247 :=
  test_value 247 69723 280 103168
    (sigma_cert 13 2 361 pr13 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 19 pr13 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 7747 pr3 (by decide +kernel) (sigma_cert 61 1 127 pr61 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed265 : sigma 1 (sigma 1 (265^2)) ≠ 2*265*sigma 1 265 :=
  test_value 265 88753 324 104960
    (sigma_cert 5 2 2809 pr5 (by decide +kernel) (sigma_cert 53 2 1 pr53 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 53 pr5 (by decide +kernel) (sigma_cert 53 1 1 pr53 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 12679 pr7 (by decide +kernel) (sigma_cert 31 1 409 pr31 (by decide +kernel) (sigma_cert 409 1 1 pr409 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed273 : sigma 1 (sigma 1 (273^2)) ≠ 2*273*sigma 1 273 :=
  test_value 273 135603 448 225680
    (sigma_cert 3 2 8281 pr3 (by decide +kernel) (sigma_cert 7 2 169 pr7 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 91 pr3 (by decide +kernel) (sigma_cert 7 1 13 pr7 (by decide +kernel) (sigma_cert 13 1 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 15067 pr3 (by decide +kernel) (sigma_cert 13 1 1159 pr13 (by decide +kernel) (sigma_cert 19 1 61 pr19 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed315 : sigma 1 (sigma 1 (315^2)) ≠ 2*315*sigma 1 315 :=
  test_value 315 213807 624 340480
    (sigma_cert 3 4 1225 pr3 (by decide +kernel) (sigma_cert 5 2 49 pr5 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 35 pr3 (by decide +kernel) (sigma_cert 5 1 7 pr5 (by decide +kernel) (sigma_cert 7 1 1 pr7 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 71269 pr3 (by decide +kernel) (sigma_cert 11 2 589 pr11 (by decide +kernel) (sigma_cert 19 1 31 pr19 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed321 : sigma 1 (sigma 1 (321^2)) ≠ 2*321*sigma 1 321 :=
  test_value 321 150241 432 187392
    (sigma_cert 3 2 11449 pr3 (by decide +kernel) (sigma_cert 107 2 1 pr107 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 107 pr3 (by decide +kernel) (sigma_cert 107 1 1 pr107 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 21463 pr7 (by decide +kernel) (sigma_cert 13 2 127 pr13 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed339 : sigma 1 (sigma 1 (339^2)) ≠ 2*339*sigma 1 339 :=
  test_value 339 167479 456 181536
    (sigma_cert 3 2 12769 pr3 (by decide +kernel) (sigma_cert 113 2 1 pr113 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 113 pr3 (by decide +kernel) (sigma_cert 113 1 1 pr113 (by decide +kernel) sigma_unit))
    (sigma_cert 13 2 991 pr13 (by decide +kernel) (sigma_cert 991 1 1 pr991 (by decide +kernel) sigma_unit)) (by decide +kernel)
private theorem failed345 : sigma 1 (sigma 1 (345^2)) ≠ 2*345*sigma 1 345 :=
  test_value 345 222859 576 286720
    (sigma_cert 3 2 13225 pr3 (by decide +kernel) (sigma_cert 5 2 529 pr5 (by decide +kernel) (sigma_cert 23 2 1 pr23 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 115 pr3 (by decide +kernel) (sigma_cert 5 1 23 pr5 (by decide +kernel) (sigma_cert 23 1 1 pr23 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 31837 pr7 (by decide +kernel) (sigma_cert 13 1 2449 pr13 (by decide +kernel) (sigma_cert 31 1 79 pr31 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed357 : sigma 1 (sigma 1 (357^2)) ≠ 2*357*sigma 1 357 :=
  test_value 357 227487 576 344960
    (sigma_cert 3 2 14161 pr3 (by decide +kernel) (sigma_cert 7 2 289 pr7 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 119 pr3 (by decide +kernel) (sigma_cert 7 1 17 pr7 (by decide +kernel) (sigma_cert 17 1 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 75829 pr3 (by decide +kernel) (sigma_cert 13 1 5833 pr13 (by decide +kernel) (sigma_cert 19 1 307 pr19 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed363 : sigma 1 (sigma 1 (363^2)) ≠ 2*363*sigma 1 363 :=
  test_value 363 209365 532 270648
    (sigma_cert 3 2 14641 pr3 (by decide +kernel) (sigma_cert 11 4 1 pr11 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 121 pr3 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 41873 pr5 (by decide +kernel) (sigma_cert 13 1 3221 pr13 (by decide +kernel) (sigma_cert 3221 1 1 pr3221 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed399 : sigma 1 (sigma 1 (399^2)) ≠ 2*399*sigma 1 399 :=
  test_value 399 282321 640 465920
    (sigma_cert 3 2 17689 pr3 (by decide +kernel) (sigma_cert 7 2 361 pr7 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 133 pr3 (by decide +kernel) (sigma_cert 7 1 19 pr7 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 31369 pr3 (by decide +kernel) (sigma_cert 13 1 2413 pr13 (by decide +kernel) (sigma_cert 19 1 127 pr19 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed403 : sigma 1 (sigma 1 (403^2)) ≠ 2*403*sigma 1 403 :=
  test_value 403 181719 448 267592
    (sigma_cert 13 2 961 pr13 (by decide +kernel) (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 31 pr13 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 20191 pr3 (by decide +kernel) (sigma_cert 61 1 331 pr61 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed413 : sigma 1 (sigma 1 (413^2)) ≠ 2*413*sigma 1 413 :=
  test_value 413 201837 480 283360
    (sigma_cert 7 2 3481 pr7 (by decide +kernel) (sigma_cert 59 2 1 pr59 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 59 pr7 (by decide +kernel) (sigma_cert 59 1 1 pr59 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 67279 pr3 (by decide +kernel) (sigma_cert 19 1 3541 pr19 (by decide +kernel) (sigma_cert 3541 1 1 pr3541 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed415 : sigma 1 (sigma 1 (415^2)) ≠ 2*415*sigma 1 415 :=
  test_value 415 216163 504 235520
    (sigma_cert 5 2 6889 pr5 (by decide +kernel) (sigma_cert 83 2 1 pr83 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 83 pr5 (by decide +kernel) (sigma_cert 83 1 1 pr83 (by decide +kernel) sigma_unit))
    (sigma_cert 19 1 11377 pr19 (by decide +kernel) (sigma_cert 31 1 367 pr31 (by decide +kernel) (sigma_cert 367 1 1 pr367 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed417 : sigma 1 (sigma 1 (417^2)) ≠ 2*417*sigma 1 417 :=
  test_value 417 252993 560 366000
    (sigma_cert 3 2 19321 pr3 (by decide +kernel) (sigma_cert 139 2 1 pr139 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 139 pr3 (by decide +kernel) (sigma_cert 139 1 1 pr139 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 84331 pr3 (by decide +kernel) (sigma_cert 13 2 499 pr13 (by decide +kernel) (sigma_cert 499 1 1 pr499 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed427 : sigma 1 (sigma 1 (427^2)) ≠ 2*427*sigma 1 427 :=
  test_value 427 215631 496 356720
    (sigma_cert 7 2 3721 pr7 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 61 pr7 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 23959 pr3 (by decide +kernel) (sigma_cert 13 1 1843 pr13 (by decide +kernel) (sigma_cert 19 1 97 pr19 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed435 : sigma 1 (sigma 1 (435^2)) ≠ 2*435*sigma 1 435 :=
  test_value 435 351013 720 398208
    (sigma_cert 3 2 21025 pr3 (by decide +kernel) (sigma_cert 5 2 841 pr5 (by decide +kernel) (sigma_cert 29 2 1 pr29 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 145 pr3 (by decide +kernel) (sigma_cert 5 1 29 pr5 (by decide +kernel) (sigma_cert 29 1 1 pr29 (by decide +kernel) sigma_unit)))
    (sigma_cert 13 2 2077 pr13 (by decide +kernel) (sigma_cert 31 1 67 pr31 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed455 : sigma 1 (sigma 1 (455^2)) ≠ 2*455*sigma 1 455 :=
  test_value 455 323361 672 515840
    (sigma_cert 5 2 8281 pr5 (by decide +kernel) (sigma_cert 7 2 169 pr7 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 91 pr5 (by decide +kernel) (sigma_cert 7 1 13 pr7 (by decide +kernel) (sigma_cert 13 1 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 35929 pr3 (by decide +kernel) (sigma_cert 19 1 1891 pr19 (by decide +kernel) (sigma_cert 31 1 61 pr31 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed481 : sigma 1 (sigma 1 (481^2)) ≠ 2*481*sigma 1 481 :=
  test_value 481 257481 532 438464
    (sigma_cert 13 2 1369 pr13 (by decide +kernel) (sigma_cert 37 2 1 pr37 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 37 pr13 (by decide +kernel) (sigma_cert 37 1 1 pr37 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 28609 pr3 (by decide +kernel) (sigma_cert 7 1 4087 pr7 (by decide +kernel) (sigma_cert 61 1 67 pr61 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed483 : sigma 1 (sigma 1 (483^2)) ≠ 2*483*sigma 1 483 :=
  test_value 483 409773 768 716800
    (sigma_cert 3 2 25921 pr3 (by decide +kernel) (sigma_cert 7 2 529 pr7 (by decide +kernel) (sigma_cert 23 2 1 pr23 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 161 pr3 (by decide +kernel) (sigma_cert 7 1 23 pr7 (by decide +kernel) (sigma_cert 23 1 1 pr23 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 136591 pr3 (by decide +kernel) (sigma_cert 7 1 19513 pr7 (by decide +kernel) (sigma_cert 13 1 1501 pr13 (by decide +kernel) (sigma_cert 19 1 79 pr19 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed485 : sigma 1 (sigma 1 (485^2)) ≠ 2*485*sigma 1 485 :=
  test_value 485 294717 588 405760
    (sigma_cert 5 2 9409 pr5 (by decide +kernel) (sigma_cert 97 2 1 pr97 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 97 pr5 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 98239 pr3 (by decide +kernel) (sigma_cert 31 1 3169 pr31 (by decide +kernel) (sigma_cert 3169 1 1 pr3169 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed493 : sigma 1 (sigma 1 (493^2)) ≠ 2*493*sigma 1 493 :=
  test_value 493 267397 540 293216
    (sigma_cert 17 2 841 pr17 (by decide +kernel) (sigma_cert 29 2 1 pr29 (by decide +kernel) sigma_unit))
    (sigma_cert 17 1 29 pr17 (by decide +kernel) (sigma_cert 29 1 1 pr29 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 20569 pr13 (by decide +kernel) (sigma_cert 67 1 307 pr67 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed495 : sigma 1 (sigma 1 (495^2)) ≠ 2*495*sigma 1 495 :=
  test_value 495 498883 936 680960
    (sigma_cert 3 4 3025 pr3 (by decide +kernel) (sigma_cert 5 2 121 pr5 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 55 pr3 (by decide +kernel) (sigma_cert 5 1 11 pr5 (by decide +kernel) (sigma_cert 11 1 1 pr11 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 71269 pr7 (by decide +kernel) (sigma_cert 11 2 589 pr11 (by decide +kernel) (sigma_cert 19 1 31 pr19 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed507 : sigma 1 (sigma 1 (507^2)) ≠ 2*507*sigma 1 507 :=
  test_value 507 402233 732 433188
    (sigma_cert 3 2 28561 pr3 (by decide +kernel) (sigma_cert 13 4 1 pr13 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 169 pr3 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 30941 pr13 (by decide +kernel) (sigma_cert 30941 1 1 pr30941 (by decide +kernel) sigma_unit)) (by decide +kernel)
private theorem failed525 : sigma 1 (sigma 1 (525^2)) ≠ 2*525*sigma 1 525 :=
  test_value 525 578721 992 967680
    (sigma_cert 3 2 30625 pr3 (by decide +kernel) (sigma_cert 5 4 49 pr5 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 175 pr3 (by decide +kernel) (sigma_cert 5 2 7 pr5 (by decide +kernel) (sigma_cert 7 1 1 pr7 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 192907 pr3 (by decide +kernel) (sigma_cert 11 1 17537 pr11 (by decide +kernel) (sigma_cert 13 1 1349 pr13 (by decide +kernel) (sigma_cert 19 1 71 pr19 (by decide +kernel) (sigma_cert 71 1 1 pr71 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed559 : sigma 1 (sigma 1 (559^2)) ≠ 2*559*sigma 1 559 :=
  test_value 559 346419 616 509392
    (sigma_cert 13 2 1849 pr13 (by decide +kernel) (sigma_cert 43 2 1 pr43 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 43 pr13 (by decide +kernel) (sigma_cert 43 1 1 pr43 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 38491 pr3 (by decide +kernel) (sigma_cert 61 1 631 pr61 (by decide +kernel) (sigma_cert 631 1 1 pr631 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed561 : sigma 1 (sigma 1 (561^2)) ≠ 2*561*sigma 1 561 :=
  test_value 561 530803 864 689920
    (sigma_cert 3 2 34969 pr3 (by decide +kernel) (sigma_cert 11 2 289 pr11 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 187 pr3 (by decide +kernel) (sigma_cert 11 1 17 pr11 (by decide +kernel) (sigma_cert 17 1 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 75829 pr7 (by decide +kernel) (sigma_cert 13 1 5833 pr13 (by decide +kernel) (sigma_cert 19 1 307 pr19 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed567 : sigma 1 (sigma 1 (567^2)) ≠ 2*567*sigma 1 567 :=
  test_value 567 560937 968 848960
    (sigma_cert 3 8 49 pr3 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit))
    (sigma_cert 3 4 7 pr3 (by decide +kernel) (sigma_cert 7 1 1 pr7 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 186979 pr3 (by decide +kernel) (sigma_cert 13 1 14383 pr13 (by decide +kernel) (sigma_cert 19 1 757 pr19 (by decide +kernel) (sigma_cert 757 1 1 pr757 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed573 : sigma 1 (sigma 1 (573^2)) ≠ 2*573*sigma 1 573 :=
  test_value 573 476749 768 609280
    (sigma_cert 3 2 36481 pr3 (by decide +kernel) (sigma_cert 191 2 1 pr191 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 191 pr3 (by decide +kernel) (sigma_cert 191 1 1 pr191 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 68107 pr7 (by decide +kernel) (sigma_cert 13 3 31 pr13 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed595 : sigma 1 (sigma 1 (595^2)) ≠ 2*595*sigma 1 595 :=
  test_value 595 542469 864 788480
    (sigma_cert 5 2 14161 pr5 (by decide +kernel) (sigma_cert 7 2 289 pr7 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 119 pr5 (by decide +kernel) (sigma_cert 7 1 17 pr7 (by decide +kernel) (sigma_cert 17 1 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 180823 pr3 (by decide +kernel) (sigma_cert 19 1 9517 pr19 (by decide +kernel) (sigma_cert 31 1 307 pr31 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed611 : sigma 1 (sigma 1 (611^2)) ≠ 2*611*sigma 1 611 :=
  test_value 611 413031 672 575016
    (sigma_cert 13 2 2209 pr13 (by decide +kernel) (sigma_cert 47 2 1 pr47 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 47 pr13 (by decide +kernel) (sigma_cert 47 1 1 pr47 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 137677 pr3 (by decide +kernel) (sigma_cert 37 1 3721 pr37 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed629 : sigma 1 (sigma 1 (629^2)) ≠ 2*629*sigma 1 629 :=
  test_value 629 431949 684 670208
    (sigma_cert 17 2 1369 pr17 (by decide +kernel) (sigma_cert 37 2 1 pr37 (by decide +kernel) sigma_unit))
    (sigma_cert 17 1 37 pr17 (by decide +kernel) (sigma_cert 37 1 1 pr37 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 143983 pr3 (by decide +kernel) (sigma_cert 7 1 20569 pr7 (by decide +kernel) (sigma_cert 67 1 307 pr67 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed635 : sigma 1 (sigma 1 (635^2)) ≠ 2*635*sigma 1 635 :=
  test_value 635 503967 768 693760
    (sigma_cert 5 2 16129 pr5 (by decide +kernel) (sigma_cert 127 2 1 pr127 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 127 pr5 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 167989 pr3 (by decide +kernel) (sigma_cert 31 1 5419 pr31 (by decide +kernel) (sigma_cert 5419 1 1 pr5419 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed649 : sigma 1 (sigma 1 (649^2)) ≠ 2*649*sigma 1 649 :=
  test_value 649 470953 720 566720
    (sigma_cert 11 2 3481 pr11 (by decide +kernel) (sigma_cert 59 2 1 pr59 (by decide +kernel) sigma_unit))
    (sigma_cert 11 1 59 pr11 (by decide +kernel) (sigma_cert 59 1 1 pr59 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 67279 pr7 (by decide +kernel) (sigma_cert 19 1 3541 pr19 (by decide +kernel) (sigma_cert 3541 1 1 pr3541 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed651 : sigma 1 (sigma 1 (651^2)) ≠ 2*651*sigma 1 651 :=
  test_value 651 735813 1024 1208480
    (sigma_cert 3 2 47089 pr3 (by decide +kernel) (sigma_cert 7 2 961 pr7 (by decide +kernel) (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 217 pr3 (by decide +kernel) (sigma_cert 7 1 31 pr7 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 81757 pr3 (by decide +kernel) (sigma_cert 13 1 6289 pr13 (by decide +kernel) (sigma_cert 19 1 331 pr19 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed665 : sigma 1 (sigma 1 (665^2)) ≠ 2*665*sigma 1 665 :=
  test_value 665 673227 960 1064960
    (sigma_cert 5 2 17689 pr5 (by decide +kernel) (sigma_cert 7 2 361 pr7 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 133 pr5 (by decide +kernel) (sigma_cert 7 1 19 pr7 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 74803 pr3 (by decide +kernel) (sigma_cert 19 1 3937 pr19 (by decide +kernel) (sigma_cert 31 1 127 pr31 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed693 : sigma 1 (sigma 1 (693^2)) ≠ 2*693*sigma 1 693 :=
  test_value 693 917301 1248 1621536
    (sigma_cert 3 4 5929 pr3 (by decide +kernel) (sigma_cert 7 2 121 pr7 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 77 pr3 (by decide +kernel) (sigma_cert 7 1 11 pr7 (by decide +kernel) (sigma_cert 11 1 1 pr11 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 305767 pr3 (by decide +kernel) (sigma_cert 7 1 43681 pr7 (by decide +kernel) (sigma_cert 11 2 361 pr11 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed695 : sigma 1 (sigma 1 (695^2)) ≠ 2*695*sigma 1 695 :=
  test_value 695 603291 840 896000
    (sigma_cert 5 2 19321 pr5 (by decide +kernel) (sigma_cert 139 2 1 pr139 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 139 pr5 (by decide +kernel) (sigma_cert 139 1 1 pr139 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 201097 pr3 (by decide +kernel) (sigma_cert 13 1 15469 pr13 (by decide +kernel) (sigma_cert 31 1 499 pr31 (by decide +kernel) (sigma_cert 499 1 1 pr499 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed707 : sigma 1 (sigma 1 (707^2)) ≠ 2*707*sigma 1 707 :=
  test_value 707 587271 816 824320
    (sigma_cert 7 2 10201 pr7 (by decide +kernel) (sigma_cert 101 2 1 pr101 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 101 pr7 (by decide +kernel) (sigma_cert 101 1 1 pr101 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 195757 pr3 (by decide +kernel) (sigma_cert 19 1 10303 pr19 (by decide +kernel) (sigma_cert 10303 1 1 pr10303 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed715 : sigma 1 (sigma 1 (715^2)) ≠ 2*715*sigma 1 715 :=
  test_value 715 754509 1008 1269760
    (sigma_cert 5 2 20449 pr5 (by decide +kernel) (sigma_cert 11 2 169 pr11 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 143 pr5 (by decide +kernel) (sigma_cert 11 1 13 pr11 (by decide +kernel) (sigma_cert 13 1 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 251503 pr3 (by decide +kernel) (sigma_cert 7 1 35929 pr7 (by decide +kernel) (sigma_cert 19 1 1891 pr19 (by decide +kernel) (sigma_cert 31 1 61 pr31 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed741 : sigma 1 (sigma 1 (741^2)) ≠ 2*741*sigma 1 741 :=
  test_value 741 906399 1120 1444352
    (sigma_cert 3 2 61009 pr3 (by decide +kernel) (sigma_cert 13 2 361 pr13 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 247 pr3 (by decide +kernel) (sigma_cert 13 1 19 pr13 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 100711 pr3 (by decide +kernel) (sigma_cert 13 1 7747 pr13 (by decide +kernel) (sigma_cert 61 1 127 pr61 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed749 : sigma 1 (sigma 1 (749^2)) ≠ 2*749*sigma 1 749 :=
  test_value 749 658749 864 1146880
    (sigma_cert 7 2 11449 pr7 (by decide +kernel) (sigma_cert 107 2 1 pr107 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 107 pr7 (by decide +kernel) (sigma_cert 107 1 1 pr107 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 219583 pr3 (by decide +kernel) (sigma_cert 7 1 31369 pr7 (by decide +kernel) (sigma_cert 13 1 2413 pr13 (by decide +kernel) (sigma_cert 19 1 127 pr19 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed777 : sigma 1 (sigma 1 (777^2)) ≠ 2*777*sigma 1 777 :=
  test_value 777 1042587 1216 1980160
    (sigma_cert 3 2 67081 pr3 (by decide +kernel) (sigma_cert 7 2 1369 pr7 (by decide +kernel) (sigma_cert 37 2 1 pr37 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 259 pr3 (by decide +kernel) (sigma_cert 7 1 37 pr7 (by decide +kernel) (sigma_cert 37 1 1 pr37 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 115843 pr3 (by decide +kernel) (sigma_cert 7 1 16549 pr7 (by decide +kernel) (sigma_cert 13 1 1273 pr13 (by decide +kernel) (sigma_cert 19 1 67 pr19 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed785 : sigma 1 (sigma 1 (785^2)) ≠ 2*785*sigma 1 785 :=
  test_value 785 769017 948 1058560
    (sigma_cert 5 2 24649 pr5 (by decide +kernel) (sigma_cert 157 2 1 pr157 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 157 pr5 (by decide +kernel) (sigma_cert 157 1 1 pr157 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 256339 pr3 (by decide +kernel) (sigma_cert 31 1 8269 pr31 (by decide +kernel) (sigma_cert 8269 1 1 pr8269 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed791 : sigma 1 (sigma 1 (791^2)) ≠ 2*791*sigma 1 791 :=
  test_value 791 734331 912 1111040
    (sigma_cert 7 2 12769 pr7 (by decide +kernel) (sigma_cert 113 2 1 pr113 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 113 pr7 (by decide +kernel) (sigma_cert 113 1 1 pr113 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 244777 pr3 (by decide +kernel) (sigma_cert 13 1 18829 pr13 (by decide +kernel) (sigma_cert 19 1 991 pr19 (by decide +kernel) (sigma_cert 991 1 1 pr991 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed793 : sigma 1 (sigma 1 (793^2)) ≠ 2*793*sigma 1 793 :=
  test_value 793 692289 868 1105832
    (sigma_cert 13 2 3721 pr13 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 61 pr13 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 76921 pr3 (by decide +kernel) (sigma_cert 13 1 5917 pr13 (by decide +kernel) (sigma_cert 61 1 97 pr61 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed795 : sigma 1 (sigma 1 (795^2)) ≠ 2*795*sigma 1 795 :=
  test_value 795 1153789 1296 1469440
    (sigma_cert 3 2 70225 pr3 (by decide +kernel) (sigma_cert 5 2 2809 pr5 (by decide +kernel) (sigma_cert 53 2 1 pr53 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 265 pr3 (by decide +kernel) (sigma_cert 5 1 53 pr5 (by decide +kernel) (sigma_cert 53 1 1 pr53 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 164827 pr7 (by decide +kernel) (sigma_cert 13 1 12679 pr13 (by decide +kernel) (sigma_cert 31 1 409 pr31 (by decide +kernel) (sigma_cert 409 1 1 pr409 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed805 : sigma 1 (sigma 1 (805^2)) ≠ 2*805*sigma 1 805 :=
  test_value 805 977151 1152 1638400
    (sigma_cert 5 2 25921 pr5 (by decide +kernel) (sigma_cert 7 2 529 pr7 (by decide +kernel) (sigma_cert 23 2 1 pr23 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 161 pr5 (by decide +kernel) (sigma_cert 7 1 23 pr7 (by decide +kernel) (sigma_cert 23 1 1 pr23 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 325717 pr3 (by decide +kernel) (sigma_cert 7 1 46531 pr7 (by decide +kernel) (sigma_cert 19 1 2449 pr19 (by decide +kernel) (sigma_cert 31 1 79 pr31 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed815 : sigma 1 (sigma 1 (815^2)) ≠ 2*815*sigma 1 815 :=
  test_value 815 828723 984 1392640
    (sigma_cert 5 2 26569 pr5 (by decide +kernel) (sigma_cert 163 2 1 pr163 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 163 pr5 (by decide +kernel) (sigma_cert 163 1 1 pr163 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 276241 pr3 (by decide +kernel) (sigma_cert 7 1 39463 pr7 (by decide +kernel) (sigma_cert 19 1 2077 pr19 (by decide +kernel) (sigma_cert 31 1 67 pr31 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed819 : sigma 1 (sigma 1 (819^2)) ≠ 2*819*sigma 1 819 :=
  test_value 819 1262151 1456 2143960
    (sigma_cert 3 4 8281 pr3 (by decide +kernel) (sigma_cert 7 2 169 pr7 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 91 pr3 (by decide +kernel) (sigma_cert 7 1 13 pr7 (by decide +kernel) (sigma_cert 13 1 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 140239 pr3 (by decide +kernel) (sigma_cert 11 2 1159 pr11 (by decide +kernel) (sigma_cert 19 1 61 pr19 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed855 : sigma 1 (sigma 1 (855^2)) ≠ 2*855*sigma 1 855 :=
  test_value 855 1429131 1560 2179072
    (sigma_cert 3 4 9025 pr3 (by decide +kernel) (sigma_cert 5 2 361 pr5 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 95 pr3 (by decide +kernel) (sigma_cert 5 1 19 pr5 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 476377 pr3 (by decide +kernel) (sigma_cert 11 2 3937 pr11 (by decide +kernel) (sigma_cert 31 1 127 pr31 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed861 : sigma 1 (sigma 1 (861^2)) ≠ 2*861*sigma 1 861 :=
  test_value 861 1276743 1344 1930880
    (sigma_cert 3 2 82369 pr3 (by decide +kernel) (sigma_cert 7 2 1681 pr7 (by decide +kernel) (sigma_cert 41 2 1 pr41 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 287 pr3 (by decide +kernel) (sigma_cert 7 1 41 pr7 (by decide +kernel) (sigma_cert 41 1 1 pr41 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 425581 pr3 (by decide +kernel) (sigma_cert 13 1 32737 pr13 (by decide +kernel) (sigma_cert 19 1 1723 pr19 (by decide +kernel) (sigma_cert 1723 1 1 pr1723 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed869 : sigma 1 (sigma 1 (869^2)) ≠ 2*869*sigma 1 869 :=
  test_value 869 840693 960 1408000
    (sigma_cert 11 2 6241 pr11 (by decide +kernel) (sigma_cert 79 2 1 pr79 (by decide +kernel) sigma_unit))
    (sigma_cert 11 1 79 pr11 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 280231 pr3 (by decide +kernel) (sigma_cert 7 3 817 pr7 (by decide +kernel) (sigma_cert 19 1 43 pr19 (by decide +kernel) (sigma_cert 43 1 1 pr43 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed871 : sigma 1 (sigma 1 (871^2)) ≠ 2*871*sigma 1 871 :=
  test_value 871 833931 952 1470144
    (sigma_cert 13 2 4489 pr13 (by decide +kernel) (sigma_cert 67 2 1 pr67 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 67 pr13 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 92659 pr3 (by decide +kernel) (sigma_cert 7 2 1891 pr7 (by decide +kernel) (sigma_cert 31 1 61 pr31 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed893 : sigma 1 (sigma 1 (893^2)) ≠ 2*893*sigma 1 893 :=
  test_value 893 859917 960 1206272
    (sigma_cert 19 2 2209 pr19 (by decide +kernel) (sigma_cert 47 2 1 pr47 (by decide +kernel) sigma_unit))
    (sigma_cert 19 1 47 pr19 (by decide +kernel) (sigma_cert 47 1 1 pr47 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 286639 pr3 (by decide +kernel) (sigma_cert 37 1 7747 pr37 (by decide +kernel) (sigma_cert 61 1 127 pr61 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed903 : sigma 1 (sigma 1 (903^2)) ≠ 2*903*sigma 1 903 :=
  test_value 903 1402713 1408 2300480
    (sigma_cert 3 2 90601 pr3 (by decide +kernel) (sigma_cert 7 2 1849 pr7 (by decide +kernel) (sigma_cert 43 2 1 pr43 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 301 pr3 (by decide +kernel) (sigma_cert 7 1 43 pr7 (by decide +kernel) (sigma_cert 43 1 1 pr43 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 155857 pr3 (by decide +kernel) (sigma_cert 13 1 11989 pr13 (by decide +kernel) (sigma_cert 19 1 631 pr19 (by decide +kernel) (sigma_cert 631 1 1 pr631 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed905 : sigma 1 (sigma 1 (905^2)) ≠ 2*905*sigma 1 905 :=
  test_value 905 1021233 1092 1433600
    (sigma_cert 5 2 32761 pr5 (by decide +kernel) (sigma_cert 181 2 1 pr181 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 181 pr5 (by decide +kernel) (sigma_cert 181 1 1 pr181 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 340411 pr3 (by decide +kernel) (sigma_cert 31 1 10981 pr31 (by decide +kernel) (sigma_cert 79 1 139 pr79 (by decide +kernel) (sigma_cert 139 1 1 pr139 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed915 : sigma 1 (sigma 1 (915^2)) ≠ 2*915*sigma 1 915 :=
  test_value 915 1524549 1488 2295552
    (sigma_cert 3 2 93025 pr3 (by decide +kernel) (sigma_cert 5 2 3721 pr5 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 305 pr3 (by decide +kernel) (sigma_cert 5 1 61 pr5 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 508183 pr3 (by decide +kernel) (sigma_cert 13 2 3007 pr13 (by decide +kernel) (sigma_cert 31 1 97 pr31 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed935 : sigma 1 (sigma 1 (935^2)) ≠ 2*935*sigma 1 935 :=
  test_value 935 1265761 1296 1576960
    (sigma_cert 5 2 34969 pr5 (by decide +kernel) (sigma_cert 11 2 289 pr11 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 187 pr5 (by decide +kernel) (sigma_cert 11 1 17 pr11 (by decide +kernel) (sigma_cert 17 1 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 180823 pr7 (by decide +kernel) (sigma_cert 19 1 9517 pr19 (by decide +kernel) (sigma_cert 31 1 307 pr31 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed945 : sigma 1 (sigma 1 (945^2)) ≠ 2*945*sigma 1 945 :=
  test_value 945 1931331 1920 2800640
    (sigma_cert 3 6 1225 pr3 (by decide +kernel) (sigma_cert 5 2 49 pr5 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 3 35 pr3 (by decide +kernel) (sigma_cert 5 1 7 pr5 (by decide +kernel) (sigma_cert 7 1 1 pr7 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 643777 pr3 (by decide +kernel) (sigma_cert 19 1 33883 pr19 (by decide +kernel) (sigma_cert 31 1 1093 pr31 (by decide +kernel) (sigma_cert 1093 1 1 pr1093 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed949 : sigma 1 (sigma 1 (949^2)) ≠ 2*949*sigma 1 949 :=
  test_value 949 988749 1036 1452412
    (sigma_cert 13 2 5329 pr13 (by decide +kernel) (sigma_cert 73 2 1 pr73 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 73 pr13 (by decide +kernel) (sigma_cert 73 1 1 pr73 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 109861 pr3 (by decide +kernel) (sigma_cert 61 1 1801 pr61 (by decide +kernel) (sigma_cert 1801 1 1 pr1801 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed973 : sigma 1 (sigma 1 (973^2)) ≠ 2*973*sigma 1 973 :=
  test_value 973 1109277 1120 1820000
    (sigma_cert 7 2 19321 pr7 (by decide +kernel) (sigma_cert 139 2 1 pr139 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 139 pr7 (by decide +kernel) (sigma_cert 139 1 1 pr139 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 123253 pr3 (by decide +kernel) (sigma_cert 13 1 9481 pr13 (by decide +kernel) (sigma_cert 19 1 499 pr19 (by decide +kernel) (sigma_cert 499 1 1 pr499 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed985 : sigma 1 (sigma 1 (985^2)) ≠ 2*985*sigma 1 985 :=
  test_value 985 1209217 1188 1314560
    (sigma_cert 5 2 38809 pr5 (by decide +kernel) (sigma_cert 197 2 1 pr197 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 197 pr5 (by decide +kernel) (sigma_cert 197 1 1 pr197 (by decide +kernel) sigma_unit))
    (sigma_cert 19 1 63643 pr19 (by decide +kernel) (sigma_cert 31 1 2053 pr31 (by decide +kernel) (sigma_cert 2053 1 1 pr2053 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed987 : sigma 1 (sigma 1 (987^2)) ≠ 2*987*sigma 1 987 :=
  test_value 987 1672437 1536 2638720
    (sigma_cert 3 2 108241 pr3 (by decide +kernel) (sigma_cert 7 2 2209 pr7 (by decide +kernel) (sigma_cert 47 2 1 pr47 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 329 pr3 (by decide +kernel) (sigma_cert 7 1 47 pr7 (by decide +kernel) (sigma_cert 47 1 1 pr47 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 557479 pr3 (by decide +kernel) (sigma_cert 13 1 42883 pr13 (by decide +kernel) (sigma_cert 19 1 2257 pr19 (by decide +kernel) (sigma_cert 37 1 61 pr37 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed1001 : sigma 1 (sigma 1 (1001^2)) ≠ 2*1001*sigma 1 1001 :=
  test_value 1001 1387323 1344 2456688
    (sigma_cert 7 2 20449 pr7 (by decide +kernel) (sigma_cert 11 2 169 pr11 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 143 pr7 (by decide +kernel) (sigma_cert 11 1 13 pr11 (by decide +kernel) (sigma_cert 13 1 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 154147 pr3 (by decide +kernel) (sigma_cert 7 1 22021 pr7 (by decide +kernel) (sigma_cert 19 2 61 pr19 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1015 : sigma 1 (sigma 1 (1015^2)) ≠ 2*1015*sigma 1 1015 :=
  test_value 1015 1539057 1440 2437120
    (sigma_cert 5 2 41209 pr5 (by decide +kernel) (sigma_cert 7 2 841 pr7 (by decide +kernel) (sigma_cert 29 2 1 pr29 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 203 pr5 (by decide +kernel) (sigma_cert 7 1 29 pr7 (by decide +kernel) (sigma_cert 29 1 1 pr29 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 513019 pr3 (by decide +kernel) (sigma_cert 13 1 39463 pr13 (by decide +kernel) (sigma_cert 19 1 2077 pr19 (by decide +kernel) (sigma_cert 31 1 67 pr31 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed1027 : sigma 1 (sigma 1 (1027^2)) ≠ 2*1027*sigma 1 1027 :=
  test_value 1027 1156743 1120 2021448
    (sigma_cert 13 2 6241 pr13 (by decide +kernel) (sigma_cert 79 2 1 pr79 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 79 pr13 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 128527 pr3 (by decide +kernel) (sigma_cert 7 2 2623 pr7 (by decide +kernel) (sigma_cert 43 1 61 pr43 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1071 : sigma 1 (sigma 1 (1071^2)) ≠ 2*1071*sigma 1 1071 :=
  test_value 1071 2117379 1872 3277120
    (sigma_cert 3 4 14161 pr3 (by decide +kernel) (sigma_cert 7 2 289 pr7 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 119 pr3 (by decide +kernel) (sigma_cert 7 1 17 pr7 (by decide +kernel) (sigma_cert 17 1 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 705793 pr3 (by decide +kernel) (sigma_cert 11 2 5833 pr11 (by decide +kernel) (sigma_cert 19 1 307 pr19 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1113 : sigma 1 (sigma 1 (1113^2)) ≠ 2*1113*sigma 1 1113 :=
  test_value 1113 2121483 1728 3673600
    (sigma_cert 3 2 137641 pr3 (by decide +kernel) (sigma_cert 7 2 2809 pr7 (by decide +kernel) (sigma_cert 53 2 1 pr53 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 371 pr3 (by decide +kernel) (sigma_cert 7 1 53 pr7 (by decide +kernel) (sigma_cert 53 1 1 pr53 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 707161 pr3 (by decide +kernel) (sigma_cert 7 1 101023 pr7 (by decide +kernel) (sigma_cert 13 1 7771 pr13 (by decide +kernel) (sigma_cert 19 1 409 pr19 (by decide +kernel) (sigma_cert 409 1 1 pr409 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed1155 : sigma 1 (sigma 1 (1155^2)) ≠ 2*1155*sigma 1 1155 :=
  test_value 1155 3055143 2304 5462016
    (sigma_cert 3 2 148225 pr3 (by decide +kernel) (sigma_cert 5 2 5929 pr5 (by decide +kernel) (sigma_cert 7 2 121 pr7 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 1 385 pr3 (by decide +kernel) (sigma_cert 5 1 77 pr5 (by decide +kernel) (sigma_cert 7 1 11 pr7 (by decide +kernel) (sigma_cert 11 1 1 pr11 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 1 1018381 pr3 (by decide +kernel) (sigma_cert 7 1 145483 pr7 (by decide +kernel) (sigma_cert 13 1 11191 pr13 (by decide +kernel) (sigma_cert 19 2 31 pr19 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed1197 : sigma 1 (sigma 1 (1197^2)) ≠ 2*1197*sigma 1 1197 :=
  test_value 1197 2627757 2080 4426240
    (sigma_cert 3 4 17689 pr3 (by decide +kernel) (sigma_cert 7 2 361 pr7 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 133 pr3 (by decide +kernel) (sigma_cert 7 1 19 pr7 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 291973 pr3 (by decide +kernel) (sigma_cert 11 2 2413 pr11 (by decide +kernel) (sigma_cert 19 1 127 pr19 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1199 : sigma 1 (sigma 1 (1199^2)) ≠ 2*1199*sigma 1 1199 :=
  test_value 1199 1594803 1320 2608320
    (sigma_cert 11 2 11881 pr11 (by decide +kernel) (sigma_cert 109 2 1 pr109 (by decide +kernel) sigma_unit))
    (sigma_cert 11 1 109 pr11 (by decide +kernel) (sigma_cert 109 1 1 pr109 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 531601 pr3 (by decide +kernel) (sigma_cert 7 2 10849 pr7 (by decide +kernel) (sigma_cert 19 1 571 pr19 (by decide +kernel) (sigma_cert 571 1 1 pr571 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1209 : sigma 1 (sigma 1 (1209^2)) ≠ 2*1209*sigma 1 1209 :=
  test_value 1209 2362347 1792 3746288
    (sigma_cert 3 2 162409 pr3 (by decide +kernel) (sigma_cert 13 2 961 pr13 (by decide +kernel) (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 403 pr3 (by decide +kernel) (sigma_cert 13 1 31 pr13 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 262483 pr3 (by decide +kernel) (sigma_cert 13 1 20191 pr13 (by decide +kernel) (sigma_cert 61 1 331 pr61 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1235 : sigma 1 (sigma 1 (1235^2)) ≠ 2*1235*sigma 1 1235 :=
  test_value 1235 2161413 1680 3301376
    (sigma_cert 5 2 61009 pr5 (by decide +kernel) (sigma_cert 13 2 361 pr13 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 247 pr5 (by decide +kernel) (sigma_cert 13 1 19 pr13 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 240157 pr3 (by decide +kernel) (sigma_cert 31 1 7747 pr31 (by decide +kernel) (sigma_cert 61 1 127 pr61 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1239 : sigma 1 (sigma 1 (1239^2)) ≠ 2*1239*sigma 1 1239 :=
  test_value 1239 2623881 1920 3967040
    (sigma_cert 3 2 170569 pr3 (by decide +kernel) (sigma_cert 7 2 3481 pr7 (by decide +kernel) (sigma_cert 59 2 1 pr59 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 413 pr3 (by decide +kernel) (sigma_cert 7 1 59 pr7 (by decide +kernel) (sigma_cert 59 1 1 pr59 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 874627 pr3 (by decide +kernel) (sigma_cert 13 1 67279 pr13 (by decide +kernel) (sigma_cert 19 1 3541 pr19 (by decide +kernel) (sigma_cert 3541 1 1 pr3541 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1241 : sigma 1 (sigma 1 (1241^2)) ≠ 2*1241*sigma 1 1241 :=
  test_value 1241 1658721 1332 2220064
    (sigma_cert 17 2 5329 pr17 (by decide +kernel) (sigma_cert 73 2 1 pr73 (by decide +kernel) sigma_unit))
    (sigma_cert 17 1 73 pr17 (by decide +kernel) (sigma_cert 73 1 1 pr73 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 552907 pr3 (by decide +kernel) (sigma_cert 307 1 1801 pr307 (by decide +kernel) (sigma_cert 1801 1 1 pr1801 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed1261 : sigma 1 (sigma 1 (1261^2)) ≠ 2*1261*sigma 1 1261 :=
  test_value 1261 1739781 1372 2555020
    (sigma_cert 13 2 9409 pr13 (by decide +kernel) (sigma_cert 97 2 1 pr97 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 97 pr13 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 193309 pr3 (by decide +kernel) (sigma_cert 61 1 3169 pr61 (by decide +kernel) (sigma_cert 3169 1 1 pr3169 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed1267 : sigma 1 (sigma 1 (1267^2)) ≠ 2*1267*sigma 1 1267 :=
  test_value 1267 1877751 1456 2912000
    (sigma_cert 7 2 32761 pr7 (by decide +kernel) (sigma_cert 181 2 1 pr181 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 181 pr7 (by decide +kernel) (sigma_cert 181 1 1 pr181 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 208639 pr3 (by decide +kernel) (sigma_cert 19 1 10981 pr19 (by decide +kernel) (sigma_cert 79 1 139 pr79 (by decide +kernel) (sigma_cert 139 1 1 pr139 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1273 : sigma 1 (sigma 1 (1273^2)) ≠ 2*1273*sigma 1 1273 :=
  test_value 1273 1736217 1360 3035136
    (sigma_cert 19 2 4489 pr19 (by decide +kernel) (sigma_cert 67 2 1 pr67 (by decide +kernel) sigma_unit))
    (sigma_cert 19 1 67 pr19 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 192913 pr3 (by decide +kernel) (sigma_cert 7 2 3937 pr7 (by decide +kernel) (sigma_cert 31 1 127 pr31 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1281 : sigma 1 (sigma 1 (1281^2)) ≠ 2*1281*sigma 1 1281 :=
  test_value 1281 2803203 1984 4662840
    (sigma_cert 3 2 182329 pr3 (by decide +kernel) (sigma_cert 7 2 3721 pr7 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 427 pr3 (by decide +kernel) (sigma_cert 7 1 61 pr7 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 311467 pr3 (by decide +kernel) (sigma_cert 13 2 1843 pr13 (by decide +kernel) (sigma_cert 19 1 97 pr19 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1309 : sigma 1 (sigma 1 (1309^2)) ≠ 2*1309*sigma 1 1309 :=
  test_value 1309 2327367 1728 3755136
    (sigma_cert 7 2 34969 pr7 (by decide +kernel) (sigma_cert 11 2 289 pr11 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 187 pr7 (by decide +kernel) (sigma_cert 11 1 17 pr11 (by decide +kernel) (sigma_cert 17 1 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 775789 pr3 (by decide +kernel) (sigma_cert 7 1 110827 pr7 (by decide +kernel) (sigma_cert 19 2 307 pr19 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1339 : sigma 1 (sigma 1 (1339^2)) ≠ 2*1339*sigma 1 1339 :=
  test_value 1339 1960479 1456 2879032
    (sigma_cert 13 2 10609 pr13 (by decide +kernel) (sigma_cert 103 2 1 pr103 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 103 pr13 (by decide +kernel) (sigma_cert 103 1 1 pr103 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 217831 pr3 (by decide +kernel) (sigma_cert 61 1 3571 pr61 (by decide +kernel) (sigma_cert 3571 1 1 pr3571 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed1357 : sigma 1 (sigma 1 (1357^2)) ≠ 2*1357*sigma 1 1357 :=
  test_value 1357 1958173 1440 2266880
    (sigma_cert 23 2 3481 pr23 (by decide +kernel) (sigma_cert 59 2 1 pr59 (by decide +kernel) sigma_unit))
    (sigma_cert 23 1 59 pr23 (by decide +kernel) (sigma_cert 59 1 1 pr59 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 279739 pr7 (by decide +kernel) (sigma_cert 79 1 3541 pr79 (by decide +kernel) (sigma_cert 3541 1 1 pr3541 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed1365 : sigma 1 (sigma 1 (1365^2)) ≠ 2*1365*sigma 1 1365 :=
  test_value 1365 4203693 2688 7221760
    (sigma_cert 3 2 207025 pr3 (by decide +kernel) (sigma_cert 5 2 8281 pr5 (by decide +kernel) (sigma_cert 7 2 169 pr7 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 1 455 pr3 (by decide +kernel) (sigma_cert 5 1 91 pr5 (by decide +kernel) (sigma_cert 7 1 13 pr7 (by decide +kernel) (sigma_cert 13 1 1 pr13 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 2 467077 pr3 (by decide +kernel) (sigma_cert 13 1 35929 pr13 (by decide +kernel) (sigma_cert 19 1 1891 pr19 (by decide +kernel) (sigma_cert 31 1 61 pr31 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed1407 : sigma 1 (sigma 1 (1407^2)) ≠ 2*1407*sigma 1 1407 :=
  test_value 1407 3376737 2176 6639360
    (sigma_cert 3 2 219961 pr3 (by decide +kernel) (sigma_cert 7 2 4489 pr7 (by decide +kernel) (sigma_cert 67 2 1 pr67 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 469 pr3 (by decide +kernel) (sigma_cert 7 1 67 pr7 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 375193 pr3 (by decide +kernel) (sigma_cert 7 2 7657 pr7 (by decide +kernel) (sigma_cert 13 1 589 pr13 (by decide +kernel) (sigma_cert 19 1 31 pr19 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed1417 : sigma 1 (sigma 1 (1417^2)) ≠ 2*1417*sigma 1 1417 :=
  test_value 1417 2194353 1540 3688256
    (sigma_cert 13 2 11881 pr13 (by decide +kernel) (sigma_cert 109 2 1 pr109 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 109 pr13 (by decide +kernel) (sigma_cert 109 1 1 pr109 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 243817 pr3 (by decide +kernel) (sigma_cert 7 1 34831 pr7 (by decide +kernel) (sigma_cert 61 1 571 pr61 (by decide +kernel) (sigma_cert 571 1 1 pr571 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1443 : sigma 1 (sigma 1 (1443^2)) ≠ 2*1443*sigma 1 1443 :=
  test_value 1443 3347253 2128 6138496
    (sigma_cert 3 2 231361 pr3 (by decide +kernel) (sigma_cert 13 2 1369 pr13 (by decide +kernel) (sigma_cert 37 2 1 pr37 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 481 pr3 (by decide +kernel) (sigma_cert 13 1 37 pr13 (by decide +kernel) (sigma_cert 37 1 1 pr37 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 371917 pr3 (by decide +kernel) (sigma_cert 7 1 53131 pr7 (by decide +kernel) (sigma_cert 13 1 4087 pr13 (by decide +kernel) (sigma_cert 61 1 67 pr61 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed1457 : sigma 1 (sigma 1 (1457^2)) ≠ 2*1457*sigma 1 1457 :=
  test_value 1457 2241201 1536 3128768
    (sigma_cert 31 2 2209 pr31 (by decide +kernel) (sigma_cert 47 2 1 pr47 (by decide +kernel) sigma_unit))
    (sigma_cert 31 1 47 pr31 (by decide +kernel) (sigma_cert 47 1 1 pr47 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 747067 pr3 (by decide +kernel) (sigma_cert 37 1 20191 pr37 (by decide +kernel) (sigma_cert 61 1 331 pr61 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1479 : sigma 1 (sigma 1 (1479^2)) ≠ 2*1479*sigma 1 1479 :=
  test_value 1479 3476161 2160 3832752
    (sigma_cert 3 2 243049 pr3 (by decide +kernel) (sigma_cert 17 2 841 pr17 (by decide +kernel) (sigma_cert 29 2 1 pr29 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 493 pr3 (by decide +kernel) (sigma_cert 17 1 29 pr17 (by decide +kernel) (sigma_cert 29 1 1 pr29 (by decide +kernel) sigma_unit)))
    (sigma_cert 13 2 20569 pr13 (by decide +kernel) (sigma_cert 67 1 307 pr67 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed1501 : sigma 1 (sigma 1 (1501^2)) ≠ 2*1501*sigma 1 1501 :=
  test_value 1501 2408301 1600 4173312
    (sigma_cert 19 2 6241 pr19 (by decide +kernel) (sigma_cert 79 2 1 pr79 (by decide +kernel) sigma_unit))
    (sigma_cert 19 1 79 pr19 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 267589 pr3 (by decide +kernel) (sigma_cert 7 2 5461 pr7 (by decide +kernel) (sigma_cert 43 1 127 pr43 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1547 : sigma 1 (sigma 1 (1547^2)) ≠ 2*1547*sigma 1 1547 :=
  test_value 1547 3202317 2016 4964960
    (sigma_cert 7 2 48841 pr7 (by decide +kernel) (sigma_cert 13 2 289 pr13 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 221 pr7 (by decide +kernel) (sigma_cert 13 1 17 pr13 (by decide +kernel) (sigma_cert 17 1 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 355813 pr3 (by decide +kernel) (sigma_cert 19 1 18727 pr19 (by decide +kernel) (sigma_cert 61 1 307 pr61 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1651 : sigma 1 (sigma 1 (1651^2)) ≠ 2*1651*sigma 1 1651 :=
  test_value 1651 2975031 1792 4368520
    (sigma_cert 13 2 16129 pr13 (by decide +kernel) (sigma_cert 127 2 1 pr127 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 127 pr13 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 330559 pr3 (by decide +kernel) (sigma_cert 61 1 5419 pr61 (by decide +kernel) (sigma_cert 5419 1 1 pr5419 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed1677 : sigma 1 (sigma 1 (1677^2)) ≠ 2*1677*sigma 1 1677 :=
  test_value 1677 4503447 2464 7131488
    (sigma_cert 3 2 312481 pr3 (by decide +kernel) (sigma_cert 13 2 1849 pr13 (by decide +kernel) (sigma_cert 43 2 1 pr43 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 559 pr3 (by decide +kernel) (sigma_cert 13 1 43 pr13 (by decide +kernel) (sigma_cert 43 1 1 pr43 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 500383 pr3 (by decide +kernel) (sigma_cert 13 1 38491 pr13 (by decide +kernel) (sigma_cert 61 1 631 pr61 (by decide +kernel) (sigma_cert 631 1 1 pr631 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1683 : sigma 1 (sigma 1 (1683^2)) ≠ 2*1683*sigma 1 1683 :=
  test_value 1683 4940551 2808 6554240
    (sigma_cert 3 4 34969 pr3 (by decide +kernel) (sigma_cert 11 2 289 pr11 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 187 pr3 (by decide +kernel) (sigma_cert 11 1 17 pr11 (by decide +kernel) (sigma_cert 17 1 1 pr17 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 705793 pr7 (by decide +kernel) (sigma_cert 11 2 5833 pr11 (by decide +kernel) (sigma_cert 19 1 307 pr19 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1729 : sigma 1 (sigma 1 (1729^2)) ≠ 2*1729*sigma 1 1729 :=
  test_value 1729 3974211 2240 6348800
    (sigma_cert 7 2 61009 pr7 (by decide +kernel) (sigma_cert 13 2 361 pr13 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 247 pr7 (by decide +kernel) (sigma_cert 13 1 19 pr13 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 3 147193 pr3 (by decide +kernel) (sigma_cert 19 1 7747 pr19 (by decide +kernel) (sigma_cert 61 1 127 pr61 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1769 : sigma 1 (sigma 1 (1769^2)) ≠ 2*1769*sigma 1 1769 :=
  test_value 1769 3294993 1860 4878048
    (sigma_cert 29 2 3721 pr29 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit))
    (sigma_cert 29 1 61 pr29 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 1098331 pr3 (by decide +kernel) (sigma_cert 13 2 6499 pr13 (by decide +kernel) (sigma_cert 67 1 97 pr67 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1807 : sigma 1 (sigma 1 (1807^2)) ≠ 2*1807*sigma 1 1807 :=
  test_value 1807 3561363 1960 5642000
    (sigma_cert 13 2 19321 pr13 (by decide +kernel) (sigma_cert 139 2 1 pr139 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 139 pr13 (by decide +kernel) (sigma_cert 139 1 1 pr139 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 395707 pr3 (by decide +kernel) (sigma_cert 13 1 30439 pr13 (by decide +kernel) (sigma_cert 61 1 499 pr61 (by decide +kernel) (sigma_cert 499 1 1 pr499 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1833 : sigma 1 (sigma 1 (1833^2)) ≠ 2*1833*sigma 1 1833 :=
  test_value 1833 5369403 2688 8050224
    (sigma_cert 3 2 373321 pr3 (by decide +kernel) (sigma_cert 13 2 2209 pr13 (by decide +kernel) (sigma_cert 47 2 1 pr47 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 611 pr3 (by decide +kernel) (sigma_cert 13 1 47 pr13 (by decide +kernel) (sigma_cert 47 1 1 pr47 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1789801 pr3 (by decide +kernel) (sigma_cert 13 1 137677 pr13 (by decide +kernel) (sigma_cert 37 1 3721 pr37 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1881 : sigma 1 (sigma 1 (1881^2)) ≠ 2*1881*sigma 1 1881 :=
  test_value 1881 6131433 3120 10895360
    (sigma_cert 3 4 43681 pr3 (by decide +kernel) (sigma_cert 11 2 361 pr11 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 209 pr3 (by decide +kernel) (sigma_cert 11 1 19 pr11 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 2043811 pr3 (by decide +kernel) (sigma_cert 7 1 291973 pr7 (by decide +kernel) (sigma_cert 11 2 2413 pr11 (by decide +kernel) (sigma_cert 19 1 127 pr19 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed1887 : sigma 1 (sigma 1 (1887^2)) ≠ 2*1887*sigma 1 1887 :=
  test_value 1887 5615337 2736 9382912
    (sigma_cert 3 2 395641 pr3 (by decide +kernel) (sigma_cert 17 2 1369 pr17 (by decide +kernel) (sigma_cert 37 2 1 pr37 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 629 pr3 (by decide +kernel) (sigma_cert 17 1 37 pr17 (by decide +kernel) (sigma_cert 37 1 1 pr37 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1871779 pr3 (by decide +kernel) (sigma_cert 7 1 267397 pr7 (by decide +kernel) (sigma_cert 13 1 20569 pr13 (by decide +kernel) (sigma_cert 67 1 307 pr67 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed1909 : sigma 1 (sigma 1 (1909^2)) ≠ 2*1909*sigma 1 1909 :=
  test_value 1909 3856069 2016 4710400
    (sigma_cert 23 2 6889 pr23 (by decide +kernel) (sigma_cert 83 2 1 pr83 (by decide +kernel) sigma_unit))
    (sigma_cert 23 1 83 pr23 (by decide +kernel) (sigma_cert 83 1 1 pr83 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 550867 pr7 (by decide +kernel) (sigma_cert 19 1 28993 pr19 (by decide +kernel) (sigma_cert 79 1 367 pr79 (by decide +kernel) (sigma_cert 367 1 1 pr367 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1937 : sigma 1 (sigma 1 (1937^2)) ≠ 2*1937*sigma 1 1937 :=
  test_value 1937 4090233 2100 6602752
    (sigma_cert 13 2 22201 pr13 (by decide +kernel) (sigma_cert 149 2 1 pr149 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 149 pr13 (by decide +kernel) (sigma_cert 149 1 1 pr149 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 1363411 pr3 (by decide +kernel) (sigma_cert 7 1 194773 pr7 (by decide +kernel) (sigma_cert 31 1 6283 pr31 (by decide +kernel) (sigma_cert 61 1 103 pr61 (by decide +kernel) (sigma_cert 103 1 1 pr103 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed1947 : sigma 1 (sigma 1 (1947^2)) ≠ 2*1947*sigma 1 1947 :=
  test_value 1947 6122389 2880 7934080
    (sigma_cert 3 2 421201 pr3 (by decide +kernel) (sigma_cert 11 2 3481 pr11 (by decide +kernel) (sigma_cert 59 2 1 pr59 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 649 pr3 (by decide +kernel) (sigma_cert 11 1 59 pr11 (by decide +kernel) (sigma_cert 59 1 1 pr59 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 874627 pr7 (by decide +kernel) (sigma_cert 13 1 67279 pr13 (by decide +kernel) (sigma_cert 19 1 3541 pr19 (by decide +kernel) (sigma_cert 3541 1 1 pr3541 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1957 : sigma 1 (sigma 1 (1957^2)) ≠ 2*1957*sigma 1 1957 :=
  test_value 1957 4081653 2080 5943808
    (sigma_cert 19 2 10609 pr19 (by decide +kernel) (sigma_cert 103 2 1 pr103 (by decide +kernel) sigma_unit))
    (sigma_cert 19 1 103 pr19 (by decide +kernel) (sigma_cert 103 1 1 pr103 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 453517 pr3 (by decide +kernel) (sigma_cert 127 1 3571 pr127 (by decide +kernel) (sigma_cert 3571 1 1 pr3571 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed1963 : sigma 1 (sigma 1 (1963^2)) ≠ 2*1963*sigma 1 1963 :=
  test_value 1963 4200399 2128 7054112
    (sigma_cert 13 2 22801 pr13 (by decide +kernel) (sigma_cert 151 2 1 pr151 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 151 pr13 (by decide +kernel) (sigma_cert 151 1 1 pr151 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 466711 pr3 (by decide +kernel) (sigma_cert 7 1 66673 pr7 (by decide +kernel) (sigma_cert 61 1 1093 pr61 (by decide +kernel) (sigma_cert 1093 1 1 pr1093 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2013 : sigma 1 (sigma 1 (2013^2)) ≠ 2*2013*sigma 1 2013 :=
  test_value 2013 6540807 2976 11477760
    (sigma_cert 3 2 450241 pr3 (by decide +kernel) (sigma_cert 11 2 3721 pr11 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 671 pr3 (by decide +kernel) (sigma_cert 11 1 61 pr11 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 2180269 pr3 (by decide +kernel) (sigma_cert 7 1 311467 pr7 (by decide +kernel) (sigma_cert 13 2 1843 pr13 (by decide +kernel) (sigma_cert 19 1 97 pr19 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed2015 : sigma 1 (sigma 1 (2015^2)) ≠ 2*2015*sigma 1 2015 :=
  test_value 2015 5633289 2688 8562944
    (sigma_cert 5 2 162409 pr5 (by decide +kernel) (sigma_cert 13 2 961 pr13 (by decide +kernel) (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 403 pr5 (by decide +kernel) (sigma_cert 13 1 31 pr13 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 625921 pr3 (by decide +kernel) (sigma_cert 31 1 20191 pr31 (by decide +kernel) (sigma_cert 61 1 331 pr61 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2041 : sigma 1 (sigma 1 (2041^2)) ≠ 2*2041*sigma 1 2041 :=
  test_value 2041 4539681 2212 6665620
    (sigma_cert 13 2 24649 pr13 (by decide +kernel) (sigma_cert 157 2 1 pr157 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 157 pr13 (by decide +kernel) (sigma_cert 157 1 1 pr157 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 504409 pr3 (by decide +kernel) (sigma_cert 61 1 8269 pr61 (by decide +kernel) (sigma_cert 8269 1 1 pr8269 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed2093 : sigma 1 (sigma 1 (2093^2)) ≠ 2*2093*sigma 1 2093 :=
  test_value 2093 5768343 2688 10316800
    (sigma_cert 7 2 89401 pr7 (by decide +kernel) (sigma_cert 13 2 529 pr13 (by decide +kernel) (sigma_cert 23 2 1 pr23 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 299 pr7 (by decide +kernel) (sigma_cert 13 1 23 pr13 (by decide +kernel) (sigma_cert 23 1 1 pr23 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 640927 pr3 (by decide +kernel) (sigma_cert 7 1 91561 pr7 (by decide +kernel) (sigma_cert 19 1 4819 pr19 (by decide +kernel) (sigma_cert 61 1 79 pr61 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed2119 : sigma 1 (sigma 1 (2119^2)) ≠ 2*2119*sigma 1 2119 :=
  test_value 2119 4892139 2296 8769280
    (sigma_cert 13 2 26569 pr13 (by decide +kernel) (sigma_cert 163 2 1 pr163 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 163 pr13 (by decide +kernel) (sigma_cert 163 1 1 pr163 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 543571 pr3 (by decide +kernel) (sigma_cert 7 1 77653 pr7 (by decide +kernel) (sigma_cert 19 1 4087 pr19 (by decide +kernel) (sigma_cert 61 1 67 pr61 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed2173 : sigma 1 (sigma 1 (2173^2)) ≠ 2*2173*sigma 1 2173 :=
  test_value 2173 4932949 2268 5654720
    (sigma_cert 41 2 2809 pr41 (by decide +kernel) (sigma_cert 53 2 1 pr53 (by decide +kernel) sigma_unit))
    (sigma_cert 41 1 53 pr41 (by decide +kernel) (sigma_cert 53 1 1 pr53 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 704707 pr7 (by decide +kernel) (sigma_cert 409 1 1723 pr409 (by decide +kernel) (sigma_cert 1723 1 1 pr1723 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed2223 : sigma 1 (sigma 1 (2223^2)) ≠ 2*2223*sigma 1 2223 :=
  test_value 2223 8436483 3640 13721344
    (sigma_cert 3 4 61009 pr3 (by decide +kernel) (sigma_cert 13 2 361 pr13 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 247 pr3 (by decide +kernel) (sigma_cert 13 1 19 pr13 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 937387 pr3 (by decide +kernel) (sigma_cert 11 2 7747 pr11 (by decide +kernel) (sigma_cert 61 1 127 pr61 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2275 : sigma 1 (sigma 1 (2275^2)) ≠ 2*2275*sigma 1 2275 :=
  test_value 2275 8146611 3472 13927680
    (sigma_cert 5 4 8281 pr5 (by decide +kernel) (sigma_cert 7 2 169 pr7 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 2 91 pr5 (by decide +kernel) (sigma_cert 7 1 13 pr7 (by decide +kernel) (sigma_cert 13 1 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 905179 pr3 (by decide +kernel) (sigma_cert 11 1 82289 pr11 (by decide +kernel) (sigma_cert 19 1 4331 pr19 (by decide +kernel) (sigma_cert 61 1 71 pr61 (by decide +kernel) (sigma_cert 71 1 1 pr71 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed2323 : sigma 1 (sigma 1 (2323^2)) ≠ 2*2323*sigma 1 2323 :=
  test_value 2323 5697559 2448 6594560
    (sigma_cert 23 2 10201 pr23 (by decide +kernel) (sigma_cert 101 2 1 pr101 (by decide +kernel) sigma_unit))
    (sigma_cert 23 1 101 pr23 (by decide +kernel) (sigma_cert 101 1 1 pr101 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 813937 pr7 (by decide +kernel) (sigma_cert 79 1 10303 pr79 (by decide +kernel) (sigma_cert 10303 1 1 pr10303 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed2353 : sigma 1 (sigma 1 (2353^2)) ≠ 2*2353*sigma 1 2353 :=
  test_value 2353 6028569 2548 9027200
    (sigma_cert 13 2 32761 pr13 (by decide +kernel) (sigma_cert 181 2 1 pr181 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 181 pr13 (by decide +kernel) (sigma_cert 181 1 1 pr181 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 669841 pr3 (by decide +kernel) (sigma_cert 61 1 10981 pr61 (by decide +kernel) (sigma_cert 79 1 139 pr79 (by decide +kernel) (sigma_cert 139 1 1 pr139 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2375 : sigma 1 (sigma 1 (2375^2)) ≠ 2*2375*sigma 1 2375 :=
  test_value 2375 7441311 3120 10000384
    (sigma_cert 5 6 361 pr5 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit))
    (sigma_cert 5 3 19 pr5 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 2480437 pr3 (by decide +kernel) (sigma_cert 127 1 19531 pr127 (by decide +kernel) (sigma_cert 19531 1 1 pr19531 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed2379 : sigma 1 (sigma 1 (2379^2)) ≠ 2*2379*sigma 1 2379 :=
  test_value 2379 8999757 3472 14454804
    (sigma_cert 3 2 628849 pr3 (by decide +kernel) (sigma_cert 13 2 3721 pr13 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 793 pr3 (by decide +kernel) (sigma_cert 13 1 61 pr13 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 999973 pr3 (by decide +kernel) (sigma_cert 13 2 5917 pr13 (by decide +kernel) (sigma_cert 61 1 97 pr61 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2405 : sigma 1 (sigma 1 (2405^2)) ≠ 2*2405*sigma 1 2405 :=
  test_value 2405 7981911 3192 14030848
    (sigma_cert 5 2 231361 pr5 (by decide +kernel) (sigma_cert 13 2 1369 pr13 (by decide +kernel) (sigma_cert 37 2 1 pr37 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 481 pr5 (by decide +kernel) (sigma_cert 13 1 37 pr13 (by decide +kernel) (sigma_cert 37 1 1 pr37 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 886879 pr3 (by decide +kernel) (sigma_cert 7 1 126697 pr7 (by decide +kernel) (sigma_cert 31 1 4087 pr31 (by decide +kernel) (sigma_cert 61 1 67 pr61 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed2457 : sigma 1 (sigma 1 (2457^2)) ≠ 2*2457*sigma 1 2457 :=
  test_value 2457 11401083 4480 17635280
    (sigma_cert 3 6 8281 pr3 (by decide +kernel) (sigma_cert 7 2 169 pr7 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 3 91 pr3 (by decide +kernel) (sigma_cert 7 1 13 pr7 (by decide +kernel) (sigma_cert 13 1 1 pr13 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 1266787 pr3 (by decide +kernel) (sigma_cert 19 1 66673 pr19 (by decide +kernel) (sigma_cert 61 1 1093 pr61 (by decide +kernel) (sigma_cert 1093 1 1 pr1093 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2465 : sigma 1 (sigma 1 (2465^2)) ≠ 2*2465*sigma 1 2465 :=
  test_value 2465 8289307 3240 9382912
    (sigma_cert 5 2 243049 pr5 (by decide +kernel) (sigma_cert 17 2 841 pr17 (by decide +kernel) (sigma_cert 29 2 1 pr29 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 493 pr5 (by decide +kernel) (sigma_cert 17 1 29 pr17 (by decide +kernel) (sigma_cert 29 1 1 pr29 (by decide +kernel) sigma_unit)))
    (sigma_cert 13 1 637639 pr13 (by decide +kernel) (sigma_cert 31 1 20569 pr31 (by decide +kernel) (sigma_cert 67 1 307 pr67 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2509 : sigma 1 (sigma 1 (2509^2)) ≠ 2*2509*sigma 1 2509 :=
  test_value 2509 6852069 2716 11503232
    (sigma_cert 13 2 37249 pr13 (by decide +kernel) (sigma_cert 193 2 1 pr193 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 193 pr13 (by decide +kernel) (sigma_cert 193 1 1 pr193 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 761341 pr3 (by decide +kernel) (sigma_cert 7 1 108763 pr7 (by decide +kernel) (sigma_cert 61 1 1783 pr61 (by decide +kernel) (sigma_cert 1783 1 1 pr1783 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2561 : sigma 1 (sigma 1 (2561^2)) ≠ 2*2561*sigma 1 2561 :=
  test_value 2561 7138281 2772 10187840
    (sigma_cert 13 2 38809 pr13 (by decide +kernel) (sigma_cert 197 2 1 pr197 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 197 pr13 (by decide +kernel) (sigma_cert 197 1 1 pr197 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 2379427 pr3 (by decide +kernel) (sigma_cert 19 1 125233 pr19 (by decide +kernel) (sigma_cert 61 1 2053 pr61 (by decide +kernel) (sigma_cert 2053 1 1 pr2053 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2573 : sigma 1 (sigma 1 (2573^2)) ≠ 2*2573*sigma 1 2573 :=
  test_value 2573 6924189 2688 9774080
    (sigma_cert 31 2 6889 pr31 (by decide +kernel) (sigma_cert 83 2 1 pr83 (by decide +kernel) sigma_unit))
    (sigma_cert 31 1 83 pr31 (by decide +kernel) (sigma_cert 83 1 1 pr83 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 2308063 pr3 (by decide +kernel) (sigma_cert 19 1 121477 pr19 (by decide +kernel) (sigma_cert 331 1 367 pr331 (by decide +kernel) (sigma_cert 367 1 1 pr367 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2587 : sigma 1 (sigma 1 (2587^2)) ≠ 2*2587*sigma 1 2587 :=
  test_value 2587 7283583 2800 10694008
    (sigma_cert 13 2 39601 pr13 (by decide +kernel) (sigma_cert 199 2 1 pr199 (by decide +kernel) sigma_unit))
    (sigma_cert 13 1 199 pr13 (by decide +kernel) (sigma_cert 199 1 1 pr199 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 809287 pr3 (by decide +kernel) (sigma_cert 61 1 13267 pr61 (by decide +kernel) (sigma_cert 13267 1 1 pr13267 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed2603 : sigma 1 (sigma 1 (2603^2)) ≠ 2*2603*sigma 1 2603 :=
  test_value 2603 7203567 2760 11517952
    (sigma_cert 19 2 18769 pr19 (by decide +kernel) (sigma_cert 137 2 1 pr137 (by decide +kernel) sigma_unit))
    (sigma_cert 19 1 137 pr19 (by decide +kernel) (sigma_cert 137 1 1 pr137 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 2401189 pr3 (by decide +kernel) (sigma_cert 7 1 343027 pr7 (by decide +kernel) (sigma_cert 37 1 9271 pr37 (by decide +kernel) (sigma_cert 73 1 127 pr73 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed2613 : sigma 1 (sigma 1 (2613^2)) ≠ 2*2613*sigma 1 2613 :=
  test_value 2613 10841103 3808 20582016
    (sigma_cert 3 2 758641 pr3 (by decide +kernel) (sigma_cert 13 2 4489 pr13 (by decide +kernel) (sigma_cert 67 2 1 pr67 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 871 pr3 (by decide +kernel) (sigma_cert 13 1 67 pr13 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 1204567 pr3 (by decide +kernel) (sigma_cert 7 2 24583 pr7 (by decide +kernel) (sigma_cert 13 1 1891 pr13 (by decide +kernel) (sigma_cert 31 1 61 pr31 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed2679 : sigma 1 (sigma 1 (2679^2)) ≠ 2*2679*sigma 1 2679 :=
  test_value 2679 11178921 3840 16887808
    (sigma_cert 3 2 797449 pr3 (by decide +kernel) (sigma_cert 19 2 2209 pr19 (by decide +kernel) (sigma_cert 47 2 1 pr47 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 893 pr3 (by decide +kernel) (sigma_cert 19 1 47 pr19 (by decide +kernel) (sigma_cert 47 1 1 pr47 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 3726307 pr3 (by decide +kernel) (sigma_cert 13 1 286639 pr13 (by decide +kernel) (sigma_cert 37 1 7747 pr37 (by decide +kernel) (sigma_cert 61 1 127 pr61 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed2771 : sigma 1 (sigma 1 (2771^2)) ≠ 2*2771*sigma 1 2771 :=
  test_value 2771 8207031 2952 13404160
    (sigma_cert 17 2 26569 pr17 (by decide +kernel) (sigma_cert 163 2 1 pr163 (by decide +kernel) sigma_unit))
    (sigma_cert 17 1 163 pr17 (by decide +kernel) (sigma_cert 163 1 1 pr163 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 2735677 pr3 (by decide +kernel) (sigma_cert 7 1 390811 pr7 (by decide +kernel) (sigma_cert 19 1 20569 pr19 (by decide +kernel) (sigma_cert 67 1 307 pr67 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed2821 : sigma 1 (sigma 1 (2821^2)) ≠ 2*2821*sigma 1 2821 :=
  test_value 2821 10357983 3584 16467200
    (sigma_cert 7 2 162409 pr7 (by decide +kernel) (sigma_cert 13 2 961 pr13 (by decide +kernel) (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 403 pr7 (by decide +kernel) (sigma_cert 13 1 31 pr13 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 3 383629 pr3 (by decide +kernel) (sigma_cert 19 1 20191 pr19 (by decide +kernel) (sigma_cert 61 1 331 pr61 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed2907 : sigma 1 (sigma 1 (2907^2)) ≠ 2*2907*sigma 1 2907 :=
  test_value 2907 14153007 4680 20973568
    (sigma_cert 3 4 104329 pr3 (by decide +kernel) (sigma_cert 17 2 361 pr17 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 323 pr3 (by decide +kernel) (sigma_cert 17 1 19 pr17 (by decide +kernel) (sigma_cert 19 1 1 pr19 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 4717669 pr3 (by decide +kernel) (sigma_cert 11 2 38989 pr11 (by decide +kernel) (sigma_cert 127 1 307 pr127 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed3111 : sigma 1 (sigma 1 (3111^2)) ≠ 2*3111*sigma 1 3111 :=
  test_value 3111 15097953 4464 22094688
    (sigma_cert 3 2 1075369 pr3 (by decide +kernel) (sigma_cert 17 2 3721 pr17 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1037 pr3 (by decide +kernel) (sigma_cert 17 1 61 pr17 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 5032651 pr3 (by decide +kernel) (sigma_cert 13 2 29779 pr13 (by decide +kernel) (sigma_cert 97 1 307 pr97 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed3145 : sigma 1 (sigma 1 (3145^2)) ≠ 2*3145*sigma 1 3145 :=
  test_value 3145 13390419 4104 21446656
    (sigma_cert 5 2 395641 pr5 (by decide +kernel) (sigma_cert 17 2 1369 pr17 (by decide +kernel) (sigma_cert 37 2 1 pr37 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 629 pr5 (by decide +kernel) (sigma_cert 17 1 37 pr17 (by decide +kernel) (sigma_cert 37 1 1 pr37 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 4463473 pr3 (by decide +kernel) (sigma_cert 7 1 637639 pr7 (by decide +kernel) (sigma_cert 31 1 20569 pr31 (by decide +kernel) (sigma_cert 67 1 307 pr67 (by decide +kernel) (sigma_cert 307 1 1 pr307 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed3397 : sigma 1 (sigma 1 (3397^2)) ≠ 2*3397*sigma 1 3397 :=
  test_value 3397 11965653 3520 20605728
    (sigma_cert 43 2 6241 pr43 (by decide +kernel) (sigma_cert 79 2 1 pr79 (by decide +kernel) sigma_unit))
    (sigma_cert 43 1 79 pr43 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 1329517 pr3 (by decide +kernel) (sigma_cert 7 2 27133 pr7 (by decide +kernel) (sigma_cert 43 1 631 pr43 (by decide +kernel) (sigma_cert 631 1 1 pr631 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed3477 : sigma 1 (sigma 1 (3477^2)) ≠ 2*3477*sigma 1 3477 :=
  test_value 3477 18737199 4960 29842176
    (sigma_cert 3 2 1343281 pr3 (by decide +kernel) (sigma_cert 19 2 3721 pr19 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1159 pr3 (by decide +kernel) (sigma_cert 19 1 61 pr19 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 2081911 pr3 (by decide +kernel) (sigma_cert 13 2 12319 pr13 (by decide +kernel) (sigma_cert 97 1 127 pr97 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed3503 : sigma 1 (sigma 1 (3503^2)) ≠ 2*3503*sigma 1 3503 :=
  test_value 3503 12792819 3648 18443264
    (sigma_cert 31 2 12769 pr31 (by decide +kernel) (sigma_cert 113 2 1 pr113 (by decide +kernel) sigma_unit))
    (sigma_cert 31 1 113 pr31 (by decide +kernel) (sigma_cert 113 1 1 pr113 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 4264273 pr3 (by decide +kernel) (sigma_cert 13 1 328021 pr13 (by decide +kernel) (sigma_cert 331 1 991 pr331 (by decide +kernel) (sigma_cert 991 1 1 pr991 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed3627 : sigma 1 (sigma 1 (3627^2)) ≠ 2*3627*sigma 1 3627 :=
  test_value 3627 21987999 5824 35589736
    (sigma_cert 3 4 162409 pr3 (by decide +kernel) (sigma_cert 13 2 961 pr13 (by decide +kernel) (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 403 pr3 (by decide +kernel) (sigma_cert 13 1 31 pr13 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 2443111 pr3 (by decide +kernel) (sigma_cert 11 2 20191 pr11 (by decide +kernel) (sigma_cert 61 1 331 pr61 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed3819 : sigma 1 (sigma 1 (3819^2)) ≠ 2*3819*sigma 1 3819 :=
  test_value 3819 22570821 5440 42491904
    (sigma_cert 3 2 1620529 pr3 (by decide +kernel) (sigma_cert 19 2 4489 pr19 (by decide +kernel) (sigma_cert 67 2 1 pr67 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1273 pr3 (by decide +kernel) (sigma_cert 19 1 67 pr19 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 2507869 pr3 (by decide +kernel) (sigma_cert 7 2 51181 pr7 (by decide +kernel) (sigma_cert 13 1 3937 pr13 (by decide +kernel) (sigma_cert 31 1 127 pr31 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed3869 : sigma 1 (sigma 1 (3869^2)) ≠ 2*3869*sigma 1 3869 :=
  test_value 3869 15468789 3996 23642240
    (sigma_cert 53 2 5329 pr53 (by decide +kernel) (sigma_cert 73 2 1 pr73 (by decide +kernel) sigma_unit))
    (sigma_cert 53 1 73 pr53 (by decide +kernel) (sigma_cert 73 1 1 pr73 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 5156263 pr3 (by decide +kernel) (sigma_cert 7 1 736609 pr7 (by decide +kernel) (sigma_cert 409 1 1801 pr409 (by decide +kernel) (sigma_cert 1801 1 1 pr1801 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed4071 : sigma 1 (sigma 1 (4071^2)) ≠ 2*4071*sigma 1 4071 :=
  test_value 4071 25456249 5760 31736320
    (sigma_cert 3 2 1841449 pr3 (by decide +kernel) (sigma_cert 23 2 3481 pr23 (by decide +kernel) (sigma_cert 59 2 1 pr59 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1357 pr3 (by decide +kernel) (sigma_cert 23 1 59 pr23 (by decide +kernel) (sigma_cert 59 1 1 pr59 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 3636607 pr7 (by decide +kernel) (sigma_cert 13 1 279739 pr13 (by decide +kernel) (sigma_cert 79 1 3541 pr79 (by decide +kernel) (sigma_cert 3541 1 1 pr3541 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed4209 : sigma 1 (sigma 1 (4209^2)) ≠ 2*4209*sigma 1 4209 :=
  test_value 4209 27195987 5952 45911040
    (sigma_cert 3 2 1968409 pr3 (by decide +kernel) (sigma_cert 23 2 3721 pr23 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1403 pr3 (by decide +kernel) (sigma_cert 23 1 61 pr23 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 9065329 pr3 (by decide +kernel) (sigma_cert 7 1 1295047 pr7 (by decide +kernel) (sigma_cert 13 2 7663 pr13 (by decide +kernel) (sigma_cert 79 1 97 pr79 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed4371 : sigma 1 (sigma 1 (4371^2)) ≠ 2*4371*sigma 1 4371 :=
  test_value 4371 29135613 6144 43802752
    (sigma_cert 3 2 2122849 pr3 (by decide +kernel) (sigma_cert 31 2 2209 pr31 (by decide +kernel) (sigma_cert 47 2 1 pr47 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1457 pr3 (by decide +kernel) (sigma_cert 31 1 47 pr31 (by decide +kernel) (sigma_cert 47 1 1 pr47 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 9711871 pr3 (by decide +kernel) (sigma_cert 13 1 747067 pr13 (by decide +kernel) (sigma_cert 37 1 20191 pr37 (by decide +kernel) (sigma_cert 61 1 331 pr61 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed4433 : sigma 1 (sigma 1 (4433^2)) ≠ 2*4433*sigma 1 4433 :=
  test_value 4433 24168627 5376 42814720
    (sigma_cert 11 2 162409 pr11 (by decide +kernel) (sigma_cert 13 2 961 pr13 (by decide +kernel) (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 11 1 403 pr11 (by decide +kernel) (sigma_cert 13 1 31 pr13 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 2685403 pr3 (by decide +kernel) (sigma_cert 7 1 383629 pr7 (by decide +kernel) (sigma_cert 19 1 20191 pr19 (by decide +kernel) (sigma_cert 61 1 331 pr61 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed4575 : sigma 1 (sigma 1 (4575^2)) ≠ 2*4575*sigma 1 4575 :=
  test_value 4575 38408799 7688 61979904
    (sigma_cert 3 2 2325625 pr3 (by decide +kernel) (sigma_cert 5 4 3721 pr5 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1525 pr3 (by decide +kernel) (sigma_cert 5 2 61 pr5 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 12802933 pr3 (by decide +kernel) (sigma_cert 11 1 1163903 pr11 (by decide +kernel) (sigma_cert 13 2 6887 pr13 (by decide +kernel) (sigma_cert 71 1 97 pr71 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed4841 : sigma 1 (sigma 1 (4841^2)) ≠ 2*4841*sigma 1 4841 :=
  test_value 4841 24179241 4992 33662528
    (sigma_cert 47 2 10609 pr47 (by decide +kernel) (sigma_cert 103 2 1 pr103 (by decide +kernel) sigma_unit))
    (sigma_cert 47 1 103 pr47 (by decide +kernel) (sigma_cert 103 1 1 pr103 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 8059747 pr3 (by decide +kernel) (sigma_cert 37 1 217831 pr37 (by decide +kernel) (sigma_cert 61 1 3571 pr61 (by decide +kernel) (sigma_cert 3571 1 1 pr3571 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed4941 : sigma 1 (sigma 1 (4941^2)) ≠ 2*4941*sigma 1 4941 :=
  test_value 4941 37228503 7502 54375888
    (sigma_cert 3 8 3721 pr3 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit))
    (sigma_cert 3 4 61 pr3 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 12409501 pr3 (by decide +kernel) (sigma_cert 13 2 73429 pr13 (by decide +kernel) (sigma_cert 97 1 757 pr97 (by decide +kernel) (sigma_cert 757 1 1 pr757 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed5069 : sigma 1 (sigma 1 (5069^2)) ≠ 2*5069*sigma 1 5069 :=
  test_value 5069 26602149 5244 43597248
    (sigma_cert 37 2 18769 pr37 (by decide +kernel) (sigma_cert 137 2 1 pr137 (by decide +kernel) sigma_unit))
    (sigma_cert 37 1 137 pr37 (by decide +kernel) (sigma_cert 137 1 1 pr137 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 8867383 pr3 (by decide +kernel) (sigma_cert 7 2 180967 pr7 (by decide +kernel) (sigma_cert 37 1 4891 pr37 (by decide +kernel) (sigma_cert 67 1 73 pr67 (by decide +kernel) (sigma_cert 73 1 1 pr73 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed5307 : sigma 1 (sigma 1 (5307^2)) ≠ 2*5307*sigma 1 5307 :=
  test_value 5307 42834909 7440 63441280
    (sigma_cert 3 2 3129361 pr3 (by decide +kernel) (sigma_cert 29 2 3721 pr29 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1769 pr3 (by decide +kernel) (sigma_cert 29 1 61 pr29 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 14278303 pr3 (by decide +kernel) (sigma_cert 13 3 6499 pr13 (by decide +kernel) (sigma_cert 67 1 97 pr67 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed5673 : sigma 1 (sigma 1 (5673^2)) ≠ 2*5673*sigma 1 5673 :=
  test_value 5673 48834747 7936 77403144
    (sigma_cert 3 2 3575881 pr3 (by decide +kernel) (sigma_cert 31 2 3721 pr31 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 1891 pr3 (by decide +kernel) (sigma_cert 31 1 61 pr31 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 5426083 pr3 (by decide +kernel) (sigma_cert 13 2 32107 pr13 (by decide +kernel) (sigma_cert 97 1 331 pr97 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed6045 : sigma 1 (sigma 1 (6045^2)) ≠ 2*6045*sigma 1 6045 :=
  test_value 6045 73232757 10752 119881216
    (sigma_cert 3 2 4060225 pr3 (by decide +kernel) (sigma_cert 5 2 162409 pr5 (by decide +kernel) (sigma_cert 13 2 961 pr13 (by decide +kernel) (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 1 2015 pr3 (by decide +kernel) (sigma_cert 5 1 403 pr5 (by decide +kernel) (sigma_cert 13 1 31 pr13 (by decide +kernel) (sigma_cert 31 1 1 pr31 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 2 8136973 pr3 (by decide +kernel) (sigma_cert 13 1 625921 pr13 (by decide +kernel) (sigma_cert 31 1 20191 pr31 (by decide +kernel) (sigma_cert 61 1 331 pr61 (by decide +kernel) (sigma_cert 331 1 1 pr331 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed6169 : sigma 1 (sigma 1 (6169^2)) ≠ 2*6169*sigma 1 6169 :=
  test_value 6169 39522393 6400 57264688
    (sigma_cert 31 2 39601 pr31 (by decide +kernel) (sigma_cert 199 2 1 pr199 (by decide +kernel) sigma_unit))
    (sigma_cert 31 1 199 pr31 (by decide +kernel) (sigma_cert 199 1 1 pr199 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 4391377 pr3 (by decide +kernel) (sigma_cert 331 1 13267 pr331 (by decide +kernel) (sigma_cert 13267 1 1 pr13267 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed6405 : sigma 1 (sigma 1 (6405^2)) ≠ 2*6405*sigma 1 6405 :=
  test_value 6405 86899293 11904 149210880
    (sigma_cert 3 2 4558225 pr3 (by decide +kernel) (sigma_cert 5 2 182329 pr5 (by decide +kernel) (sigma_cert 7 2 3721 pr7 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 1 2135 pr3 (by decide +kernel) (sigma_cert 5 1 427 pr5 (by decide +kernel) (sigma_cert 7 1 61 pr7 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 2 9655477 pr3 (by decide +kernel) (sigma_cert 13 2 57133 pr13 (by decide +kernel) (sigma_cert 19 1 3007 pr19 (by decide +kernel) (sigma_cert 31 1 97 pr31 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed6519 : sigma 1 (sigma 1 (6519^2)) ≠ 2*6519*sigma 1 6519 :=
  test_value 6519 64128337 9072 79166080
    (sigma_cert 3 2 4721929 pr3 (by decide +kernel) (sigma_cert 41 2 2809 pr41 (by decide +kernel) (sigma_cert 53 2 1 pr53 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 2173 pr3 (by decide +kernel) (sigma_cert 41 1 53 pr41 (by decide +kernel) (sigma_cert 53 1 1 pr53 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 9161191 pr7 (by decide +kernel) (sigma_cert 13 1 704707 pr13 (by decide +kernel) (sigma_cert 409 1 1723 pr409 (by decide +kernel) (sigma_cert 1723 1 1 pr1723 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed6527 : sigma 1 (sigma 1 (6527^2)) ≠ 2*6527*sigma 1 6527 :=
  test_value 6527 43720131 6696 73457664
    (sigma_cert 61 2 11449 pr61 (by decide +kernel) (sigma_cert 107 2 1 pr107 (by decide +kernel) sigma_unit))
    (sigma_cert 61 1 107 pr61 (by decide +kernel) (sigma_cert 107 1 1 pr107 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 14573377 pr3 (by decide +kernel) (sigma_cert 7 1 2081911 pr7 (by decide +kernel) (sigma_cert 13 2 12319 pr13 (by decide +kernel) (sigma_cert 97 1 127 pr97 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed6771 : sigma 1 (sigma 1 (6771^2)) ≠ 2*6771*sigma 1 6771 :=
  test_value 6771 69194853 9424 126829248
    (sigma_cert 3 2 5094049 pr3 (by decide +kernel) (sigma_cert 37 2 3721 pr37 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 2257 pr3 (by decide +kernel) (sigma_cert 37 1 61 pr37 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 7688317 pr3 (by decide +kernel) (sigma_cert 7 1 1098331 pr7 (by decide +kernel) (sigma_cert 13 2 6499 pr13 (by decide +kernel) (sigma_cert 67 1 97 pr67 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed6893 : sigma 1 (sigma 1 (6893^2)) ≠ 2*6893*sigma 1 6893 :=
  test_value 6893 48736389 7068 71162112
    (sigma_cert 61 2 12769 pr61 (by decide +kernel) (sigma_cert 113 2 1 pr113 (by decide +kernel) sigma_unit))
    (sigma_cert 61 1 113 pr61 (by decide +kernel) (sigma_cert 113 1 1 pr113 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 16245463 pr3 (by decide +kernel) (sigma_cert 13 2 96127 pr13 (by decide +kernel) (sigma_cert 97 1 991 pr97 (by decide +kernel) (sigma_cert 991 1 1 pr991 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed7503 : sigma 1 (sigma 1 (7503^2)) ≠ 2*7503*sigma 1 7503 :=
  test_value 7503 84735417 10416 123672864
    (sigma_cert 3 2 6255001 pr3 (by decide +kernel) (sigma_cert 41 2 3721 pr41 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 2501 pr3 (by decide +kernel) (sigma_cert 41 1 61 pr41 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 28245139 pr3 (by decide +kernel) (sigma_cert 13 2 167131 pr13 (by decide +kernel) (sigma_cert 97 1 1723 pr97 (by decide +kernel) (sigma_cert 1723 1 1 pr1723 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed7719 : sigma 1 (sigma 1 (7719^2)) ≠ 2*7719*sigma 1 7719 :=
  test_value 7719 90014457 10752 136837120
    (sigma_cert 3 2 6620329 pr3 (by decide +kernel) (sigma_cert 31 2 6889 pr31 (by decide +kernel) (sigma_cert 83 2 1 pr83 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 2573 pr3 (by decide +kernel) (sigma_cert 31 1 83 pr31 (by decide +kernel) (sigma_cert 83 1 1 pr83 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 30004819 pr3 (by decide +kernel) (sigma_cert 13 1 2308063 pr13 (by decide +kernel) (sigma_cert 19 1 121477 pr19 (by decide +kernel) (sigma_cert 331 1 367 pr331 (by decide +kernel) (sigma_cert 367 1 1 pr367 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed7869 : sigma 1 (sigma 1 (7869^2)) ≠ 2*7869*sigma 1 7869 :=
  test_value 7869 93095847 10912 147345744
    (sigma_cert 3 2 6880129 pr3 (by decide +kernel) (sigma_cert 43 2 3721 pr43 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 2623 pr3 (by decide +kernel) (sigma_cert 43 1 61 pr43 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 10343983 pr3 (by decide +kernel) (sigma_cert 13 2 61207 pr13 (by decide +kernel) (sigma_cert 97 1 631 pr97 (by decide +kernel) (sigma_cert 631 1 1 pr631 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed8479 : sigma 1 (sigma 1 (8479^2)) ≠ 2*8479*sigma 1 8479 :=
  test_value 8479 73620963 8680 116571000
    (sigma_cert 61 2 19321 pr61 (by decide +kernel) (sigma_cert 139 2 1 pr139 (by decide +kernel) sigma_unit))
    (sigma_cert 61 1 139 pr61 (by decide +kernel) (sigma_cert 139 1 1 pr139 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 8180107 pr3 (by decide +kernel) (sigma_cert 13 2 48403 pr13 (by decide +kernel) (sigma_cert 97 1 499 pr97 (by decide +kernel) (sigma_cert 499 1 1 pr499 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed8601 : sigma 1 (sigma 1 (8601^2)) ≠ 2*8601*sigma 1 8601 :=
  test_value 8601 110997003 11904 169010016
    (sigma_cert 3 2 8219689 pr3 (by decide +kernel) (sigma_cert 47 2 3721 pr47 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 2867 pr3 (by decide +kernel) (sigma_cert 47 1 61 pr47 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 36999001 pr3 (by decide +kernel) (sigma_cert 13 2 218929 pr13 (by decide +kernel) (sigma_cert 37 1 5917 pr37 (by decide +kernel) (sigma_cert 61 1 97 pr61 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed8845 : sigma 1 (sigma 1 (8845^2)) ≠ 2*8845*sigma 1 8845 :=
  test_value 8845 102144783 11160 156097536
    (sigma_cert 5 2 3129361 pr5 (by decide +kernel) (sigma_cert 29 2 3721 pr29 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 1769 pr5 (by decide +kernel) (sigma_cert 29 1 61 pr29 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 34048261 pr3 (by decide +kernel) (sigma_cert 13 2 201469 pr13 (by decide +kernel) (sigma_cert 31 1 6499 pr31 (by decide +kernel) (sigma_cert 67 1 97 pr67 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed8967 : sigma 1 (sigma 1 (8967^2)) ≠ 2*8967*sigma 1 8967 :=
  test_value 8967 137750379 14136 201004272
    (sigma_cert 3 2 8934121 pr3 (by decide +kernel) (sigma_cert 7 4 3721 pr7 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 2989 pr3 (by decide +kernel) (sigma_cert 7 2 61 pr7 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 45916793 pr3 (by decide +kernel) (sigma_cert 13 2 271697 pr13 (by decide +kernel) (sigma_cert 97 1 2801 pr97 (by decide +kernel) (sigma_cert 2801 1 1 pr2801 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed9169 : sigma 1 (sigma 1 (9169^2)) ≠ 2*9169*sigma 1 9169 :=
  test_value 9169 86184889 9396 98741120
    (sigma_cert 53 2 29929 pr53 (by decide +kernel) (sigma_cert 173 2 1 pr173 (by decide +kernel) sigma_unit))
    (sigma_cert 53 1 173 pr53 (by decide +kernel) (sigma_cert 173 1 1 pr173 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 12312127 pr7 (by decide +kernel) (sigma_cert 409 1 30103 pr409 (by decide +kernel) (sigma_cert 30103 1 1 pr30103 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed9699 : sigma 1 (sigma 1 (9699^2)) ≠ 2*9699*sigma 1 9699 :=
  test_value 9699 140799477 13392 235294080
    (sigma_cert 3 2 10452289 pr3 (by decide +kernel) (sigma_cert 53 2 3721 pr53 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 3233 pr3 (by decide +kernel) (sigma_cert 53 1 61 pr53 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 46933159 pr3 (by decide +kernel) (sigma_cert 7 1 6704737 pr7 (by decide +kernel) (sigma_cert 13 2 39673 pr13 (by decide +kernel) (sigma_cert 97 1 409 pr97 (by decide +kernel) (sigma_cert 409 1 1 pr409 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed9779 : sigma 1 (sigma 1 (9779^2)) ≠ 2*9779*sigma 1 9779 :=
  test_value 9779 123244317 12288 214762080
    (sigma_cert 7 2 1951609 pr7 (by decide +kernel) (sigma_cert 11 2 16129 pr11 (by decide +kernel) (sigma_cert 127 2 1 pr127 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 1397 pr7 (by decide +kernel) (sigma_cert 11 1 127 pr11 (by decide +kernel) (sigma_cert 127 1 1 pr127 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 13693813 pr3 (by decide +kernel) (sigma_cert 7 1 1956259 pr7 (by decide +kernel) (sigma_cert 19 2 5419 pr19 (by decide +kernel) (sigma_cert 5419 1 1 pr5419 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed10065 : sigma 1 (sigma 1 (10065^2)) ≠ 2*10065*sigma 1 10065 :=
  test_value 10065 202765017 17856 367288320
    (sigma_cert 3 2 11256025 pr3 (by decide +kernel) (sigma_cert 5 2 450241 pr5 (by decide +kernel) (sigma_cert 11 2 3721 pr11 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 1 3355 pr3 (by decide +kernel) (sigma_cert 5 1 671 pr5 (by decide +kernel) (sigma_cert 11 1 61 pr11 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 1 67588339 pr3 (by decide +kernel) (sigma_cert 7 1 9655477 pr7 (by decide +kernel) (sigma_cert 13 2 57133 pr13 (by decide +kernel) (sigma_cert 19 1 3007 pr19 (by decide +kernel) (sigma_cert 31 1 97 pr31 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit)))))) (by decide +kernel)
private theorem failed10191 : sigma 1 (sigma 1 (10191^2)) ≠ 2*10191*sigma 1 10191 :=
  test_value 10191 155553489 14080 288480192
    (sigma_cert 3 2 11539609 pr3 (by decide +kernel) (sigma_cert 43 2 6241 pr43 (by decide +kernel) (sigma_cert 79 2 1 pr79 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 3397 pr3 (by decide +kernel) (sigma_cert 43 1 79 pr43 (by decide +kernel) (sigma_cert 79 1 1 pr79 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 17283721 pr3 (by decide +kernel) (sigma_cert 7 2 352729 pr7 (by decide +kernel) (sigma_cert 13 1 27133 pr13 (by decide +kernel) (sigma_cert 43 1 631 pr43 (by decide +kernel) (sigma_cert 631 1 1 pr631 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed10797 : sigma 1 (sigma 1 (10797^2)) ≠ 2*10797*sigma 1 10797 :=
  test_value 10797 174142839 14880 254088912
    (sigma_cert 3 2 12952801 pr3 (by decide +kernel) (sigma_cert 59 2 3721 pr59 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 3599 pr3 (by decide +kernel) (sigma_cert 59 1 61 pr59 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 58047613 pr3 (by decide +kernel) (sigma_cert 13 2 343477 pr13 (by decide +kernel) (sigma_cert 97 1 3541 pr97 (by decide +kernel) (sigma_cert 3541 1 1 pr3541 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed11651 : sigma 1 (sigma 1 (11651^2)) ≠ 2*11651*sigma 1 11651 :=
  test_value 11651 138733959 11904 238837760
    (sigma_cert 61 2 36481 pr61 (by decide +kernel) (sigma_cert 191 2 1 pr191 (by decide +kernel) sigma_unit))
    (sigma_cert 61 1 191 pr61 (by decide +kernel) (sigma_cert 191 1 1 pr191 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 46244653 pr3 (by decide +kernel) (sigma_cert 7 1 6606379 pr7 (by decide +kernel) (sigma_cert 13 3 3007 pr13 (by decide +kernel) (sigma_cert 31 1 97 pr31 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed11895 : sigma 1 (sigma 1 (11895^2)) ≠ 2*11895*sigma 1 11895 :=
  test_value 11895 278992467 20832 462553728
    (sigma_cert 3 2 15721225 pr3 (by decide +kernel) (sigma_cert 5 2 628849 pr5 (by decide +kernel) (sigma_cert 13 2 3721 pr13 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 1 3965 pr3 (by decide +kernel) (sigma_cert 5 1 793 pr5 (by decide +kernel) (sigma_cert 13 1 61 pr13 (by decide +kernel) (sigma_cert 61 1 1 pr61 (by decide +kernel) sigma_unit))))
    (sigma_cert 3 2 30999163 pr3 (by decide +kernel) (sigma_cert 13 2 183427 pr13 (by decide +kernel) (sigma_cert 31 1 5917 pr31 (by decide +kernel) (sigma_cert 61 1 97 pr61 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed12261 : sigma 1 (sigma 1 (12261^2)) ≠ 2*12261*sigma 1 12261 :=
  test_value 12261 224108703 16864 425251008
    (sigma_cert 3 2 16703569 pr3 (by decide +kernel) (sigma_cert 61 2 4489 pr61 (by decide +kernel) (sigma_cert 67 2 1 pr67 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 4087 pr3 (by decide +kernel) (sigma_cert 61 1 67 pr61 (by decide +kernel) (sigma_cert 67 1 1 pr67 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 24900967 pr3 (by decide +kernel) (sigma_cert 7 2 508183 pr7 (by decide +kernel) (sigma_cert 13 2 3007 pr13 (by decide +kernel) (sigma_cert 31 1 97 pr31 (by decide +kernel) (sigma_cert 97 1 1 pr97 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed12283 : sigma 1 (sigma 1 (12283^2)) ≠ 2*12283*sigma 1 12283 :=
  test_value 12283 153916639 12528 153951856
    (sigma_cert 71 2 29929 pr71 (by decide +kernel) (sigma_cert 173 2 1 pr173 (by decide +kernel) sigma_unit))
    (sigma_cert 71 1 173 pr71 (by decide +kernel) (sigma_cert 173 1 1 pr173 (by decide +kernel) sigma_unit))
    (sigma_cert 5113 1 30103 pr5113 (by decide +kernel) (sigma_cert 30103 1 1 pr30103 (by decide +kernel) sigma_unit)) (by decide +kernel)
private theorem failed12865 : sigma 1 (sigma 1 (12865^2)) ≠ 2*12865*sigma 1 12865 :=
  test_value 12865 214649859 16128 312770560
    (sigma_cert 5 2 6620329 pr5 (by decide +kernel) (sigma_cert 31 2 6889 pr31 (by decide +kernel) (sigma_cert 83 2 1 pr83 (by decide +kernel) sigma_unit)))
    (sigma_cert 5 1 2573 pr5 (by decide +kernel) (sigma_cert 31 1 83 pr31 (by decide +kernel) (sigma_cert 83 1 1 pr83 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 71549953 pr3 (by decide +kernel) (sigma_cert 19 1 3765787 pr19 (by decide +kernel) (sigma_cert 31 1 121477 pr31 (by decide +kernel) (sigma_cert 331 1 367 pr331 (by decide +kernel) (sigma_cert 367 1 1 pr367 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed14769 : sigma 1 (sigma 1 (14769^2)) ≠ 2*14769*sigma 1 14769 :=
  test_value 14769 327634401 21920 440645696
    (sigma_cert 3 6 299209 pr3 (by decide +kernel) (sigma_cert 547 2 1 pr547 (by decide +kernel) sigma_unit))
    (sigma_cert 3 3 547 pr3 (by decide +kernel) (sigma_cert 547 1 1 pr547 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 109211467 pr3 (by decide +kernel) (sigma_cert 163 1 670009 pr163 (by decide +kernel) (sigma_cert 613 1 1093 pr613 (by decide +kernel) (sigma_cert 1093 1 1 pr1093 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed15563 : sigma 1 (sigma 1 (15563^2)) ≠ 2*15563*sigma 1 15563 :=
  test_value 15563 246563247 15840 412114560
    (sigma_cert 79 2 38809 pr79 (by decide +kernel) (sigma_cert 197 2 1 pr197 (by decide +kernel) sigma_unit))
    (sigma_cert 79 1 197 pr79 (by decide +kernel) (sigma_cert 197 1 1 pr197 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 82187749 pr3 (by decide +kernel) (sigma_cert 7 2 1677301 pr7 (by decide +kernel) (sigma_cert 19 1 88279 pr19 (by decide +kernel) (sigma_cert 43 1 2053 pr43 (by decide +kernel) (sigma_cert 2053 1 1 pr2053 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed17671 : sigma 1 (sigma 1 (17671^2)) ≠ 2*17671*sigma 1 17671 :=
  test_value 17671 320810539 18144 373266688
    (sigma_cert 41 2 185761 pr41 (by decide +kernel) (sigma_cert 431 2 1 pr431 (by decide +kernel) sigma_unit))
    (sigma_cert 41 1 431 pr41 (by decide +kernel) (sigma_cert 431 1 1 pr431 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 45830077 pr7 (by decide +kernel) (sigma_cert 67 1 684031 pr67 (by decide +kernel) (sigma_cert 397 1 1723 pr397 (by decide +kernel) (sigma_cert 1723 1 1 pr1723 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed21293 : sigma 1 (sigma 1 (21293^2)) ≠ 2*21293*sigma 1 21293 :=
  test_value 21293 459980157 21600 760840192
    (sigma_cert 107 2 39601 pr107 (by decide +kernel) (sigma_cert 199 2 1 pr199 (by decide +kernel) sigma_unit))
    (sigma_cert 107 1 199 pr107 (by decide +kernel) (sigma_cert 199 1 1 pr199 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 153326719 pr3 (by decide +kernel) (sigma_cert 7 1 21903817 pr7 (by decide +kernel) (sigma_cert 13 1 1684909 pr13 (by decide +kernel) (sigma_cert 127 1 13267 pr127 (by decide +kernel) (sigma_cert 13267 1 1 pr13267 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed21659 : sigma 1 (sigma 1 (21659^2)) ≠ 2*21659*sigma 1 21659 :=
  test_value 21659 518919205 23940 712036224
    (sigma_cert 11 4 32041 pr11 (by decide +kernel) (sigma_cert 179 2 1 pr179 (by decide +kernel) sigma_unit))
    (sigma_cert 11 2 179 pr11 (by decide +kernel) (sigma_cert 179 1 1 pr179 (by decide +kernel) sigma_unit))
    (sigma_cert 5 1 103783841 pr5 (by decide +kernel) (sigma_cert 7 1 14826263 pr7 (by decide +kernel) (sigma_cert 3221 1 4603 pr3221 (by decide +kernel) (sigma_cert 4603 1 1 pr4603 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed22883 : sigma 1 (sigma 1 (22883^2)) ≠ 2*22883*sigma 1 22883 :=
  test_value 22883 612178157 26676 644684160
    (sigma_cert 7 4 218089 pr7 (by decide +kernel) (sigma_cert 467 2 1 pr467 (by decide +kernel) sigma_unit))
    (sigma_cert 7 2 467 pr7 (by decide +kernel) (sigma_cert 467 1 1 pr467 (by decide +kernel) sigma_unit))
    (sigma_cert 19 1 32219903 pr19 (by decide +kernel) (sigma_cert 2801 1 11503 pr2801 (by decide +kernel) (sigma_cert 11503 1 1 pr11503 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed30699 : sigma 1 (sigma 1 (30699^2)) ≠ 2*30699*sigma 1 30699 :=
  test_value 30699 1417310661 45980 2073839488
    (sigma_cert 3 8 143641 pr3 (by decide +kernel) (sigma_cert 379 2 1 pr379 (by decide +kernel) sigma_unit))
    (sigma_cert 3 4 379 pr3 (by decide +kernel) (sigma_cert 379 1 1 pr379 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 472436887 pr3 (by decide +kernel) (sigma_cert 13 1 36341299 pr13 (by decide +kernel) (sigma_cert 61 1 595759 pr61 (by decide +kernel) (sigma_cert 757 1 787 pr757 (by decide +kernel) (sigma_cert 787 1 1 pr787 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed30749 : sigma 1 (sigma 1 (30749^2)) ≠ 2*30749*sigma 1 30749 :=
  test_value 30749 958372149 31164 1460938880
    (sigma_cert 97 2 100489 pr97 (by decide +kernel) (sigma_cert 317 2 1 pr317 (by decide +kernel) sigma_unit))
    (sigma_cert 97 1 317 pr97 (by decide +kernel) (sigma_cert 317 1 1 pr317 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 319457383 pr3 (by decide +kernel) (sigma_cert 7 1 45636769 pr7 (by decide +kernel) (sigma_cert 3169 1 14401 pr3169 (by decide +kernel) (sigma_cert 14401 1 1 pr14401 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed32125 : sigma 1 (sigma 1 (32125^2)) ≠ 2*32125*sigma 1 32125 :=
  test_value 32125 1295042017 40248 1317550592
    (sigma_cert 5 6 66049 pr5 (by decide +kernel) (sigma_cert 257 2 1 pr257 (by decide +kernel) sigma_unit))
    (sigma_cert 5 3 257 pr5 (by decide +kernel) (sigma_cert 257 1 1 pr257 (by decide +kernel) sigma_unit))
    (sigma_cert 61 1 21230197 pr61 (by decide +kernel) (sigma_cert 1087 1 19531 pr1087 (by decide +kernel) (sigma_cert 19531 1 1 pr19531 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed32279 : sigma 1 (sigma 1 (32279^2)) ≠ 2*32279*sigma 1 32279 :=
  test_value 32279 1134699293 35136 1449570816
    (sigma_cert 13 4 36481 pr13 (by decide +kernel) (sigma_cert 191 2 1 pr191 (by decide +kernel) sigma_unit))
    (sigma_cert 13 2 191 pr13 (by decide +kernel) (sigma_cert 191 1 1 pr191 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 162099899 pr7 (by decide +kernel) (sigma_cert 13 2 959171 pr13 (by decide +kernel) (sigma_cert 31 1 30941 pr31 (by decide +kernel) (sigma_cert 30941 1 1 pr30941 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed34417 : sigma 1 (sigma 1 (34417^2)) ≠ 2*34417*sigma 1 34417 :=
  test_value 34417 1198352241 34816 1731343120
    (sigma_cert 127 2 73441 pr127 (by decide +kernel) (sigma_cert 271 2 1 pr271 (by decide +kernel) sigma_unit))
    (sigma_cert 127 1 271 pr127 (by decide +kernel) (sigma_cert 271 1 1 pr271 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 133150249 pr3 (by decide +kernel) (sigma_cert 5419 1 24571 pr5419 (by decide +kernel) (sigma_cert 24571 1 1 pr24571 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed43039 : sigma 1 (sigma 1 (43039^2)) ≠ 2*43039*sigma 1 43039 :=
  test_value 43039 1870390179 43456 3089545472
    (sigma_cert 193 2 49729 pr193 (by decide +kernel) (sigma_cert 223 2 1 pr223 (by decide +kernel) sigma_unit))
    (sigma_cert 193 1 223 pr193 (by decide +kernel) (sigma_cert 223 1 1 pr223 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 207821131 pr3 (by decide +kernel) (sigma_cert 7 1 29688733 pr7 (by decide +kernel) (sigma_cert 1783 1 16651 pr1783 (by decide +kernel) (sigma_cert 16651 1 1 pr16651 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed53013 : sigma 1 (sigma 1 (53013^2)) ≠ 2*53013*sigma 1 53013 :=
  test_value 53013 4170537007 72576 5225733632
    (sigma_cert 3 2 312264241 pr3 (by decide +kernel) (sigma_cert 41 2 185761 pr41 (by decide +kernel) (sigma_cert 431 2 1 pr431 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 17671 pr3 (by decide +kernel) (sigma_cert 41 1 431 pr41 (by decide +kernel) (sigma_cert 431 1 1 pr431 (by decide +kernel) sigma_unit)))
    (sigma_cert 7 1 595791001 pr7 (by decide +kernel) (sigma_cert 13 1 45830077 pr13 (by decide +kernel) (sigma_cert 67 1 684031 pr67 (by decide +kernel) (sigma_cert 397 1 1723 pr397 (by decide +kernel) (sigma_cert 1723 1 1 pr1723 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed68649 : sigma 1 (sigma 1 (68649^2)) ≠ 2*68649*sigma 1 68649 :=
  test_value 68649 7958316041 106704 9025578240
    (sigma_cert 3 2 523631689 pr3 (by decide +kernel) (sigma_cert 7 4 218089 pr7 (by decide +kernel) (sigma_cert 467 2 1 pr467 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 22883 pr3 (by decide +kernel) (sigma_cert 7 2 467 pr7 (by decide +kernel) (sigma_cert 467 1 1 pr467 (by decide +kernel) sigma_unit)))
    (sigma_cert 13 1 612178157 pr13 (by decide +kernel) (sigma_cert 19 1 32219903 pr19 (by decide +kernel) (sigma_cert 2801 1 11503 pr2801 (by decide +kernel) (sigma_cert 11503 1 1 pr11503 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed73845 : sigma 1 (sigma 1 (73845^2)) ≠ 2*73845*sigma 1 73845 :=
  test_value 73845 10156666431 131520 14100662272
    (sigma_cert 3 6 7480225 pr3 (by decide +kernel) (sigma_cert 5 2 299209 pr5 (by decide +kernel) (sigma_cert 547 2 1 pr547 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 3 2735 pr3 (by decide +kernel) (sigma_cert 5 1 547 pr5 (by decide +kernel) (sigma_cert 547 1 1 pr547 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 1 3385555477 pr3 (by decide +kernel) (sigma_cert 31 1 109211467 pr31 (by decide +kernel) (sigma_cert 163 1 670009 pr163 (by decide +kernel) (sigma_cert 613 1 1093 pr613 (by decide +kernel) (sigma_cert 1093 1 1 pr1093 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed82597 : sigma 1 (sigma 1 (82597^2)) ≠ 2*82597*sigma 1 82597 :=
  test_value 82597 6880322421 83296 11456788096
    (sigma_cert 151 2 299209 pr151 (by decide +kernel) (sigma_cert 547 2 1 pr547 (by decide +kernel) sigma_unit))
    (sigma_cert 151 1 547 pr151 (by decide +kernel) (sigma_cert 547 1 1 pr547 (by decide +kernel) sigma_unit))
    (sigma_cert 3 2 764480269 pr3 (by decide +kernel) (sigma_cert 7 1 109211467 pr7 (by decide +kernel) (sigma_cert 163 1 670009 pr163 (by decide +kernel) (sigma_cert 613 1 1093 pr613 (by decide +kernel) (sigma_cert 1093 1 1 pr1093 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed103383 : sigma 1 (sigma 1 (103383^2)) ≠ 2*103383*sigma 1 103383 :=
  test_value 103383 18675160857 175360 28641970240
    (sigma_cert 3 6 14661241 pr3 (by decide +kernel) (sigma_cert 7 2 299209 pr7 (by decide +kernel) (sigma_cert 547 2 1 pr547 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 3 3829 pr3 (by decide +kernel) (sigma_cert 7 1 547 pr7 (by decide +kernel) (sigma_cert 547 1 1 pr547 (by decide +kernel) sigma_unit)))
    (sigma_cert 3 2 2075017873 pr3 (by decide +kernel) (sigma_cert 19 1 109211467 pr19 (by decide +kernel) (sigma_cert 163 1 670009 pr163 (by decide +kernel) (sigma_cert 613 1 1093 pr613 (by decide +kernel) (sigma_cert 1093 1 1 pr1093 (by decide +kernel) sigma_unit))))) (by decide +kernel)
private theorem failed129839 : sigma 1 (sigma 1 (129839^2)) ≠ 2*129839*sigma 1 129839 :=
  test_value 129839 16986766899 130824 22651794640
    (sigma_cert 157 2 683929 pr157 (by decide +kernel) (sigma_cert 827 2 1 pr827 (by decide +kernel) sigma_unit))
    (sigma_cert 157 1 827 pr157 (by decide +kernel) (sigma_cert 827 1 1 pr827 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 5662255633 pr3 (by decide +kernel) (sigma_cert 8269 1 684757 pr8269 (by decide +kernel) (sigma_cert 684757 1 1 pr684757 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed178267 : sigma 1 (sigma 1 (178267^2)) ≠ 2*178267*sigma 1 178267 :=
  test_value 178267 32156258143 180360 32473341056
    (sigma_cert 89 2 4012009 pr89 (by decide +kernel) (sigma_cert 2003 2 1 pr2003 (by decide +kernel) sigma_unit))
    (sigma_cert 89 1 2003 pr89 (by decide +kernel) (sigma_cert 2003 1 1 pr2003 (by decide +kernel) sigma_unit))
    (sigma_cert 103 1 312196681 pr103 (by decide +kernel) (sigma_cert 8011 1 38971 pr8011 (by decide +kernel) (sigma_cert 38971 1 1 pr38971 (by decide +kernel) sigma_unit))) (by decide +kernel)
private theorem failed181547 : sigma 1 (sigma 1 (181547^2)) ≠ 2*181547*sigma 1 181547 :=
  test_value 181547 33443146191 184176 58697264640
    (sigma_cert 71 2 6538249 pr71 (by decide +kernel) (sigma_cert 2557 2 1 pr2557 (by decide +kernel) sigma_unit))
    (sigma_cert 71 1 2557 pr71 (by decide +kernel) (sigma_cert 2557 1 1 pr2557 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 11147715397 pr3 (by decide +kernel) (sigma_cert 7 1 1592530771 pr7 (by decide +kernel) (sigma_cert 13 2 9423259 pr13 (by decide +kernel) (sigma_cert 19 1 495961 pr19 (by decide +kernel) (sigma_cert 97 1 5113 pr97 (by decide +kernel) (sigma_cert 5113 1 1 pr5113 (by decide +kernel) sigma_unit)))))) (by decide +kernel)
private theorem failed206029 : sigma 1 (sigma 1 (206029^2)) ≠ 2*206029*sigma 1 206029 :=
  test_value 206029 42723531613 207360 51557212608
    (sigma_cert 179 2 1324801 pr179 (by decide +kernel) (sigma_cert 1151 2 1 pr1151 (by decide +kernel) sigma_unit))
    (sigma_cert 179 1 1151 pr179 (by decide +kernel) (sigma_cert 1151 1 1 pr1151 (by decide +kernel) sigma_unit))
    (sigma_cert 7 1 6103361659 pr7 (by decide +kernel) (sigma_cert 19 2 16906819 pr19 (by decide +kernel) (sigma_cert 3673 1 4603 pr3673 (by decide +kernel) (sigma_cert 4603 1 1 pr4603 (by decide +kernel) sigma_unit)))) (by decide +kernel)
private theorem failed1132757 : sigma 1 (sigma 1 (1132757^2)) ≠ 2*1132757*sigma 1 1132757 :=
  test_value 1132757 1293157691301 1141536 2040114242048
    (sigma_cert 131 2 74770609 pr131 (by decide +kernel) (sigma_cert 8647 2 1 pr8647 (by decide +kernel) sigma_unit))
    (sigma_cert 131 1 8647 pr131 (by decide +kernel) (sigma_cert 8647 1 1 pr8647 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 431052563767 pr3 (by decide +kernel) (sigma_cert 7 1 61578937681 pr7 (by decide +kernel) (sigma_cert 37 1 1664295613 pr37 (by decide +kernel) (sigma_cert 157 1 10600609 pr157 (by decide +kernel) (sigma_cert 613 1 17293 pr613 (by decide +kernel) (sigma_cert 17293 1 1 pr17293 (by decide +kernel) sigma_unit)))))) (by decide +kernel)
private theorem failed2342843 : sigma 1 (sigma 1 (2342843^2)) ≠ 2*2342843*sigma 1 2342843 :=
  test_value 2342843 5522371519647 2357040 7853043632640
    (sigma_cert 167 2 196812841 pr167 (by decide +kernel) (sigma_cert 14029 2 1 pr14029 (by decide +kernel) sigma_unit))
    (sigma_cert 167 1 14029 pr167 (by decide +kernel) (sigma_cert 14029 1 1 pr14029 (by decide +kernel) sigma_unit))
    (sigma_cert 3 1 1840790506549 pr3 (by decide +kernel) (sigma_cert 19 1 96883710871 pr19 (by decide +kernel) (sigma_cert 97 2 10296919 pr97 (by decide +kernel) (sigma_cert 367 1 28057 pr367 (by decide +kernel) (sigma_cert 28057 1 1 pr28057 (by decide +kernel) sigma_unit))))) (by decide +kernel)

private theorem mul3 : ∀ p : ℕ, p.Prime → Odd p → Odd 3 → ¬ p ∣ 3 →
    sigma 1 (sigma 1 ((p*3)^2)) ≠ 2*(p*3)*sigma 1 (p*3) :=
  check_cofactor 3 13 [2,3,5,7,13,17,61,30941] [21,183]
    [(13,1)] [[2,7],[3,61],[2,2,5,7,17],[30941]]
    (sigma_cert 3 2 1 pr3 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr61, pr30941, trivial⟩
    ⟨failed21, failed183, trivial⟩ (by decide +kernel)
private theorem mul5 : ∀ p : ℕ, p.Prime → Odd p → Odd 5 → ¬ p ∣ 5 →
    sigma 1 (sigma 1 ((p*5)^2)) ≠ 2*(p*5)*sigma 1 (p*5) :=
  check_cofactor 5 31 [2,3,5,11,13,31,37,331,17351] []
    [(31,1)] [[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351]]
    (sigma_cert 5 2 1 pr5 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr31, pr37, pr331, pr17351, trivial⟩
    trivial (by decide +kernel)
private theorem mul7 : ∀ p : ℕ, p.Prime → Odd p → Odd 7 → ¬ p ∣ 7 →
    sigma 1 (sigma 1 ((p*7)^2)) ≠ 2*(p*7)*sigma 1 (p*7) :=
  check_cofactor 7 57 [2,3,5,11,13,19,127,151,181,911] [35,91]
    [(3,1),(19,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,5],[3,127],[2,2,2,5,181],[151,911]]
    (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr19, pr127, pr151, pr181, pr911, trivial⟩
    ⟨failed35, failed91, trivial⟩ (by decide +kernel)
private theorem mul9 : ∀ p : ℕ, p.Prime → Odd p → Odd 9 → ¬ p ∣ 9 →
    sigma 1 (sigma 1 ((p*9)^2)) ≠ 2*(p*9)*sigma 1 (p*9) :=
  check_cofactor 9 121 [2,3,5,7,11,19,37,43,61,3221,7321,45319] [63,171]
    [(11,2)] [[7,19],[2,2,2,3,61],[5,3221],[2,2,3,3,7,19,37],[43,45319],[2,2,2,2,3,61,7321]]
    (sigma_cert 3 4 1 pr3 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr19, pr37, pr43, pr61, pr3221, pr7321, pr45319, trivial⟩
    ⟨failed63, failed171, trivial⟩ (by decide +kernel)
private theorem mul11 : ∀ p : ℕ, p.Prime → Odd p → Odd 11 → ¬ p ∣ 11 →
    sigma 1 (sigma 1 ((p*11)^2)) ≠ 2*(p*11)*sigma 1 (p*11) :=
  check_cofactor 11 133 [2,3,5,7,19,127,151,181,911,2801] [55]
    [(7,1),(19,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,5],[3,127],[2,2,2,5,181],[151,911]]
    (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr19, pr127, pr151, pr181, pr911, pr2801, trivial⟩
    ⟨failed55, trivial⟩ (by decide +kernel)
private theorem mul13 : ∀ p : ℕ, p.Prime → Odd p → Odd 13 → ¬ p ∣ 13 →
    sigma 1 (sigma 1 ((p*13)^2)) ≠ 2*(p*13)*sigma 1 (p*13) :=
  check_cofactor 13 183 [2,3,5,11,13,31,61,97,131,1861,21491] [403]
    [(3,1),(61,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,31],[3,13,97],[2,2,31,1861],[5,131,21491]]
    (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr31, pr61, pr97, pr131, pr1861, pr21491, trivial⟩
    ⟨failed403, trivial⟩ (by decide +kernel)
private theorem mul15 : ∀ p : ℕ, p.Prime → Odd p → Odd 15 → ¬ p ∣ 15 →
    sigma 1 (sigma 1 ((p*15)^2)) ≠ 2*(p*15)*sigma 1 (p*15) :=
  check_cofactor 15 403 [2,3,5,7,11,13,17,31,37,61,331,17351,30941] [105,915]
    [(13,1),(31,1)] [[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351]]
    (sigma_cert 3 2 25 pr3 (by decide +kernel) (sigma_cert 5 2 1 pr5 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr31, pr37, pr61, pr331, pr17351, pr30941, trivial⟩
    ⟨failed105, failed915, trivial⟩ (by decide +kernel)
private theorem mul17 : ∀ p : ℕ, p.Prime → Odd p → Odd 17 → ¬ p ∣ 17 →
    sigma 1 (sigma 1 ((p*17)^2)) ≠ 2*(p*17)*sigma 1 (p*17) :=
  check_cofactor 17 307 [2,3,5,7,11,13,29,43,307,733,1051,1621,5231] [119,187]
    [(307,1)] [[2,2,7,11],[3,43,733],[2,2,2,5,5,5,7,11,13,29],[1051,1621,5231]]
    (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr29, pr43, pr307, pr733, pr1051, pr1621, pr5231, trivial⟩
    ⟨failed119, failed187, trivial⟩ (by decide +kernel)
private theorem mul19 : ∀ p : ℕ, p.Prime → Odd p → Odd 19 → ¬ p ∣ 19 →
    sigma 1 (sigma 1 ((p*19)^2)) ≠ 2*(p*19)*sigma 1 (p*19) :=
  check_cofactor 19 381 [2,3,5,11,13,127,1613,5419,262209281] [247]
    [(3,1),(127,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2,2,2,2,2],[3,5419],[2,2,2,2,2,2,2,2,5,1613],[262209281]]
    (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr127, pr1613, pr5419, pr262209281, trivial⟩
    ⟨failed247, trivial⟩ (by decide +kernel)
private theorem mul21 : ∀ p : ℕ, p.Prime → Odd p → Odd 21 → ¬ p ∣ 21 →
    sigma 1 (sigma 1 ((p*21)^2)) ≠ 2*(p*21)*sigma 1 (p*21) :=
  check_cofactor 21 741 [2,3,5,7,11,13,17,19,61,127,151,181,911,30941] [105,273,1281]
    [(3,1),(13,1),(19,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,5],[3,127],[2,2,2,5,181],[151,911]]
    (sigma_cert 3 2 49 pr3 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr61, pr127, pr151, pr181, pr911, pr30941, trivial⟩
    ⟨failed105, failed273, failed1281, trivial⟩ (by decide +kernel)
private theorem mul23 : ∀ p : ℕ, p.Prime → Odd p → Odd 23 → ¬ p ∣ 23 →
    sigma 1 (sigma 1 ((p*23)^2)) ≠ 2*(p*23)*sigma 1 (p*23) :=
  check_cofactor 23 553 [2,3,5,7,19,43,79,2801,3121,39449441] [115]
    [(7,1),(79,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,2,2,5],[3,7,7,43],[2,2,2,2,2,5,3121],[39449441]]
    (sigma_cert 23 2 1 pr23 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr19, pr43, pr79, pr2801, pr3121, pr39449441, trivial⟩
    ⟨failed115, trivial⟩ (by decide +kernel)
private theorem mul25 : ∀ p : ℕ, p.Prime → Odd p → Odd 25 → ¬ p ∣ 25 →
    sigma 1 (sigma 1 ((p*25)^2)) ≠ 2*(p*25)*sigma 1 (p*25) :=
  check_cofactor 25 781 [2,3,5,7,11,19,61,71,211,2221,2521,3221,5113] [75]
    [(11,1),(71,1)] [[2,2,3],[7,19],[2,2,2,3,61],[5,3221],[2,2,2,3,3],[5113],[2,2,2,2,3,3,2521],[5,11,211,2221]]
    (sigma_cert 5 4 1 pr5 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr19, pr61, pr71, pr211, pr2221, pr2521, pr3221, pr5113, trivial⟩
    ⟨failed75, trivial⟩ (by decide +kernel)
private theorem mul27 : ∀ p : ℕ, p.Prime → Odd p → Odd 27 → ¬ p ∣ 27 →
    sigma 1 (sigma 1 ((p*27)^2)) ≠ 2*(p*27)*sigma 1 (p*27) :=
  check_cofactor 27 1093 [2,3,5,11,31,547,1093,23893,398581,4189129561] [14769]
    [(1093,1)] [[2,547],[3,398581],[2,2,5,5,547,23893],[11,31,4189129561]]
    (sigma_cert 3 6 1 pr3 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr31, pr547, pr1093, pr23893, pr398581, pr4189129561, trivial⟩
    ⟨failed14769, trivial⟩ (by decide +kernel)
private theorem mul29 : ∀ p : ℕ, p.Prime → Odd p → Odd 29 → ¬ p ∣ 29 →
    sigma 1 (sigma 1 ((p*29)^2)) ≠ 2*(p*29)*sigma 1 (p*29) :=
  check_cofactor 29 871 [2,3,5,7,13,17,31,61,67,449,761,26881,30941] [87,203,493,1769]
    [(13,1),(67,1)] [[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,17],[3,7,7,31],[2,2,2,5,17,449],[761,26881]]
    (sigma_cert 29 2 1 pr29 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr31, pr61, pr67, pr449, pr761, pr26881, pr30941, trivial⟩
    ⟨failed87, failed203, failed493, failed1769, trivial⟩ (by decide +kernel)
private theorem mul31 : ∀ p : ℕ, p.Prime → Odd p → Odd 31 → ¬ p ∣ 31 →
    sigma 1 (sigma 1 ((p*31)^2)) ≠ 2*(p*31)*sigma 1 (p*31) :=
  check_cofactor 31 993 [2,3,5,7,11,13,29,83,331,1889,5233,37861,63601] [403,2573]
    [(3,1),(331,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,83],[3,7,5233],[2,2,2,29,83,1889],[5,37861,63601]]
    (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr29, pr83, pr331, pr1889, pr5233, pr37861, pr63601, trivial⟩
    ⟨failed403, failed2573, trivial⟩ (by decide +kernel)
private theorem mul33 : ∀ p : ℕ, p.Prime → Odd p → Odd 33 → ¬ p ∣ 33 →
    sigma 1 (sigma 1 ((p*33)^2)) ≠ 2*(p*33)*sigma 1 (p*33) :=
  check_cofactor 33 1729 [2,3,5,7,13,17,19,61,127,151,181,911,2801,30941] [165,231,2013]
    [(7,1),(13,1),(19,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,5],[3,127],[2,2,2,5,181],[151,911]]
    (sigma_cert 3 2 121 pr3 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr19, pr61, pr127, pr151, pr181, pr911, pr2801, pr30941, trivial⟩
    ⟨failed165, failed231, failed2013, trivial⟩ (by decide +kernel)
private theorem mul35 : ∀ p : ℕ, p.Prime → Odd p → Odd 35 → ¬ p ∣ 35 →
    sigma 1 (sigma 1 ((p*35)^2)) ≠ 2*(p*35)*sigma 1 (p*35) :=
  check_cofactor 35 1767 [2,3,5,11,13,19,31,37,127,151,181,331,911,17351] [455]
    [(3,1),(19,1),(31,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351]]
    (sigma_cert 5 2 49 pr5 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr11, pr13, pr19, pr31, pr37, pr127, pr151, pr181, pr331, pr911, pr17351, trivial⟩
    ⟨failed455, trivial⟩ (by decide +kernel)
private theorem mul37 : ∀ p : ℕ, p.Prime → Odd p → Odd 37 → ¬ p ∣ 37 →
    sigma 1 (sigma 1 ((p*37)^2)) ≠ 2*(p*37)*sigma 1 (p*37) :=
  check_cofactor 37 1407 [2,3,5,7,11,13,17,19,31,67,449,761,2801,26881] [481,629]
    [(3,1),(7,1),(67,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,17],[3,7,7,31],[2,2,2,5,17,449],[761,26881]]
    (sigma_cert 37 2 1 pr37 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr31, pr67, pr449, pr761, pr2801, pr26881, trivial⟩
    ⟨failed481, failed629, trivial⟩ (by decide +kernel)
private theorem mul39 : ∀ p : ℕ, p.Prime → Odd p → Odd 39 → ¬ p ∣ 39 →
    sigma 1 (sigma 1 ((p*39)^2)) ≠ 2*(p*39)*sigma 1 (p*39) :=
  check_cofactor 39 2379 [2,3,5,7,11,13,17,31,61,97,131,1861,21491,30941] [273,1209,2379]
    [(3,1),(13,1),(61,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,7],[3,61],[2,2,5,7,17],[30941],[2,31],[3,13,97],[2,2,31,1861],[5,131,21491]]
    (sigma_cert 3 2 169 pr3 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr31, pr61, pr97, pr131, pr1861, pr21491, pr30941, trivial⟩
    ⟨failed273, failed1209, failed2379, trivial⟩ (by decide +kernel)
private theorem mul41 : ∀ p : ℕ, p.Prime → Odd p → Odd 41 → ¬ p ∣ 41 →
    sigma 1 (sigma 1 ((p*41)^2)) ≠ 2*(p*41)*sigma 1 (p*41) :=
  check_cofactor 41 1723 [2,3,5,29,353,431,1723,6101,990151,1445413861] [17671]
    [(1723,1)] [[2,2,431],[3,990151],[2,2,2,5,29,29,353,431],[6101,1445413861]]
    (sigma_cert 41 2 1 pr41 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr29, pr353, pr431, pr1723, pr6101, pr990151, pr1445413861, trivial⟩
    ⟨failed17671, trivial⟩ (by decide +kernel)
private theorem mul43 : ∀ p : ℕ, p.Prime → Odd p → Odd 43 → ¬ p ∣ 43 →
    sigma 1 (sigma 1 ((p*43)^2)) ≠ 2*(p*43)*sigma 1 (p*43) :=
  check_cofactor 43 1893 [2,3,5,11,13,41,79,307,433,631,1511,46601,199081] [559,3397]
    [(3,1),(631,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2,79],[3,307,433],[2,2,2,2,79,199081],[5,11,41,1511,46601]]
    (sigma_cert 43 2 1 pr43 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr41, pr79, pr307, pr433, pr631, pr1511, pr46601, pr199081, trivial⟩
    ⟨failed559, failed3397, trivial⟩ (by decide +kernel)
private theorem mul45 : ∀ p : ℕ, p.Prime → Odd p → Odd 45 → ¬ p ∣ 45 →
    sigma 1 (sigma 1 ((p*45)^2)) ≠ 2*(p*45)*sigma 1 (p*45) :=
  check_cofactor 45 3751 [2,3,5,7,11,13,19,31,37,43,61,331,3221,7321,17351,45319] [315,855]
    [(11,2),(31,1)] [[7,19],[2,2,2,3,61],[5,3221],[2,2,3,3,7,19,37],[43,45319],[2,2,2,2,3,61,7321],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351]]
    (sigma_cert 3 4 25 pr3 (by decide +kernel) (sigma_cert 5 2 1 pr5 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr31, pr37, pr43, pr61, pr331, pr3221, pr7321, pr17351, pr45319, trivial⟩
    ⟨failed315, failed855, trivial⟩ (by decide +kernel)
private theorem mul47 : ∀ p : ℕ, p.Prime → Odd p → Odd 47 → ¬ p ∣ 47 →
    sigma 1 (sigma 1 ((p*47)^2)) ≠ 2*(p*47)*sigma 1 (p*47) :=
  check_cofactor 47 2257 [2,3,5,7,11,13,19,31,37,41,61,67,97,131,137,1861,4271,21491] [611,893,1457]
    [(37,1),(61,1)] [[2,19],[3,7,67],[2,2,5,19,137],[11,41,4271],[2,31],[3,13,97],[2,2,31,1861],[5,131,21491]]
    (sigma_cert 47 2 1 pr47 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr31, pr37, pr41, pr61, pr67, pr97, pr131, pr137, pr1861, pr4271, pr21491, trivial⟩
    ⟨failed611, failed893, failed1457, trivial⟩ (by decide +kernel)
private theorem mul49 : ∀ p : ℕ, p.Prime → Odd p → Odd 49 → ¬ p ∣ 49 →
    sigma 1 (sigma 1 ((p*49)^2)) ≠ 2*(p*49)*sigma 1 (p*49) :=
  check_cofactor 49 2801 [2,3,5,17,29,37,43,73,109,467,2801,4933,1956611,6294091] [147,22883]
    [(2801,1)] [[2,3,467],[37,43,4933],[2,2,3,17,29,73,109,467],[5,1956611,6294091]]
    (sigma_cert 7 4 1 pr7 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr17, pr29, pr37, pr43, pr73, pr109, pr467, pr2801, pr4933, pr1956611, pr6294091, trivial⟩
    ⟨failed147, failed22883, trivial⟩ (by decide +kernel)
private theorem mul51 : ∀ p : ℕ, p.Prime → Odd p → Odd 51 → ¬ p ∣ 51 →
    sigma 1 (sigma 1 ((p*51)^2)) ≠ 2*(p*51)*sigma 1 (p*51) :=
  check_cofactor 51 3991 [2,3,5,7,11,13,17,29,43,61,307,733,1051,1621,5231,30941] [357,561,3111]
    [(13,1),(307,1)] [[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,7,11],[3,43,733],[2,2,2,5,5,5,7,11,13,29],[1051,1621,5231]]
    (sigma_cert 3 2 289 pr3 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr29, pr43, pr61, pr307, pr733, pr1051, pr1621, pr5231, pr30941, trivial⟩
    ⟨failed357, failed561, failed3111, trivial⟩ (by decide +kernel)
private theorem mul53 : ∀ p : ℕ, p.Prime → Odd p → Odd 53 → ¬ p ∣ 53 →
    sigma 1 (sigma 1 ((p*53)^2)) ≠ 2*(p*53)*sigma 1 (p*53) :=
  check_cofactor 53 2863 [2,3,5,7,19,41,71,409,2801,8971,44041,55897,83641] [265,2173]
    [(7,1),(409,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,5,41],[3,55897],[2,2,5,41,83641],[71,8971,44041]]
    (sigma_cert 53 2 1 pr53 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr19, pr41, pr71, pr409, pr2801, pr8971, pr44041, pr55897, pr83641, trivial⟩
    ⟨failed265, failed2173, trivial⟩ (by decide +kernel)
private theorem mul55 : ∀ p : ℕ, p.Prime → Odd p → Odd 55 → ¬ p ∣ 55 →
    sigma 1 (sigma 1 ((p*55)^2)) ≠ 2*(p*55)*sigma 1 (p*55) :=
  check_cofactor 55 4123 [2,3,5,7,11,13,19,31,37,127,151,181,331,911,2801,17351] []
    [(7,1),(19,1),(31,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351]]
    (sigma_cert 5 2 121 pr5 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr31, pr37, pr127, pr151, pr181, pr331, pr911, pr2801, pr17351, trivial⟩
    trivial (by decide +kernel)
private theorem mul57 : ∀ p : ℕ, p.Prime → Odd p → Odd 57 → ¬ p ∣ 57 →
    sigma 1 (sigma 1 ((p*57)^2)) ≠ 2*(p*57)*sigma 1 (p*57) :=
  check_cofactor 57 4953 [2,3,5,7,11,13,17,61,127,1613,5419,30941,262209281] [399,741,3477]
    [(3,1),(13,1),(127,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,2,2,2,2,2],[3,5419],[2,2,2,2,2,2,2,2,5,1613],[262209281]]
    (sigma_cert 3 2 361 pr3 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr61, pr127, pr1613, pr5419, pr30941, pr262209281, trivial⟩
    ⟨failed399, failed741, failed3477, trivial⟩ (by decide +kernel)
private theorem mul59 : ∀ p : ℕ, p.Prime → Odd p → Odd 59 → ¬ p ∣ 59 →
    sigma 1 (sigma 1 ((p*59)^2)) ≠ 2*(p*59)*sigma 1 (p*59) :=
  check_cofactor 59 3541 [2,3,5,7,11,13,19,23,37,277,313,1741,3541,427001,73659281] [413,649,1357]
    [(3541,1)] [[2,7,11,23],[3,19,19,37,313],[2,2,7,11,13,23,277,1741],[5,427001,73659281]]
    (sigma_cert 59 2 1 pr59 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr23, pr37, pr277, pr313, pr1741, pr3541, pr427001, pr73659281, trivial⟩
    ⟨failed413, failed649, failed1357, trivial⟩ (by decide +kernel)
private theorem mul61 : ∀ p : ℕ, p.Prime → Odd p → Odd 61 → ¬ p ∣ 61 →
    sigma 1 (sigma 1 ((p*61)^2)) ≠ 2*(p*61)*sigma 1 (p*61) :=
  check_cofactor 61 3783 [2,3,5,7,11,13,17,31,61,97,941,3169,30941,262321] [183,427,793]
    [(3,1),(13,1),(97,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,7],[3,61],[2,2,5,7,17],[30941],[2,7,7],[3,3169],[2,2,5,7,7,941],[11,31,262321]]
    (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr31, pr61, pr97, pr941, pr3169, pr30941, pr262321, trivial⟩
    ⟨failed183, failed427, failed793, trivial⟩ (by decide +kernel)
private theorem mul63 : ∀ p : ℕ, p.Prime → Odd p → Odd 63 → ¬ p ∣ 63 →
    sigma 1 (sigma 1 ((p*63)^2)) ≠ 2*(p*63)*sigma 1 (p*63) :=
  check_cofactor 63 6897 [2,3,5,7,11,13,19,37,43,61,127,151,181,911,3221,7321,45319] [315,819,1197]
    [(3,1),(11,2),(19,1)] [[2,2],[13],[2,2,2,5],[11,11],[7,19],[2,2,2,3,61],[5,3221],[2,2,3,3,7,19,37],[43,45319],[2,2,2,2,3,61,7321],[2,2,5],[3,127],[2,2,2,5,181],[151,911]]
    (sigma_cert 3 4 49 pr3 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr37, pr43, pr61, pr127, pr151, pr181, pr911, pr3221, pr7321, pr45319, trivial⟩
    ⟨failed315, failed819, failed1197, trivial⟩ (by decide +kernel)
private theorem mul65 : ∀ p : ℕ, p.Prime → Odd p → Odd 65 → ¬ p ∣ 65 →
    sigma 1 (sigma 1 ((p*65)^2)) ≠ 2*(p*65)*sigma 1 (p*65) :=
  check_cofactor 65 5673 [2,3,5,11,13,31,37,61,97,131,331,1861,17351,21491] [2015]
    [(3,1),(31,1),(61,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351],[2,31],[3,13,97],[2,2,31,1861],[5,131,21491]]
    (sigma_cert 5 2 169 pr5 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr11, pr13, pr31, pr37, pr61, pr97, pr131, pr331, pr1861, pr17351, pr21491, trivial⟩
    ⟨failed2015, trivial⟩ (by decide +kernel)
private theorem mul67 : ∀ p : ℕ, p.Prime → Odd p → Odd 67 → ¬ p ∣ 67 →
    sigma 1 (sigma 1 ((p*67)^2)) ≠ 2*(p*67)*sigma 1 (p*67) :=
  check_cofactor 67 4557 [2,3,5,7,11,13,19,29,31,37,43,331,1201,2801,4733,17351] [201,871,1273]
    [(3,1),(7,2),(31,1)] [[2,2],[13],[2,2,2,5],[11,11],[3,19],[2,2,2,2,5,5],[2801],[2,2,2,3,19,43],[29,4733],[2,2,2,2,2,5,5,1201],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351]]
    (sigma_cert 67 2 1 pr67 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr29, pr31, pr37, pr43, pr331, pr1201, pr2801, pr4733, pr17351, trivial⟩
    ⟨failed201, failed871, failed1273, trivial⟩ (by decide +kernel)
private theorem mul69 : ∀ p : ℕ, p.Prime → Odd p → Odd 69 → ¬ p ∣ 69 →
    sigma 1 (sigma 1 ((p*69)^2)) ≠ 2*(p*69)*sigma 1 (p*69) :=
  check_cofactor 69 7189 [2,3,5,7,13,17,19,43,61,79,2801,3121,30941,39449441] [345,483,4209]
    [(7,1),(13,1),(79,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,2,2,5],[3,7,7,43],[2,2,2,2,2,5,3121],[39449441]]
    (sigma_cert 3 2 529 pr3 (by decide +kernel) (sigma_cert 23 2 1 pr23 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr19, pr43, pr61, pr79, pr2801, pr3121, pr30941, pr39449441, trivial⟩
    ⟨failed345, failed483, failed4209, trivial⟩ (by decide +kernel)
private theorem mul71 : ∀ p : ℕ, p.Prime → Odd p → Odd 71 → ¬ p ∣ 71 →
    sigma 1 (sigma 1 ((p*71)^2)) ≠ 2*(p*71)*sigma 1 (p*71) :=
  check_cofactor 71 5113 [2,3,5,11,17,61,2521,2557,4751,5113,8715961,13080080081] [181547]
    [(5113,1)] [[2,2557],[3,8715961],[2,2,5,17,61,2521,2557],[11,4751,13080080081]]
    (sigma_cert 71 2 1 pr71 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr17, pr61, pr2521, pr2557, pr4751, pr5113, pr8715961, pr13080080081, trivial⟩
    ⟨failed181547, trivial⟩ (by decide +kernel)
private theorem mul73 : ∀ p : ℕ, p.Prime → Odd p → Odd 73 → ¬ p ∣ 73 →
    sigma 1 (sigma 1 ((p*73)^2)) ≠ 2*(p*73)*sigma 1 (p*73) :=
  check_cofactor 73 5403 [2,3,5,7,11,13,17,53,101,269,1801,6029,154543,20845133501] [949,1241,3869]
    [(3,1),(1801,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,17,53],[3,7,154543],[2,2,17,53,269,6029],[5,101,20845133501]]
    (sigma_cert 73 2 1 pr73 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr53, pr101, pr269, pr1801, pr6029, pr154543, pr20845133501, trivial⟩
    ⟨failed949, failed1241, failed3869, trivial⟩ (by decide +kernel)
private theorem mul75 : ∀ p : ℕ, p.Prime → Odd p → Odd 75 → ¬ p ∣ 75 →
    sigma 1 (sigma 1 ((p*75)^2)) ≠ 2*(p*75)*sigma 1 (p*75) :=
  check_cofactor 75 10153 [2,3,5,7,11,13,17,19,61,71,211,2221,2521,3221,5113,30941] [525,4575]
    [(11,1),(13,1),(71,1)] [[2,2,3],[7,19],[2,2,2,3,61],[5,3221],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,2,3,3],[5113],[2,2,2,2,3,3,2521],[5,11,211,2221]]
    (sigma_cert 3 2 625 pr3 (by decide +kernel) (sigma_cert 5 4 1 pr5 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr61, pr71, pr211, pr2221, pr2521, pr3221, pr5113, pr30941, trivial⟩
    ⟨failed525, failed4575, trivial⟩ (by decide +kernel)
private theorem mul77 : ∀ p : ℕ, p.Prime → Odd p → Odd 77 → ¬ p ∣ 77 →
    sigma 1 (sigma 1 ((p*77)^2)) ≠ 2*(p*77)*sigma 1 (p*77) :=
  check_cofactor 77 7581 [2,3,5,7,11,13,17,19,127,151,181,701,911,2801,3833,70841] [231,1001,9779]
    [(3,1),(7,1),(19,2)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[3,127],[2,2,2,5,181],[151,911],[2,2,3,5,7,7,7,127],[701,70841],[2,2,2,2,5,17,181,3833]]
    (sigma_cert 7 2 121 pr7 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr127, pr151, pr181, pr701, pr911, pr2801, pr3833, pr70841, trivial⟩
    ⟨failed231, failed1001, failed9779, trivial⟩ (by decide +kernel)
private theorem mul79 : ∀ p : ℕ, p.Prime → Odd p → Odd 79 → ¬ p ∣ 79 →
    sigma 1 (sigma 1 ((p*79)^2)) ≠ 2*(p*79)*sigma 1 (p*79) :=
  check_cofactor 79 6321 [2,3,5,7,11,13,19,29,37,43,631,1201,2801,4733,3500201] [237,869,1027,1501]
    [(3,1),(7,2),(43,1)] [[2,2],[13],[2,2,2,5],[11,11],[3,19],[2,2,2,2,5,5],[2801],[2,2,2,3,19,43],[29,4733],[2,2,2,2,2,5,5,1201],[2,2,11],[3,631],[2,2,2,5,5,11,37],[3500201]]
    (sigma_cert 79 2 1 pr79 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr29, pr37, pr43, pr631, pr1201, pr2801, pr4733, pr3500201, trivial⟩
    ⟨failed237, failed869, failed1027, failed1501, trivial⟩ (by decide +kernel)
private theorem mul81 : ∀ p : ℕ, p.Prime → Odd p → Odd 81 → ¬ p ∣ 81 →
    sigma 1 (sigma 1 ((p*81)^2)) ≠ 2*(p*81)*sigma 1 (p*81) :=
  check_cofactor 81 9841 [2,3,5,7,11,13,17,61,73,157,191,379,757,2521,14713,30941,62081] [567,4941,30699]
    [(13,1),(757,1)] [[2,7],[3,61],[2,2,5,7,17],[30941],[2,379],[3,13,14713],[2,2,5,5,73,157,379],[11,191,2521,62081]]
    (sigma_cert 3 8 1 pr3 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr61, pr73, pr157, pr191, pr379, pr757, pr2521, pr14713, pr30941, pr62081, trivial⟩
    ⟨failed567, failed4941, failed30699, trivial⟩ (by decide +kernel)
private theorem mul83 : ∀ p : ℕ, p.Prime → Odd p → Odd 83 → ¬ p ∣ 83 →
    sigma 1 (sigma 1 ((p*83)^2)) ≠ 2*(p*83)*sigma 1 (p*83) :=
  check_cofactor 83 6973 [2,3,5,11,13,19,23,127,151,181,281,367,911,3463,13469,5885051] [415,1909]
    [(19,1),(367,1)] [[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,2,2,23],[3,13,3463],[2,2,2,2,2,5,23,13469],[11,281,5885051]]
    (sigma_cert 83 2 1 pr83 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr19, pr23, pr127, pr151, pr181, pr281, pr367, pr911, pr3463, pr13469, pr5885051, trivial⟩
    ⟨failed415, failed1909, trivial⟩ (by decide +kernel)
private theorem mul85 : ∀ p : ℕ, p.Prime → Odd p → Odd 85 → ¬ p ∣ 85 →
    sigma 1 (sigma 1 ((p*85)^2)) ≠ 2*(p*85)*sigma 1 (p*85) :=
  check_cofactor 85 9517 [2,3,5,7,11,13,29,31,37,43,307,331,733,1051,1621,5231,17351] [595,935]
    [(31,1),(307,1)] [[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351],[2,2,7,11],[3,43,733],[2,2,2,5,5,5,7,11,13,29],[1051,1621,5231]]
    (sigma_cert 5 2 289 pr5 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr29, pr31, pr37, pr43, pr307, pr331, pr733, pr1051, pr1621, pr5231, pr17351, trivial⟩
    ⟨failed595, failed935, trivial⟩ (by decide +kernel)
private theorem mul87 : ∀ p : ℕ, p.Prime → Odd p → Odd 87 → ¬ p ∣ 87 →
    sigma 1 (sigma 1 ((p*87)^2)) ≠ 2*(p*87)*sigma 1 (p*87) :=
  check_cofactor 87 11323 [2,3,5,7,13,17,31,61,67,157,449,761,14281,26881,30941,5229043] [1479,5307]
    [(13,2),(67,1)] [[3,61],[2,2,5,7,17],[30941],[2,3,7,61,157],[5229043],[2,2,2,5,7,17,14281],[2,2,17],[3,7,7,31],[2,2,2,5,17,449],[761,26881]]
    (sigma_cert 3 2 841 pr3 (by decide +kernel) (sigma_cert 29 2 1 pr29 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr31, pr61, pr67, pr157, pr449, pr761, pr14281, pr26881, pr30941, pr5229043, trivial⟩
    ⟨failed1479, failed5307, trivial⟩ (by decide +kernel)
private theorem mul89 : ∀ p : ℕ, p.Prime → Odd p → Odd 89 → ¬ p ∣ 89 →
    sigma 1 (sigma 1 ((p*89)^2)) ≠ 2*(p*89)*sigma 1 (p*89) :=
  check_cofactor 89 8011 [2,3,5,11,13,17,41,61,151,233,2003,3121,8011,8101,63541,1645747] [178267]
    [(8011,1)] [[2,2,2003],[3,13,1645747],[2,2,2,17,233,2003,8101],[5,11,41,61,151,3121,63541]]
    (sigma_cert 89 2 1 pr89 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr17, pr41, pr61, pr151, pr233, pr2003, pr3121, pr8011, pr8101, pr63541, pr1645747, trivial⟩
    ⟨failed178267, trivial⟩ (by decide +kernel)
private theorem mul91 : ∀ p : ℕ, p.Prime → Odd p → Odd 91 → ¬ p ∣ 91 →
    sigma 1 (sigma 1 ((p*91)^2)) ≠ 2*(p*91)*sigma 1 (p*91) :=
  check_cofactor 91 10431 [2,3,5,7,11,13,19,31,41,61,97,127,131,151,181,911,1093,1861,21491] [455,2821]
    [(3,2),(19,1),(61,1)] [[13],[2,2,2,5],[11,11],[2,2,7,13],[1093],[2,2,2,2,5,41],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,31],[3,13,97],[2,2,31,1861],[5,131,21491]]
    (sigma_cert 7 2 169 pr7 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr31, pr41, pr61, pr97, pr127, pr131, pr151, pr181, pr911, pr1093, pr1861, pr21491, trivial⟩
    ⟨failed455, failed2821, trivial⟩ (by decide +kernel)
private theorem mul93 : ∀ p : ℕ, p.Prime → Odd p → Odd 93 → ¬ p ∣ 93 →
    sigma 1 (sigma 1 ((p*93)^2)) ≠ 2*(p*93)*sigma 1 (p*93) :=
  check_cofactor 93 12909 [2,3,5,7,11,13,17,29,61,83,331,1889,5233,30941,37861,63601] [651,1209,5673,7719]
    [(3,1),(13,1),(331,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,83],[3,7,5233],[2,2,2,29,83,1889],[5,37861,63601]]
    (sigma_cert 3 2 961 pr3 (by decide +kernel) (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr29, pr61, pr83, pr331, pr1889, pr5233, pr30941, pr37861, pr63601, trivial⟩
    ⟨failed651, failed1209, failed5673, failed7719, trivial⟩ (by decide +kernel)
private theorem mul95 : ∀ p : ℕ, p.Prime → Odd p → Odd 95 → ¬ p ∣ 95 →
    sigma 1 (sigma 1 ((p*95)^2)) ≠ 2*(p*95)*sigma 1 (p*95) :=
  check_cofactor 95 11811 [2,3,5,11,13,31,37,127,331,1613,5419,17351,262209281] [1235]
    [(3,1),(31,1),(127,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351],[2,2,2,2,2,2,2],[3,5419],[2,2,2,2,2,2,2,2,5,1613],[262209281]]
    (sigma_cert 5 2 361 pr5 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr11, pr13, pr31, pr37, pr127, pr331, pr1613, pr5419, pr17351, pr262209281, trivial⟩
    ⟨failed1235, trivial⟩ (by decide +kernel)
private theorem mul97 : ∀ p : ℕ, p.Prime → Odd p → Odd 97 → ¬ p ∣ 97 →
    sigma 1 (sigma 1 ((p*97)^2)) ≠ 2*(p*97)*sigma 1 (p*97) :=
  check_cofactor 97 9507 [2,3,5,11,13,61,193,317,3169,26017,3348577,1653850268201] [485,1261,30749]
    [(3,1),(3169,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,5,317],[3,3348577],[2,2,5,193,317,26017],[61,1653850268201]]
    (sigma_cert 97 2 1 pr97 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr61, pr193, pr317, pr3169, pr26017, pr3348577, pr1653850268201, trivial⟩
    ⟨failed485, failed1261, failed30749, trivial⟩ (by decide +kernel)
private theorem mul99 : ∀ p : ℕ, p.Prime → Odd p → Odd 99 → ¬ p ∣ 99 →
    sigma 1 (sigma 1 ((p*99)^2)) ≠ 2*(p*99)*sigma 1 (p*99) :=
  check_cofactor 99 16093 [2,3,5,7,11,19,37,43,61,127,151,181,911,2801,3221,7321,45319] [495,693,1881]
    [(7,1),(11,2),(19,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[7,19],[2,2,2,3,61],[5,3221],[2,2,3,3,7,19,37],[43,45319],[2,2,2,2,3,61,7321],[2,2,5],[3,127],[2,2,2,5,181],[151,911]]
    (sigma_cert 3 4 121 pr3 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr19, pr37, pr43, pr61, pr127, pr151, pr181, pr911, pr2801, pr3221, pr7321, pr45319, trivial⟩
    ⟨failed495, failed693, failed1881, trivial⟩ (by decide +kernel)
private theorem mul101 : ∀ p : ℕ, p.Prime → Odd p → Odd 101 → ¬ p ∣ 101 →
    sigma 1 (sigma 1 ((p*101)^2)) ≠ 2*(p*101)*sigma 1 (p*101) :=
  check_cofactor 101 10303 [2,3,5,7,23,2081,5101,5827,6073,10303,30241,372649725281] [707,2323]
    [(10303,1)] [[2,2,2,2,2,2,7,23],[3,5827,6073],[2,2,2,2,2,2,2,5,7,23,2081,5101],[30241,372649725281]]
    (sigma_cert 101 2 1 pr101 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr23, pr2081, pr5101, pr5827, pr6073, pr10303, pr30241, pr372649725281, trivial⟩
    ⟨failed707, failed2323, trivial⟩ (by decide +kernel)
private theorem mul103 : ∀ p : ℕ, p.Prime → Odd p → Odd 103 → ¬ p ∣ 103 →
    sigma 1 (sigma 1 ((p*103)^2)) ≠ 2*(p*103)*sigma 1 (p*103) :=
  check_cofactor 103 10713 [2,3,5,11,13,19,47,101,139,181,3571,6376021,322099207841] [1339,1957,4841]
    [(3,1),(3571,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,19,47],[3,13,13,139,181],[2,2,2,19,47,6376021],[5,101,322099207841]]
    (sigma_cert 103 2 1 pr103 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr19, pr47, pr101, pr139, pr181, pr3571, pr6376021, pr322099207841, trivial⟩
    ⟨failed1339, failed1957, failed4841, trivial⟩ (by decide +kernel)
private theorem mul105 : ∀ p : ℕ, p.Prime → Odd p → Odd 105 → ¬ p ∣ 105 →
    sigma 1 (sigma 1 ((p*105)^2)) ≠ 2*(p*105)*sigma 1 (p*105) :=
  check_cofactor 105 22971 [2,3,5,7,11,13,17,19,31,37,61,127,151,181,331,911,17351,30941] [1365,6405]
    [(3,1),(13,1),(19,1),(31,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351]]
    (sigma_cert 3 2 1225 pr3 (by decide +kernel) (sigma_cert 5 2 49 pr5 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit)))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr31, pr37, pr61, pr127, pr151, pr181, pr331, pr911, pr17351, pr30941, trivial⟩
    ⟨failed1365, failed6405, trivial⟩ (by decide +kernel)
private theorem mul107 : ∀ p : ℕ, p.Prime → Odd p → Odd 107 → ¬ p ∣ 107 →
    sigma 1 (sigma 1 ((p*107)^2)) ≠ 2*(p*107)*sigma 1 (p*107) :=
  check_cofactor 107 11557 [2,3,5,7,13,17,19,61,127,1613,2801,5419,30941,262209281] [321,749,6527]
    [(7,1),(13,1),(127,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,2,2,2,2,2],[3,5419],[2,2,2,2,2,2,2,2,5,1613],[262209281]]
    (sigma_cert 107 2 1 pr107 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr19, pr61, pr127, pr1613, pr2801, pr5419, pr30941, pr262209281, trivial⟩
    ⟨failed321, failed749, failed6527, trivial⟩ (by decide +kernel)
private theorem mul109 : ∀ p : ℕ, p.Prime → Odd p → Odd 109 → ¬ p ∣ 109 →
    sigma 1 (sigma 1 ((p*109)^2)) ≠ 2*(p*109)*sigma 1 (p*109) :=
  check_cofactor 109 11991 [2,3,5,7,11,13,19,103,151,571,1831,2801,163021,11631811] [1199,1417]
    [(3,1),(7,1),(571,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,11,13],[3,7,103,151],[2,2,2,11,13,163021],[5,1831,11631811]]
    (sigma_cert 109 2 1 pr109 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr103, pr151, pr571, pr1831, pr2801, pr163021, pr11631811, trivial⟩
    ⟨failed1199, failed1417, trivial⟩ (by decide +kernel)
private theorem mul111 : ∀ p : ℕ, p.Prime → Odd p → Odd 111 → ¬ p ∣ 111 →
    sigma 1 (sigma 1 ((p*111)^2)) ≠ 2*(p*111)*sigma 1 (p*111) :=
  check_cofactor 111 18291 [2,3,5,7,11,13,17,19,31,61,67,449,761,2801,26881,30941] [777,1443,1887,6771]
    [(3,1),(7,1),(13,1),(67,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,17],[3,7,7,31],[2,2,2,5,17,449],[761,26881]]
    (sigma_cert 3 2 1369 pr3 (by decide +kernel) (sigma_cert 37 2 1 pr37 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr31, pr61, pr67, pr449, pr761, pr2801, pr26881, pr30941, trivial⟩
    ⟨failed777, failed1443, failed1887, failed6771, trivial⟩ (by decide +kernel)
private theorem mul113 : ∀ p : ℕ, p.Prime → Odd p → Odd 113 → ¬ p ∣ 113 →
    sigma 1 (sigma 1 ((p*113)^2)) ≠ 2*(p*113)*sigma 1 (p*113) :=
  check_cofactor 113 12883 [2,3,5,7,13,17,31,61,277,991,30941,491041,193091463181] [339,791,3503,6893]
    [(13,1),(991,1)] [[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,2,2,2,31],[3,7,13,13,277],[2,2,2,2,2,2,31,491041],[5,193091463181]]
    (sigma_cert 113 2 1 pr113 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr31, pr61, pr277, pr991, pr30941, pr491041, pr193091463181, trivial⟩
    ⟨failed339, failed791, failed3503, failed6893, trivial⟩ (by decide +kernel)
private theorem mul115 : ∀ p : ℕ, p.Prime → Odd p → Odd 115 → ¬ p ∣ 115 →
    sigma 1 (sigma 1 ((p*115)^2)) ≠ 2*(p*115)*sigma 1 (p*115) :=
  check_cofactor 115 17143 [2,3,5,7,11,13,19,31,37,43,79,331,2801,3121,17351,39449441] []
    [(7,1),(31,1),(79,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351],[2,2,2,2,5],[3,7,7,43],[2,2,2,2,2,5,3121],[39449441]]
    (sigma_cert 5 2 529 pr5 (by decide +kernel) (sigma_cert 23 2 1 pr23 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr31, pr37, pr43, pr79, pr331, pr2801, pr3121, pr17351, pr39449441, trivial⟩
    trivial (by decide +kernel)
private theorem mul117 : ∀ p : ℕ, p.Prime → Odd p → Odd 117 → ¬ p ∣ 117 →
    sigma 1 (sigma 1 ((p*117)^2)) ≠ 2*(p*117)*sigma 1 (p*117) :=
  check_cofactor 117 22143 [2,3,5,7,11,13,19,31,37,43,61,97,131,1861,3221,7321,21491,45319] [819,2223,3627]
    [(3,1),(11,2),(61,1)] [[2,2],[13],[2,2,2,5],[11,11],[7,19],[2,2,2,3,61],[5,3221],[2,2,3,3,7,19,37],[43,45319],[2,2,2,2,3,61,7321],[2,31],[3,13,97],[2,2,31,1861],[5,131,21491]]
    (sigma_cert 3 4 169 pr3 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr31, pr37, pr43, pr61, pr97, pr131, pr1861, pr3221, pr7321, pr21491, pr45319, trivial⟩
    ⟨failed819, failed2223, failed3627, trivial⟩ (by decide +kernel)
private theorem mul119 : ∀ p : ℕ, p.Prime → Odd p → Odd 119 → ¬ p ∣ 119 →
    sigma 1 (sigma 1 ((p*119)^2)) ≠ 2*(p*119)*sigma 1 (p*119) :=
  check_cofactor 119 17499 [2,3,5,7,11,13,19,29,43,127,151,181,307,733,911,1051,1621,5231] [595,1309,1547]
    [(3,1),(19,1),(307,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,7,11],[3,43,733],[2,2,2,5,5,5,7,11,13,29],[1051,1621,5231]]
    (sigma_cert 7 2 289 pr7 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr29, pr43, pr127, pr151, pr181, pr307, pr733, pr911, pr1051, pr1621, pr5231, trivial⟩
    ⟨failed595, failed1309, failed1547, trivial⟩ (by decide +kernel)
private theorem mul121 : ∀ p : ℕ, p.Prime → Odd p → Odd 121 → ¬ p ∣ 121 →
    sigma 1 (sigma 1 ((p*121)^2)) ≠ 2*(p*121)*sigma 1 (p*121) :=
  check_cofactor 121 16105 [2,3,5,11,13,31,71,179,857,3221,6053,10378063,1957650063931] [363,21659]
    [(5,1),(3221,1)] [[2,3],[31],[2,2,3,13],[11,71],[2,3,3,179],[10378063],[2,2,3,3,179,857,6053],[5,11,1957650063931]]
    (sigma_cert 11 4 1 pr11 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr31, pr71, pr179, pr857, pr3221, pr6053, pr10378063, pr1957650063931, trivial⟩
    ⟨failed363, failed21659, trivial⟩ (by decide +kernel)
private theorem mul123 : ∀ p : ℕ, p.Prime → Odd p → Odd 123 → ¬ p ∣ 123 →
    sigma 1 (sigma 1 ((p*123)^2)) ≠ 2*(p*123)*sigma 1 (p*123) :=
  check_cofactor 123 22399 [2,3,5,7,13,17,29,61,353,431,1723,6101,30941,990151,1445413861] [861,7503,53013]
    [(13,1),(1723,1)] [[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,431],[3,990151],[2,2,2,5,29,29,353,431],[6101,1445413861]]
    (sigma_cert 3 2 1681 pr3 (by decide +kernel) (sigma_cert 41 2 1 pr41 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr29, pr61, pr353, pr431, pr1723, pr6101, pr30941, pr990151, pr1445413861, trivial⟩
    ⟨failed861, failed7503, failed53013, trivial⟩ (by decide +kernel)
private theorem mul125 : ∀ p : ℕ, p.Prime → Odd p → Odd 125 → ¬ p ∣ 125 →
    sigma 1 (sigma 1 ((p*125)^2)) ≠ 2*(p*125)*sigma 1 (p*125) :=
  check_cofactor 125 19531 [2,3,5,13,19,61,191,257,19531,240517,4760281,32009891,127159831] [2375,32125]
    [(19531,1)] [[2,2,19,257],[3,127159831],[2,2,2,13,19,61,257,240517],[5,191,4760281,32009891]]
    (sigma_cert 5 6 1 pr5 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr13, pr19, pr61, pr191, pr257, pr19531, pr240517, pr4760281, pr32009891, pr127159831, trivial⟩
    ⟨failed2375, failed32125, trivial⟩ (by decide +kernel)
private theorem mul127 : ∀ p : ℕ, p.Prime → Odd p → Odd 127 → ¬ p ∣ 127 →
    sigma 1 (sigma 1 ((p*127)^2)) ≠ 2*(p*127)*sigma 1 (p*127) :=
  check_cofactor 127 16257 [2,3,5,11,13,17,31,271,313,1009,1031,5419,863693,836561914831] [635,1651,34417]
    [(3,1),(5419,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,5,271],[3,31,313,1009],[2,2,2,5,17,271,863693],[1031,836561914831]]
    (sigma_cert 127 2 1 pr127 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr13, pr17, pr31, pr271, pr313, pr1009, pr1031, pr5419, pr863693, pr836561914831, trivial⟩
    ⟨failed635, failed1651, failed34417, trivial⟩ (by decide +kernel)
private theorem mul129 : ∀ p : ℕ, p.Prime → Odd p → Odd 129 → ¬ p ∣ 129 →
    sigma 1 (sigma 1 ((p*129)^2)) ≠ 2*(p*129)*sigma 1 (p*129) :=
  check_cofactor 129 24609 [2,3,5,7,11,13,17,41,61,79,307,433,631,1511,30941,46601,199081] [903,1677,7869,10191]
    [(3,1),(13,1),(631,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,2,79],[3,307,433],[2,2,2,2,79,199081],[5,11,41,1511,46601]]
    (sigma_cert 3 2 1849 pr3 (by decide +kernel) (sigma_cert 43 2 1 pr43 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr41, pr61, pr79, pr307, pr433, pr631, pr1511, pr30941, pr46601, pr199081, trivial⟩
    ⟨failed903, failed1677, failed7869, failed10191, trivial⟩ (by decide +kernel)
private theorem mul131 : ∀ p : ℕ, p.Prime → Odd p → Odd 131 → ¬ p ∣ 131 →
    sigma 1 (sigma 1 ((p*131)^2)) ≠ 2*(p*131)*sigma 1 (p*131) :=
  check_cofactor 131 17293 [2,3,5,13,17,41,8581,8647,17293,384481,7668337,232611722621] [1132757]
    [(17293,1)] [[2,8647],[3,13,7668337],[2,2,5,5,17,41,8581,8647],[384481,232611722621]]
    (sigma_cert 131 2 1 pr131 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr13, pr17, pr41, pr8581, pr8647, pr17293, pr384481, pr7668337, pr232611722621, trivial⟩
    ⟨failed1132757, trivial⟩ (by decide +kernel)
private theorem mul133 : ∀ p : ℕ, p.Prime → Odd p → Odd 133 → ¬ p ∣ 133 →
    sigma 1 (sigma 1 ((p*133)^2)) ≠ 2*(p*133)*sigma 1 (p*133) :=
  check_cofactor 133 21717 [2,3,5,7,11,13,19,41,127,151,181,911,1093,1613,5419,262209281] [665,1729]
    [(3,2),(19,1),(127,1)] [[13],[2,2,2,5],[11,11],[2,2,7,13],[1093],[2,2,2,2,5,41],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,2,2,2,2,2],[3,5419],[2,2,2,2,2,2,2,2,5,1613],[262209281]]
    (sigma_cert 7 2 361 pr7 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr41, pr127, pr151, pr181, pr911, pr1093, pr1613, pr5419, pr262209281, trivial⟩
    ⟨failed665, failed1729, trivial⟩ (by decide +kernel)
private theorem mul135 : ∀ p : ℕ, p.Prime → Odd p → Odd 135 → ¬ p ∣ 135 →
    sigma 1 (sigma 1 ((p*135)^2)) ≠ 2*(p*135)*sigma 1 (p*135) :=
  check_cofactor 135 33883 [2,3,5,11,13,31,37,331,547,1093,17351,23893,398581,4189129561] [73845]
    [(31,1),(1093,1)] [[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351],[2,547],[3,398581],[2,2,5,5,547,23893],[11,31,4189129561]]
    (sigma_cert 3 6 25 pr3 (by decide +kernel) (sigma_cert 5 2 1 pr5 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr11, pr13, pr31, pr37, pr331, pr547, pr1093, pr17351, pr23893, pr398581, pr4189129561, trivial⟩
    ⟨failed73845, trivial⟩ (by decide +kernel)
private theorem mul137 : ∀ p : ℕ, p.Prime → Odd p → Odd 137 → ¬ p ∣ 137 →
    sigma 1 (sigma 1 ((p*137)^2)) ≠ 2*(p*137)*sigma 1 (p*137) :=
  check_cofactor 137 18907 [2,3,5,7,11,13,19,37,41,67,73,137,1801,2801,4271,28792661] [2603,5069]
    [(7,1),(37,1),(73,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,19],[3,7,67],[2,2,5,19,137],[11,41,4271],[2,37],[3,1801],[2,2,5,13,37,41],[28792661]]
    (sigma_cert 137 2 1 pr137 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr37, pr41, pr67, pr73, pr137, pr1801, pr2801, pr4271, pr28792661, trivial⟩
    ⟨failed2603, failed5069, trivial⟩ (by decide +kernel)
private theorem mul139 : ∀ p : ℕ, p.Prime → Odd p → Odd 139 → ¬ p ∣ 139 →
    sigma 1 (sigma 1 ((p*139)^2)) ≠ 2*(p*139)*sigma 1 (p*139) :=
  check_cofactor 139 19461 [2,3,5,7,11,13,17,61,101,109,157,499,30941,55918991] [417,695,973,1807,8479]
    [(3,1),(13,1),(499,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,5,5,5],[3,7,109,109],[2,2,2,5,5,5,13,61,157],[11,101,55918991]]
    (sigma_cert 139 2 1 pr139 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr61, pr101, pr109, pr157, pr499, pr30941, pr55918991, trivial⟩
    ⟨failed417, failed695, failed973, failed1807, failed8479, trivial⟩ (by decide +kernel)
private theorem mul141 : ∀ p : ℕ, p.Prime → Odd p → Odd 141 → ¬ p ∣ 141 →
    sigma 1 (sigma 1 ((p*141)^2)) ≠ 2*(p*141)*sigma 1 (p*141) :=
  check_cofactor 141 29341 [2,3,5,7,11,13,17,19,31,37,41,61,67,97,131,137,1861,4271,21491,30941] [987,1833,2679,4371,8601]
    [(13,1),(37,1),(61,1)] [[2,7],[3,61],[2,2,5,7,17],[30941],[2,19],[3,7,67],[2,2,5,19,137],[11,41,4271],[2,31],[3,13,97],[2,2,31,1861],[5,131,21491]]
    (sigma_cert 3 2 2209 pr3 (by decide +kernel) (sigma_cert 47 2 1 pr47 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr31, pr37, pr41, pr61, pr67, pr97, pr131, pr137, pr1861, pr4271, pr21491, pr30941, trivial⟩
    ⟨failed987, failed1833, failed2679, failed4371, failed8601, trivial⟩ (by decide +kernel)
private theorem mul143 : ∀ p : ℕ, p.Prime → Odd p → Odd 143 → ¬ p ∣ 143 →
    sigma 1 (sigma 1 ((p*143)^2)) ≠ 2*(p*143)*sigma 1 (p*143) :=
  check_cofactor 143 24339 [2,3,5,7,11,13,19,31,61,97,127,131,151,181,911,1861,2801,21491] [715,4433]
    [(3,1),(7,1),(19,1),(61,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,31],[3,13,97],[2,2,31,1861],[5,131,21491]]
    (sigma_cert 11 2 169 pr11 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr31, pr61, pr97, pr127, pr131, pr151, pr181, pr911, pr1861, pr2801, pr21491, trivial⟩
    ⟨failed715, failed4433, trivial⟩ (by decide +kernel)
private theorem mul145 : ∀ p : ℕ, p.Prime → Odd p → Odd 145 → ¬ p ∣ 145 →
    sigma 1 (sigma 1 ((p*145)^2)) ≠ 2*(p*145)*sigma 1 (p*145) :=
  check_cofactor 145 27001 [2,3,5,7,11,13,17,31,37,61,67,331,449,761,17351,26881,30941] [435,1015,2465,8845]
    [(13,1),(31,1),(67,1)] [[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351],[2,2,17],[3,7,7,31],[2,2,2,5,17,449],[761,26881]]
    (sigma_cert 5 2 841 pr5 (by decide +kernel) (sigma_cert 29 2 1 pr29 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr31, pr37, pr61, pr67, pr331, pr449, pr761, pr17351, pr26881, pr30941, trivial⟩
    ⟨failed435, failed1015, failed2465, failed8845, trivial⟩ (by decide +kernel)
private theorem mul147 : ∀ p : ℕ, p.Prime → Odd p → Odd 147 → ¬ p ∣ 147 →
    sigma 1 (sigma 1 ((p*147)^2)) ≠ 2*(p*147)*sigma 1 (p*147) :=
  check_cofactor 147 36413 [2,3,5,7,13,17,29,37,43,61,73,109,467,2801,4933,30941,1956611,6294091] [8967,68649]
    [(13,1),(2801,1)] [[2,7],[3,61],[2,2,5,7,17],[30941],[2,3,467],[37,43,4933],[2,2,3,17,29,73,109,467],[5,1956611,6294091]]
    (sigma_cert 3 2 2401 pr3 (by decide +kernel) (sigma_cert 7 4 1 pr7 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr29, pr37, pr43, pr61, pr73, pr109, pr467, pr2801, pr4933, pr30941, pr1956611, pr6294091, trivial⟩
    ⟨failed8967, failed68649, trivial⟩ (by decide +kernel)
private theorem mul149 : ∀ p : ℕ, p.Prime → Odd p → Odd 149 → ¬ p ∣ 149 →
    sigma 1 (sigma 1 ((p*149)^2)) ≠ 2*(p*149)*sigma 1 (p*149) :=
  check_cofactor 149 22351 [2,3,5,7,11,13,19,31,37,103,331,1061,2801,3571,17351,10332211] [1937]
    [(7,1),(31,1),(103,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351],[2,2,2,13],[3,3571],[2,2,2,2,5,13,1061],[11,10332211]]
    (sigma_cert 149 2 1 pr149 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr31, pr37, pr103, pr331, pr1061, pr2801, pr3571, pr17351, pr10332211, trivial⟩
    ⟨failed1937, trivial⟩ (by decide +kernel)
private theorem mul151 : ∀ p : ℕ, p.Prime → Odd p → Odd 151 → ¬ p ∣ 151 →
    sigma 1 (sigma 1 ((p*151)^2)) ≠ 2*(p*151)*sigma 1 (p*151) :=
  check_cofactor 151 22953 [2,3,5,7,11,13,19,31,547,1093,2801,23893,398581,4189129561] [1963,82597]
    [(3,1),(7,1),(1093,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,547],[3,398581],[2,2,5,5,547,23893],[11,31,4189129561]]
    (sigma_cert 151 2 1 pr151 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr31, pr547, pr1093, pr2801, pr23893, pr398581, pr4189129561, trivial⟩
    ⟨failed1963, failed82597, trivial⟩ (by decide +kernel)
private theorem mul153 : ∀ p : ℕ, p.Prime → Odd p → Odd 153 → ¬ p ∣ 153 →
    sigma 1 (sigma 1 ((p*153)^2)) ≠ 2*(p*153)*sigma 1 (p*153) :=
  check_cofactor 153 37147 [2,3,5,7,11,13,19,29,37,43,61,307,733,1051,1621,3221,5231,7321,45319] [1071,1683,2907]
    [(11,2),(307,1)] [[7,19],[2,2,2,3,61],[5,3221],[2,2,3,3,7,19,37],[43,45319],[2,2,2,2,3,61,7321],[2,2,7,11],[3,43,733],[2,2,2,5,5,5,7,11,13,29],[1051,1621,5231]]
    (sigma_cert 3 4 289 pr3 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr29, pr37, pr43, pr61, pr307, pr733, pr1051, pr1621, pr3221, pr5231, pr7321, pr45319, trivial⟩
    ⟨failed1071, failed1683, failed2907, trivial⟩ (by decide +kernel)
private theorem mul155 : ∀ p : ℕ, p.Prime → Odd p → Odd 155 → ¬ p ∣ 155 →
    sigma 1 (sigma 1 ((p*155)^2)) ≠ 2*(p*155)*sigma 1 (p*155) :=
  check_cofactor 155 30783 [2,3,5,7,11,13,29,31,37,83,331,1889,5233,17351,37861,63601] [2015,12865]
    [(3,1),(31,1),(331,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351],[2,2,83],[3,7,5233],[2,2,2,29,83,1889],[5,37861,63601]]
    (sigma_cert 5 2 961 pr5 (by decide +kernel) (sigma_cert 31 2 1 pr31 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr29, pr31, pr37, pr83, pr331, pr1889, pr5233, pr17351, pr37861, pr63601, trivial⟩
    ⟨failed2015, failed12865, trivial⟩ (by decide +kernel)
private theorem mul157 : ∀ p : ℕ, p.Prime → Odd p → Odd 157 → ¬ p ∣ 157 →
    sigma 1 (sigma 1 ((p*157)^2)) ≠ 2*(p*157)*sigma 1 (p*157) :=
  check_cofactor 157 24807 [2,3,5,7,11,13,61,827,8269,3256411,34188181,76653970756001] [785,2041,129839]
    [(3,1),(8269,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,5,827],[3,7,3256411],[2,2,5,827,34188181],[61,76653970756001]]
    (sigma_cert 157 2 1 pr157 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr61, pr827, pr8269, pr3256411, pr34188181, pr76653970756001, trivial⟩
    ⟨failed785, failed2041, failed129839, trivial⟩ (by decide +kernel)
private theorem mul159 : ∀ p : ℕ, p.Prime → Odd p → Odd 159 → ¬ p ∣ 159 →
    sigma 1 (sigma 1 ((p*159)^2)) ≠ 2*(p*159)*sigma 1 (p*159) :=
  check_cofactor 159 37219 [2,3,5,7,13,17,19,41,61,71,409,2801,8971,30941,44041,55897,83641] [795,1113,6519,9699]
    [(7,1),(13,1),(409,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,7],[3,61],[2,2,5,7,17],[30941],[2,5,41],[3,55897],[2,2,5,41,83641],[71,8971,44041]]
    (sigma_cert 3 2 2809 pr3 (by decide +kernel) (sigma_cert 53 2 1 pr53 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr19, pr41, pr61, pr71, pr409, pr2801, pr8971, pr30941, pr44041, pr55897, pr83641, trivial⟩
    ⟨failed795, failed1113, failed6519, failed9699, trivial⟩ (by decide +kernel)
private theorem mul161 : ∀ p : ℕ, p.Prime → Odd p → Odd 161 → ¬ p ∣ 161 →
    sigma 1 (sigma 1 ((p*161)^2)) ≠ 2*(p*161)*sigma 1 (p*161) :=
  check_cofactor 161 31521 [2,3,5,7,11,13,19,43,79,127,151,181,911,2801,3121,39449441] [805,2093]
    [(3,1),(7,1),(19,1),(79,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,2,2,5],[3,7,7,43],[2,2,2,2,2,5,3121],[39449441]]
    (sigma_cert 7 2 529 pr7 (by decide +kernel) (sigma_cert 23 2 1 pr23 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr43, pr79, pr127, pr151, pr181, pr911, pr2801, pr3121, pr39449441, trivial⟩
    ⟨failed805, failed2093, trivial⟩ (by decide +kernel)
private theorem mul163 : ∀ p : ℕ, p.Prime → Odd p → Odd 163 → ¬ p ∣ 163 →
    sigma 1 (sigma 1 ((p*163)^2)) ≠ 2*(p*163)*sigma 1 (p*163) :=
  check_cofactor 163 26733 [2,3,5,7,11,13,17,19,31,67,127,151,181,449,761,911,2801,26881] [815,2119,2771]
    [(3,1),(7,1),(19,1),(67,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,17],[3,7,7,31],[2,2,2,5,17,449],[761,26881]]
    (sigma_cert 163 2 1 pr163 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr31, pr67, pr127, pr151, pr181, pr449, pr761, pr911, pr2801, pr26881, trivial⟩
    ⟨failed815, failed2119, failed2771, trivial⟩ (by decide +kernel)
private theorem mul165 : ∀ p : ℕ, p.Prime → Odd p → Odd 165 → ¬ p ∣ 165 →
    sigma 1 (sigma 1 ((p*165)^2)) ≠ 2*(p*165)*sigma 1 (p*165) :=
  check_cofactor 165 53599 [2,3,5,7,11,13,17,19,31,37,61,127,151,181,331,911,2801,17351,30941] [1155,10065]
    [(7,1),(13,1),(19,1),(31,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351]]
    (sigma_cert 3 2 3025 pr3 (by decide +kernel) (sigma_cert 5 2 121 pr5 (by decide +kernel) (sigma_cert 11 2 1 pr11 (by decide +kernel) sigma_unit)))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr31, pr37, pr61, pr127, pr151, pr181, pr331, pr911, pr2801, pr17351, pr30941, trivial⟩
    ⟨failed1155, failed10065, trivial⟩ (by decide +kernel)
private theorem mul167 : ∀ p : ℕ, p.Prime → Odd p → Odd 167 → ¬ p ∣ 167 →
    sigma 1 (sigma 1 ((p*167)^2)) ≠ 2*(p*167)*sigma 1 (p*167) :=
  check_cofactor 167 28057 [2,3,5,13,31,61,1129,2789,12421,14029,28057,20185213,26383494491] [2342843]
    [(28057,1)] [[2,14029],[3,13,20185213],[2,2,5,5,5,1129,2789,14029],[31,61,12421,26383494491]]
    (sigma_cert 167 2 1 pr167 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr13, pr31, pr61, pr1129, pr2789, pr12421, pr14029, pr28057, pr20185213, pr26383494491, trivial⟩
    ⟨failed2342843, trivial⟩ (by decide +kernel)
private theorem mul169 : ∀ p : ℕ, p.Prime → Odd p → Odd 169 → ¬ p ∣ 169 →
    sigma 1 (sigma 1 ((p*169)^2)) ≠ 2*(p*169)*sigma 1 (p*169) :=
  check_cofactor 169 30941 [2,3,5,11,157,191,409,433,14083,30941,1170349,69617111,239371661] [507,32279]
    [(30941,1)] [[2,3,3,3,3,191],[157,433,14083],[2,2,3,3,3,3,191,409,1170349],[5,11,69617111,239371661]]
    (sigma_cert 13 4 1 pr13 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr11, pr157, pr191, pr409, pr433, pr14083, pr30941, pr1170349, pr69617111, pr239371661, trivial⟩
    ⟨failed507, failed32279, trivial⟩ (by decide +kernel)
private theorem mul171 : ∀ p : ℕ, p.Prime → Odd p → Odd 171 → ¬ p ∣ 171 →
    sigma 1 (sigma 1 ((p*171)^2)) ≠ 2*(p*171)*sigma 1 (p*171) :=
  check_cofactor 171 46101 [2,3,5,7,11,13,19,37,43,61,127,1613,3221,5419,7321,45319,262209281] [1197,2223]
    [(3,1),(11,2),(127,1)] [[2,2],[13],[2,2,2,5],[11,11],[7,19],[2,2,2,3,61],[5,3221],[2,2,3,3,7,19,37],[43,45319],[2,2,2,2,3,61,7321],[2,2,2,2,2,2,2],[3,5419],[2,2,2,2,2,2,2,2,5,1613],[262209281]]
    (sigma_cert 3 4 361 pr3 (by decide +kernel) (sigma_cert 19 2 1 pr19 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr37, pr43, pr61, pr127, pr1613, pr3221, pr5419, pr7321, pr45319, pr262209281, trivial⟩
    ⟨failed1197, failed2223, trivial⟩ (by decide +kernel)
private theorem mul173 : ∀ p : ℕ, p.Prime → Odd p → Odd 173 → ¬ p ∣ 173 →
    sigma 1 (sigma 1 ((p*173)^2)) ≠ 2*(p*173)*sigma 1 (p*173) :=
  check_cofactor 173 30103 [2,3,5,13,17,19,31,41,53,71,73,137,307,4651,30103,51787,5695679040941] [9169,12283]
    [(30103,1)] [[2,2,2,53,71],[3,19,307,51787],[2,2,2,2,5,13,17,41,53,71,73,137],[31,4651,5695679040941]]
    (sigma_cert 173 2 1 pr173 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr13, pr17, pr19, pr31, pr41, pr53, pr71, pr73, pr137, pr307, pr4651, pr30103, pr51787, pr5695679040941, trivial⟩
    ⟨failed9169, failed12283, trivial⟩ (by decide +kernel)
private theorem mul175 : ∀ p : ℕ, p.Prime → Odd p → Odd 175 → ¬ p ∣ 175 →
    sigma 1 (sigma 1 ((p*175)^2)) ≠ 2*(p*175)*sigma 1 (p*175) :=
  check_cofactor 175 44517 [2,3,5,7,11,13,19,61,71,127,151,181,211,911,2221,2521,3221,5113] [525,2275]
    [(3,1),(11,1),(19,1),(71,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,3],[7,19],[2,2,2,3,61],[5,3221],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,2,3,3],[5113],[2,2,2,2,3,3,2521],[5,11,211,2221]]
    (sigma_cert 5 4 49 pr5 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr61, pr71, pr127, pr151, pr181, pr211, pr911, pr2221, pr2521, pr3221, pr5113, trivial⟩
    ⟨failed525, failed2275, trivial⟩ (by decide +kernel)
private theorem mul177 : ∀ p : ℕ, p.Prime → Odd p → Odd 177 → ¬ p ∣ 177 →
    sigma 1 (sigma 1 ((p*177)^2)) ≠ 2*(p*177)*sigma 1 (p*177) :=
  check_cofactor 177 46033 [2,3,5,7,11,13,17,19,23,37,61,277,313,1741,3541,30941,427001,73659281] [1239,1947,4071,10797]
    [(13,1),(3541,1)] [[2,7],[3,61],[2,2,5,7,17],[30941],[2,7,11,23],[3,19,19,37,313],[2,2,7,11,13,23,277,1741],[5,427001,73659281]]
    (sigma_cert 3 2 3481 pr3 (by decide +kernel) (sigma_cert 59 2 1 pr59 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr23, pr37, pr61, pr277, pr313, pr1741, pr3541, pr30941, pr427001, pr73659281, trivial⟩
    ⟨failed1239, failed1947, failed4071, failed10797, trivial⟩ (by decide +kernel)
private theorem mul179 : ∀ p : ℕ, p.Prime → Odd p → Odd 179 → ¬ p ∣ 179 →
    sigma 1 (sigma 1 ((p*179)^2)) ≠ 2*(p*179)*sigma 1 (p*179) :=
  check_cofactor 179 32221 [2,3,5,7,11,17,19,911,1151,2801,4603,124633,208511,214891,1009153] [206029]
    [(7,1),(4603,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,1151],[3,7,1009153],[2,2,2,5,17,1151,124633],[11,911,208511,214891]]
    (sigma_cert 179 2 1 pr179 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr17, pr19, pr911, pr1151, pr2801, pr4603, pr124633, pr208511, pr214891, pr1009153, trivial⟩
    ⟨failed206029, trivial⟩ (by decide +kernel)
private theorem mul181 : ∀ p : ℕ, p.Prime → Odd p → Odd 181 → ¬ p ∣ 181 →
    sigma 1 (sigma 1 ((p*181)^2)) ≠ 2*(p*181)*sigma 1 (p*181) :=
  check_cofactor 181 32943 [2,3,5,7,11,13,41,43,79,139,499,3121,9661,9170881,39449441] [905,1267,2353]
    [(3,1),(79,1),(139,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2,2,5],[3,7,7,43],[2,2,2,2,2,5,3121],[39449441],[2,2,5,7],[3,13,499],[2,2,2,5,7,9661],[41,9170881]]
    (sigma_cert 181 2 1 pr181 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr41, pr43, pr79, pr139, pr499, pr3121, pr9661, pr9170881, pr39449441, trivial⟩
    ⟨failed905, failed1267, failed2353, trivial⟩ (by decide +kernel)
private theorem mul183 : ∀ p : ℕ, p.Prime → Odd p → Odd 183 → ¬ p ∣ 183 →
    sigma 1 (sigma 1 ((p*183)^2)) ≠ 2*(p*183)*sigma 1 (p*183) :=
  check_cofactor 183 49179 [2,3,5,7,11,13,17,31,61,97,157,941,3169,14281,30941,262321,5229043] [1281,2379]
    [(3,1),(13,2),(97,1)] [[2,2],[13],[2,2,2,5],[11,11],[3,61],[2,2,5,7,17],[30941],[2,3,7,61,157],[5229043],[2,2,2,5,7,17,14281],[2,7,7],[3,3169],[2,2,5,7,7,941],[11,31,262321]]
    (sigma_cert 3 2 3721 pr3 (by decide +kernel) (sigma_cert 61 2 1 pr61 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr31, pr61, pr97, pr157, pr941, pr3169, pr14281, pr30941, pr262321, pr5229043, trivial⟩
    ⟨failed1281, failed2379, trivial⟩ (by decide +kernel)
private theorem mul185 : ∀ p : ℕ, p.Prime → Odd p → Odd 185 → ¬ p ∣ 185 →
    sigma 1 (sigma 1 ((p*185)^2)) ≠ 2*(p*185)*sigma 1 (p*185) :=
  check_cofactor 185 43617 [2,3,5,7,11,13,17,19,31,37,67,331,449,761,2801,17351,26881] [2405,3145]
    [(3,1),(7,1),(31,1),(67,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351],[2,2,17],[3,7,7,31],[2,2,2,5,17,449],[761,26881]]
    (sigma_cert 5 2 1369 pr5 (by decide +kernel) (sigma_cert 37 2 1 pr37 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr31, pr37, pr67, pr331, pr449, pr761, pr2801, pr17351, pr26881, trivial⟩
    ⟨failed2405, failed3145, trivial⟩ (by decide +kernel)
private theorem mul187 : ∀ p : ℕ, p.Prime → Odd p → Odd 187 → ¬ p ∣ 187 →
    sigma 1 (sigma 1 ((p*187)^2)) ≠ 2*(p*187)*sigma 1 (p*187) :=
  check_cofactor 187 40831 [2,3,5,7,11,13,19,29,43,127,151,181,307,733,911,1051,1621,2801,5231] [935,1309]
    [(7,1),(19,1),(307,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,2,7,11],[3,43,733],[2,2,2,5,5,5,7,11,13,29],[1051,1621,5231]]
    (sigma_cert 11 2 289 pr11 (by decide +kernel) (sigma_cert 17 2 1 pr17 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr29, pr43, pr127, pr151, pr181, pr307, pr733, pr911, pr1051, pr1621, pr2801, pr5231, trivial⟩
    ⟨failed935, failed1309, trivial⟩ (by decide +kernel)
private theorem mul189 : ∀ p : ℕ, p.Prime → Odd p → Odd 189 → ¬ p ∣ 189 →
    sigma 1 (sigma 1 ((p*189)^2)) ≠ 2*(p*189)*sigma 1 (p*189) :=
  check_cofactor 189 62301 [2,3,5,11,13,19,31,127,151,181,547,911,1093,23893,398581,4189129561] [945,2457,103383]
    [(3,1),(19,1),(1093,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,547],[3,398581],[2,2,5,5,547,23893],[11,31,4189129561]]
    (sigma_cert 3 6 49 pr3 (by decide +kernel) (sigma_cert 7 2 1 pr7 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr11, pr13, pr19, pr31, pr127, pr151, pr181, pr547, pr911, pr1093, pr23893, pr398581, pr4189129561, trivial⟩
    ⟨failed945, failed2457, failed103383, trivial⟩ (by decide +kernel)
private theorem mul191 : ∀ p : ℕ, p.Prime → Odd p → Odd 191 → ¬ p ∣ 191 →
    sigma 1 (sigma 1 ((p*191)^2)) ≠ 2*(p*191)*sigma 1 (p*191) :=
  check_cofactor 191 36673 [2,3,5,7,11,13,17,19,31,37,61,157,331,2801,14281,17351,30941,5229043] [573,11651]
    [(7,1),(13,2),(31,1)] [[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[3,61],[2,2,5,7,17],[30941],[2,3,7,61,157],[5229043],[2,2,2,5,7,17,14281],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351]]
    (sigma_cert 191 2 1 pr191 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr31, pr37, pr61, pr157, pr331, pr2801, pr14281, pr17351, pr30941, pr5229043, trivial⟩
    ⟨failed573, failed11651, trivial⟩ (by decide +kernel)
private theorem mul193 : ∀ p : ℕ, p.Prime → Odd p → Odd 193 → ¬ p ∣ 193 →
    sigma 1 (sigma 1 ((p*193)^2)) ≠ 2*(p*193)*sigma 1 (p*193) :=
  check_cofactor 193 37443 [2,3,5,7,11,13,19,31,223,257,829,1237,1279,1783,2801,67271,4849081] [2509,43039]
    [(3,1),(7,1),(1783,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,2],[3,19],[2,2,2,2,5,5],[2801],[2,2,2,223],[3,829,1279],[2,2,2,2,5,223,257,1237],[31,67271,4849081]]
    (sigma_cert 193 2 1 pr193 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr19, pr31, pr223, pr257, pr829, pr1237, pr1279, pr1783, pr2801, pr67271, pr4849081, trivial⟩
    ⟨failed2509, failed43039, trivial⟩ (by decide +kernel)
private theorem mul195 : ∀ p : ℕ, p.Prime → Odd p → Odd 195 → ¬ p ∣ 195 →
    sigma 1 (sigma 1 ((p*195)^2)) ≠ 2*(p*195)*sigma 1 (p*195) :=
  check_cofactor 195 73749 [2,3,5,7,11,13,17,31,37,61,97,131,331,1861,17351,21491,30941] [1365,6045,11895]
    [(3,1),(13,1),(31,1),(61,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351],[2,31],[3,13,97],[2,2,31,1861],[5,131,21491]]
    (sigma_cert 3 2 4225 pr3 (by decide +kernel) (sigma_cert 5 2 169 pr5 (by decide +kernel) (sigma_cert 13 2 1 pr13 (by decide +kernel) sigma_unit)))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr31, pr37, pr61, pr97, pr131, pr331, pr1861, pr17351, pr21491, pr30941, trivial⟩
    ⟨failed1365, failed6045, failed11895, trivial⟩ (by decide +kernel)
private theorem mul197 : ∀ p : ℕ, p.Prime → Odd p → Odd 197 → ¬ p ∣ 197 →
    sigma 1 (sigma 1 ((p*197)^2)) ≠ 2*(p*197)*sigma 1 (p*197) :=
  check_cofactor 197 39007 [2,3,5,7,13,17,19,79,127,151,157,181,281,911,1279,2053,24793,26371,2398471] [985,2561,15563]
    [(19,1),(2053,1)] [[2,2,5],[3,127],[2,2,2,5,181],[151,911],[2,13,79],[3,7,157,1279],[2,2,5,13,17,79,24793],[281,26371,2398471]]
    (sigma_cert 197 2 1 pr197 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr13, pr17, pr19, pr79, pr127, pr151, pr157, pr181, pr281, pr911, pr1279, pr2053, pr24793, pr26371, pr2398471, trivial⟩
    ⟨failed985, failed2561, failed15563, trivial⟩ (by decide +kernel)
private theorem mul199 : ∀ p : ℕ, p.Prime → Odd p → Odd 199 → ¬ p ∣ 199 →
    sigma 1 (sigma 1 ((p*199)^2)) ≠ 2*(p*199)*sigma 1 (p*199) :=
  check_cofactor 199 39801 [2,3,5,7,11,13,31,97,101,107,1093,7669,13267,32801,181457,9352230341] [2587,6169,21293]
    [(3,1),(13267,1)] [[2,2],[13],[2,2,2,5],[11,11],[2,2,31,107],[3,7,1093,7669],[2,2,2,5,31,97,107,181457],[101,32801,9352230341]]
    (sigma_cert 199 2 1 pr199 (by decide +kernel) sigma_unit)
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr31, pr97, pr101, pr107, pr1093, pr7669, pr13267, pr32801, pr181457, pr9352230341, trivial⟩
    ⟨failed2587, failed6169, failed21293, trivial⟩ (by decide +kernel)
private theorem mul201 : ∀ p : ℕ, p.Prime → Odd p → Odd 201 → ¬ p ∣ 201 →
    sigma 1 (sigma 1 ((p*201)^2)) ≠ 2*(p*201)*sigma 1 (p*201) :=
  check_cofactor 201 59241 [2,3,5,7,11,13,17,19,29,31,37,43,61,331,1201,2801,4733,17351,30941] [1407,2613,3819,12261]
    [(3,1),(7,2),(13,1),(31,1)] [[2,2],[13],[2,2,2,5],[11,11],[3,19],[2,2,2,2,5,5],[2801],[2,2,2,3,19,43],[29,4733],[2,2,2,2,2,5,5,1201],[2,7],[3,61],[2,2,5,7,17],[30941],[2,2,2,2,2],[3,331],[2,2,2,2,2,2,13,37],[5,11,17351]]
    (sigma_cert 3 2 4489 pr3 (by decide +kernel) (sigma_cert 67 2 1 pr67 (by decide +kernel) sigma_unit))
    ⟨pr2, pr3, pr5, pr7, pr11, pr13, pr17, pr19, pr29, pr31, pr37, pr43, pr61, pr331, pr1201, pr2801, pr4733, pr17351, pr30941, trivial⟩
    ⟨failed1407, failed2613, failed3819, failed12261, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem small_cofactor {p m : ℕ} (hp : p.Prime) (hop : Odd p) (hom : Odd m) (hpm : ¬ p ∣ m)
    (hm : m ≤ 201) :
    sigma 1 (sigma 1 ((p*m)^2)) ≠ 2*(p*m)*sigma 1 (p*m) := by
  obtain ⟨j,hj⟩ := hom
  subst m
  have hj' : j ≤ 100 := by omega
  interval_cases j
  · intro he
    apply prime_impossible hp hop
    norm_num at he
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left p 2) _
  · exact mul3 p hp hop (by decide) hpm
  · exact mul5 p hp hop (by decide) hpm
  · exact mul7 p hp hop (by decide) hpm
  · exact mul9 p hp hop (by decide) hpm
  · exact mul11 p hp hop (by decide) hpm
  · exact mul13 p hp hop (by decide) hpm
  · exact mul15 p hp hop (by decide) hpm
  · exact mul17 p hp hop (by decide) hpm
  · exact mul19 p hp hop (by decide) hpm
  · exact mul21 p hp hop (by decide) hpm
  · exact mul23 p hp hop (by decide) hpm
  · exact mul25 p hp hop (by decide) hpm
  · exact mul27 p hp hop (by decide) hpm
  · exact mul29 p hp hop (by decide) hpm
  · exact mul31 p hp hop (by decide) hpm
  · exact mul33 p hp hop (by decide) hpm
  · exact mul35 p hp hop (by decide) hpm
  · exact mul37 p hp hop (by decide) hpm
  · exact mul39 p hp hop (by decide) hpm
  · exact mul41 p hp hop (by decide) hpm
  · exact mul43 p hp hop (by decide) hpm
  · exact mul45 p hp hop (by decide) hpm
  · exact mul47 p hp hop (by decide) hpm
  · exact mul49 p hp hop (by decide) hpm
  · exact mul51 p hp hop (by decide) hpm
  · exact mul53 p hp hop (by decide) hpm
  · exact mul55 p hp hop (by decide) hpm
  · exact mul57 p hp hop (by decide) hpm
  · exact mul59 p hp hop (by decide) hpm
  · exact mul61 p hp hop (by decide) hpm
  · exact mul63 p hp hop (by decide) hpm
  · exact mul65 p hp hop (by decide) hpm
  · exact mul67 p hp hop (by decide) hpm
  · exact mul69 p hp hop (by decide) hpm
  · exact mul71 p hp hop (by decide) hpm
  · exact mul73 p hp hop (by decide) hpm
  · exact mul75 p hp hop (by decide) hpm
  · exact mul77 p hp hop (by decide) hpm
  · exact mul79 p hp hop (by decide) hpm
  · exact mul81 p hp hop (by decide) hpm
  · exact mul83 p hp hop (by decide) hpm
  · exact mul85 p hp hop (by decide) hpm
  · exact mul87 p hp hop (by decide) hpm
  · exact mul89 p hp hop (by decide) hpm
  · exact mul91 p hp hop (by decide) hpm
  · exact mul93 p hp hop (by decide) hpm
  · exact mul95 p hp hop (by decide) hpm
  · exact mul97 p hp hop (by decide) hpm
  · exact mul99 p hp hop (by decide) hpm
  · exact mul101 p hp hop (by decide) hpm
  · exact mul103 p hp hop (by decide) hpm
  · exact mul105 p hp hop (by decide) hpm
  · exact mul107 p hp hop (by decide) hpm
  · exact mul109 p hp hop (by decide) hpm
  · exact mul111 p hp hop (by decide) hpm
  · exact mul113 p hp hop (by decide) hpm
  · exact mul115 p hp hop (by decide) hpm
  · exact mul117 p hp hop (by decide) hpm
  · exact mul119 p hp hop (by decide) hpm
  · exact mul121 p hp hop (by decide) hpm
  · exact mul123 p hp hop (by decide) hpm
  · exact mul125 p hp hop (by decide) hpm
  · exact mul127 p hp hop (by decide) hpm
  · exact mul129 p hp hop (by decide) hpm
  · exact mul131 p hp hop (by decide) hpm
  · exact mul133 p hp hop (by decide) hpm
  · exact mul135 p hp hop (by decide) hpm
  · exact mul137 p hp hop (by decide) hpm
  · exact mul139 p hp hop (by decide) hpm
  · exact mul141 p hp hop (by decide) hpm
  · exact mul143 p hp hop (by decide) hpm
  · exact mul145 p hp hop (by decide) hpm
  · exact mul147 p hp hop (by decide) hpm
  · exact mul149 p hp hop (by decide) hpm
  · exact mul151 p hp hop (by decide) hpm
  · exact mul153 p hp hop (by decide) hpm
  · exact mul155 p hp hop (by decide) hpm
  · exact mul157 p hp hop (by decide) hpm
  · exact mul159 p hp hop (by decide) hpm
  · exact mul161 p hp hop (by decide) hpm
  · exact mul163 p hp hop (by decide) hpm
  · exact mul165 p hp hop (by decide) hpm
  · exact mul167 p hp hop (by decide) hpm
  · exact mul169 p hp hop (by decide) hpm
  · exact mul171 p hp hop (by decide) hpm
  · exact mul173 p hp hop (by decide) hpm
  · exact mul175 p hp hop (by decide) hpm
  · exact mul177 p hp hop (by decide) hpm
  · exact mul179 p hp hop (by decide) hpm
  · exact mul181 p hp hop (by decide) hpm
  · exact mul183 p hp hop (by decide) hpm
  · exact mul185 p hp hop (by decide) hpm
  · exact mul187 p hp hop (by decide) hpm
  · exact mul189 p hp hop (by decide) hpm
  · exact mul191 p hp hop (by decide) hpm
  · exact mul193 p hp hop (by decide) hpm
  · exact mul195 p hp hop (by decide) hpm
  · exact mul197 p hp hop (by decide) hpm
  · exact mul199 p hp hop (by decide) hpm
  · exact mul201 p hp hop (by decide) hpm

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_370047_R1.H2 := by
  intro h₁ h₂ h₃ h₄ x hx hx1 hns hny hdef he
  have hnp : ¬ x.Prime := by
    intro hp
    apply prime_impossible hp hx
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left x 2) _
  have hc : ∀ p m : ℕ, x = p*m → p.Prime → ¬ p ∣ m → 201 < m ∧ p < (sigma 1 (m^2))^4 := by
    rintro p m rfl hp hpm
    obtain ⟨hop,hom⟩ := Nat.odd_mul.mp hx
    have hd : p ∣ sigma 1 (sigma 1 ((p*m)^2)) := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right p m) 2) _
    exact ⟨lt_of_not_ge (fun hm => small_cofactor hp hop hom hpm hm he),
      (chain hp hop hom hpm hd).1⟩
  by_cases h3 : 3 ∣ sigma 1 (x^2)
  · exact h₁ x hx hx1 hns hnp hc hny hdef h3 (three_factors hx h3 he) he
  by_cases h5 : 5 ∣ sigma 1 (x^2)
  · exact h₂ x hx hx1 hns hnp hc hny hdef h3 h5 (five_factors hx h3 he) he
  by_cases hs : Squarefree x
  · exact h₄ x hx hx1 hns hnp hc hny hdef h3 hs (restricted_primes hx hs h3)
      (thirty_three_factors hx hs h3 he) he
  · exact h₃ x hx hx1 hns hnp hc hny hdef h3 h5 hs (eight_factors hx h3 h5 he) he

end OMA.R_mo_370047_R1_H2_R2
