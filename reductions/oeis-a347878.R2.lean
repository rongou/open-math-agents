import OMAStatements.S_oeis_a347878

/-!
# Odd perfect numbers and the OEIS A347878 inclusion

An odd perfect number r would give a counterexample at 2r. For the other
inputs, parity of the divisor sum confines possible counterexamples to odd
squares, twice odd squares and twice an Euler-shaped odd integer. In the
second family, reducing the divisor sum modulo three rules out squarefree
roots coprime to three. The four remaining assertions are jointly equivalent
to the original inclusion.

The three parity families were described in @csjune's desk note. The
equation for twice an odd integer was noted by @nijv. The related OEIS
entry A347870 discusses odd perfect numbers.
-/
-- Credit: @William7743

open OMA.S_oeis_a347878

namespace OMA.R_oeis_a347878_R2.Arithmetic

open OMA.S_oeis_a347878

private theorem deriv_summand_mul (a b p : ℕ) :
    ((a * b) / p) * a.factorization p = ((a / p) * a.factorization p) * b := by
  by_cases hp : p ∣ a
  · rw [Nat.mul_comm a b, Nat.mul_div_assoc b hp]
    ac_rfl
  · simp [Nat.factorization_eq_zero_of_not_dvd hp]

theorem deriv_mul (m n : ℕ) :
    arithDeriv (m * n) = arithDeriv m * n + m * arithDeriv n := by
  by_cases hm : m = 0
  · subst m
    simp [arithDeriv]
  by_cases hn : n = 0
  · subst n
    simp [arithDeriv]
  classical
  unfold arithDeriv
  rw [Nat.primeFactors_mul hm hn, Nat.factorization_mul hm hn]
  simp only [Finsupp.add_apply, Nat.mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · trans ∑ p ∈ m.primeFactors ∪ n.primeFactors, (m / p) * m.factorization p * n
    · exact Finset.sum_congr rfl fun p _ => deriv_summand_mul m n p
    · symm
      refine Finset.sum_subset Finset.subset_union_left fun p _ hp => ?_
      have he : m.factorization p = 0 := by
        simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hp
      simp [he]
  · trans ∑ p ∈ m.primeFactors ∪ n.primeFactors, m * ((n / p) * n.factorization p)
    · refine Finset.sum_congr rfl fun p _ => ?_
      simpa only [Nat.mul_comm m n, Nat.mul_comm m ((n / p) * n.factorization p)] using
        deriv_summand_mul n m p
    · symm
      refine Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_
      have he : n.factorization p = 0 := by
        simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hp
      simp [he]

theorem deriv_prime {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  have hs : p.primeFactors = {p} := by simp [hp]
  simp only [arithDeriv, hs, Finset.sum_singleton, hp.factorization_self, mul_one]
  exact Nat.div_self hp.pos

theorem deriv_two : arithDeriv 2 = 1 := deriv_prime Nat.prime_two

theorem deriv_three : arithDeriv 3 = 1 := deriv_prime Nat.prime_three

end OMA.R_oeis_a347878_R2.Arithmetic

namespace OMA.R_oeis_a347878_R2.Arithmetic

open OMA.S_oeis_a347878

theorem twice_equation (r : ℕ) (hr : Odd r) :
    A342925 (2 * r) = 2 * r + 3 * arithDeriv (2 * r) ↔
      ArithmeticFunction.sigma 1 r + 3 * arithDeriv (ArithmeticFunction.sigma 1 r) =
        5 * r + 6 * arithDeriv r := by
  have hs₂ : ArithmeticFunction.sigma 1 2 = 3 := by
    have h₂ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at h₂
    exact h₂
  have hs : ArithmeticFunction.sigma 1 (2 * r) = 3 * ArithmeticFunction.sigma 1 r := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hr.coprime_two_left, hs₂]
  unfold A342925
  rw [hs, deriv_mul 3, deriv_three, deriv_mul 2, deriv_two]
  omega

theorem rhs_twice_odd (r : ℕ) (hr : Odd r) : Odd (2 * r + 3 * arithDeriv (2 * r)) := by
  obtain ⟨t, ht⟩ := hr
  rw [deriv_mul, deriv_two]
  refine ⟨5 * t + 2 + 3 * arithDeriv r, ?_⟩
  omega

theorem no_odd_perfect (h : type_of% @OMA.S_oeis_a347878.main) (r : ℕ) (hr : Odd r) :
    ¬ Nat.Perfect r := by
  intro hp
  have hs : ArithmeticFunction.sigma 1 r = 2 * r := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hr.pos).mp hp
  have heq := (twice_equation r hr).2 (by
    rw [hs, deriv_mul 2, deriv_two]
    omega)
  have he := (h (2 * r) ⟨by have := hr.pos; omega, heq⟩).2
  rw [heq] at he
  exact Nat.not_even_iff_odd.mpr (rhs_twice_odd r hr) he

end OMA.R_oeis_a347878_R2.Arithmetic

namespace OMA.R_oeis_a347878_R2.Arithmetic

theorem arithDeriv_prime_pow_succ
    (hmul : ∀ a b : ℕ, arithDeriv (a * b) = a * arithDeriv b + b * arithDeriv a)
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    arithDeriv (p ^ (e + 1)) = (e + 1) * p ^ e := by
  induction e with
  | zero => simpa using deriv_prime hp
  | succ e ih =>
    calc
      arithDeriv (p ^ (e + 1 + 1)) =
          p ^ (e + 1) + p * ((e + 1) * p ^ e) := by
        rw [pow_succ p (e + 1), hmul, deriv_prime hp, mul_one, ih]
      _ = (e + 1 + 1) * p ^ (e + 1) := by rw [pow_succ p e]; ring

theorem even_arithDeriv_square
    (hmul : ∀ a b : ℕ, arithDeriv (a * b) = a * arithDeriv b + b * arithDeriv a)
    (n : ℕ) : Even (arithDeriv (n ^ 2)) := by
  rw [pow_two, hmul]
  exact ⟨n * arithDeriv n, rfl⟩

theorem even_arithDeriv_four_mul
    (hmul : ∀ a b : ℕ, arithDeriv (a * b) = a * arithDeriv b + b * arithDeriv a)
    (n : ℕ) : Even (arithDeriv (4 * n)) := by
  have hfour : Even (arithDeriv 4) := even_arithDeriv_square hmul 2
  rw [hmul]
  exact ((by decide : Even (4 : ℕ)).mul_right _).add (hfour.mul_left _)

theorem odd_arithDeriv_prime_pow_mul_square
    (hmul : ∀ a b : ℕ, arithDeriv (a * b) = a * arithDeriv b + b * arithDeriv a)
    {p e m : ℕ} (hp : p.Prime) (he : Odd e) (hk : Odd (p ^ e * m ^ 2)) :
    Odd (arithDeriv (p ^ e * m ^ 2)) := by
  obtain ⟨hpow, hsq⟩ := Nat.odd_mul.mp hk
  have hderiv : Odd (arithDeriv (p ^ e)) := by
    cases e with
    | zero => simp at he
    | succ e =>
      have hpodd : Odd p :=
        (Nat.odd_pow_iff (Nat.succ_ne_zero e)).mp hpow
      rw [arithDeriv_prime_pow_succ hmul hp e]
      exact he.mul hpodd.pow
  rw [hmul]
  exact ((even_arithDeriv_square hmul m).mul_left _).add_odd (hsq.mul hderiv)

end OMA.R_oeis_a347878_R2.Arithmetic

namespace OMA.R_oeis_a347878_R2.Arithmetic

theorem prime_power_exception (p e : ℕ) (hp : p.Prime) (hpo : Odd p)
    (he : Odd e) (h4 : ¬4 ∣ ArithmeticFunction.sigma 1 (p^e)) : p%4=1 ∧ e%4=1 := by
  obtain ⟨t, rfl⟩ := he
  have hsq : p^2 % 4 = 1 := by
    obtain ⟨x,hx⟩ := hpo
    rw [hx]
    have h : (2*x+1)^2 = 4*(x^2+x)+1 := by ring
    rw [h]; omega
  have hevenpow (k : ℕ) : p^(2*k) % 4 = 1 := by
    rw [pow_mul, Nat.pow_mod, hsq, one_pow]
    decide
  have hsum (k : ℕ) : (∑ i ∈ Finset.range (2*k), p^i) % 4 = (k*(1+p)) % 4 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        pow_succ p (2*k)]
      have h₁ : ∑ i ∈ Finset.range (2*k), p^i ≡ k*(1+p) [MOD 4] := ih
      have h₂ : p^(2*k) ≡ 1 [MOD 4] := hevenpow k
      have h₃ := (h₁.add h₂).add (h₂.mul_right p)
      simpa only [Nat.ModEq, one_mul, Nat.succ_mul, Nat.add_assoc] using h₃
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h4
  have hn : ((t+1)*(1+p)) % 4 ≠ 0 := by
    rw [← hsum, show 2*(t+1)=2*t+1+1 by omega]
    exact fun h => h4 (Nat.dvd_of_mod_eq_zero h)
  have hpp : p%4=1 ∨ p%4=3 := by obtain ⟨v,hv⟩ := hpo; omega
  have hmult : ((t+1)*(1+p))%4 = (((t+1)%4)*((1+p)%4))%4 := Nat.mul_mod _ _ _
  rcases hpp with hz|hz
  · refine ⟨hz,?_⟩
    have htwo : (1+p)%4=2 := by omega
    rw [hmult,htwo] at hn
    omega
  · have hzero : (1+p)%4=0 := by omega
    simp [hmult,hzero] at hn

end OMA.R_oeis_a347878_R2.Arithmetic

namespace OMA.R_oeis_a347878_R2.Arithmetic

open Finset ArithmeticFunction

private theorem odd_of_dvd_odd {a b : ℕ} (h : a ∣ b) (hb : Odd b) : Odd a := by
  apply Nat.not_even_iff_odd.mp
  intro ha
  have hd := (even_iff_two_dvd.mp ha).trans h
  obtain ⟨k, hk⟩ := hb
  omega

private theorem geom_mod_two {p : ℕ} (hp : Odd p) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpmod : p % 2 = 1 := Nat.odd_iff.mp hp
    have hpown : p ^ n % 2 = 1 := by rw [Nat.pow_mod, hpmod, one_pow]; decide
    rw [sum_range_succ, Nat.add_mod, ih, hpown]
    simpa only [Nat.mod_mod] using (Nat.add_mod n 1 2).symm

private theorem two_pow_odd_exponents_dvd_sigma {r : ℕ} (hr : Odd r) :
    2 ^ (r.primeFactors.filter (fun p => Odd (r.factorization p))).card ∣ sigma 1 r := by
  have hr0 : r ≠ 0 := by obtain ⟨k, hk⟩ := hr; omega
  let E := r.primeFactors.filter (fun p => Odd (r.factorization p))
  let g (p : ℕ) := ∑ i ∈ range (r.factorization p + 1), p ^ i
  have h1 : (∏ _p ∈ E, 2) ∣ ∏ p ∈ E, g p := by
    apply prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hmem, ho⟩ := mem_filter.mp hp
    have hpo := odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hmem) hr
    rw [Nat.dvd_iff_mod_eq_zero, geom_mod_two hpo]
    obtain ⟨k, hk⟩ := ho
    omega
  have h2 := h1.trans (prod_dvd_prod_of_subset E r.primeFactors g (filter_subset _ _))
  have hprod : (∏ p ∈ r.primeFactors, g p) = sigma 1 r := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hr0]
    simp [g]
  simpa only [prod_const, hprod, E] using h2

private theorem square_of_even_exponents {r : ℕ} (hr0 : r ≠ 0)
    (hall : ∀ p ∈ r.primeFactors, Even (r.factorization p)) : IsSquare r := by
  refine ⟨∏ p ∈ r.primeFactors, p ^ (r.factorization p / 2), ?_⟩
  rw [← prod_mul_distrib]
  calc
    r = ∏ p ∈ r.primeFactors, p ^ r.factorization p :=
      Nat.prod_primeFactors_pow_factorization hr0
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      rw [← pow_add]
      congr 1
      obtain ⟨k, hk⟩ := hall p hp
      omega

theorem square_of_odd_sigma {r : ℕ} (hr : Odd r) (hs : Odd (sigma 1 r)) : IsSquare r := by
  have hr0 : r ≠ 0 := by obtain ⟨k, hk⟩ := hr; omega
  apply square_of_even_exponents hr0
  intro p hp
  by_contra h
  have hmem : p ∈ r.primeFactors.filter (fun q => Odd (r.factorization q)) :=
    mem_filter.mpr ⟨hp, Nat.not_even_iff_odd.mp h⟩
  have hne := (card_pos.mpr ⟨p, hmem⟩).ne'
  have hd : 2 ∣ sigma 1 r := (dvd_pow_self 2 hne).trans (two_pow_odd_exponents_dvd_sigma hr)
  obtain ⟨k, hk⟩ := hs
  omega

private theorem odd_sigma_of_even_exponents {r : ℕ} (hr : Odd r)
    (hall : ∀ p ∈ r.primeFactors, Even (r.factorization p)) : Odd (sigma 1 r) := by
  have hr0 : r ≠ 0 := by obtain ⟨k, hk⟩ := hr; omega
  have odd_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ s, Odd (f p)) :
      Odd (∏ p ∈ s, f p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [prod_insert hp]
      exact (h p (mem_insert_self _ _)).mul (ih (fun q hq => h q (mem_insert_of_mem hq)))
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hr0]
  simp only [mul_one]
  apply odd_prod
  intro p hp
  apply Nat.odd_iff.mpr
  rw [geom_mod_two (odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hp) hr)]
  obtain ⟨k, hk⟩ := hall p hp
  omega

private theorem euler_of_unique_odd_exponent {r p : ℕ} (hr : Odd r)
    (hp : p ∈ r.primeFactors) (hpm : p % 4 = 1) (hem : r.factorization p % 4 = 1)
    (hall : ∀ q ∈ r.primeFactors.erase p, Even (r.factorization q)) :
    ∃ t m : ℕ, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧ ¬ p ∣ m ∧ r = p ^ (4 * t + 1) * m ^ 2 := by
  have hr0 : r ≠ 0 := by obtain ⟨k, hk⟩ := hr; omega
  let T := r.primeFactors.erase p
  let m := ∏ q ∈ T, q ^ (r.factorization q / 2)
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hsplit : r = p ^ r.factorization p * m ^ 2 := by
    calc
      r = ∏ q ∈ insert p T, q ^ r.factorization q := by
        rw [show insert p T = r.primeFactors from insert_erase hp]
        exact Nat.prod_primeFactors_pow_factorization hr0
      _ = p ^ r.factorization p * m ^ 2 := by
        rw [prod_insert (show p ∉ T from notMem_erase _ _), pow_two, ← prod_mul_distrib]
        congr 1
        apply prod_congr rfl
        intro q hq
        rw [← pow_add]
        congr 1
        obtain ⟨k, hk⟩ := hall q hq
        omega
  have hodd : Odd m := odd_of_dvd_odd ⟨p ^ r.factorization p * m, hsplit.trans (by
    rw [pow_two]
    ac_rfl)⟩ hr
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hodd; omega
  have hmf : m.factorization p = 0 := by
    rw [show m = ∏ q ∈ T, q ^ (r.factorization q / 2) from rfl,
      Nat.factorization_prod_apply fun q hq =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).ne_zero]
    apply sum_eq_zero
    intro q hq
    rw [(Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).factorization_pow]
    exact Finsupp.single_eq_of_ne (ne_of_mem_erase hq).symm
  have hnd : ¬ p ∣ m := by
    intro hd
    have hle := (hpprime.dvd_iff_one_le_factorization hm0).mp hd
    omega
  refine ⟨r.factorization p / 4, m, hpprime, hpm, hodd, hnd, ?_⟩
  have he : r.factorization p = 4 * (r.factorization p / 4) + 1 := by omega
  exact hsplit.trans (by rw [← he])

theorem euler_of_sigma_mod_four
    (prime_power_exception : ∀ p e : ℕ, p.Prime → Odd p → Odd e → ¬ 4 ∣ sigma 1 (p ^ e) →
      p % 4 = 1 ∧ e % 4 = 1)
    {r : ℕ} (hr : Odd r) (hs : sigma 1 r % 4 = 2) :
    ∃ p t m : ℕ, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧ ¬ p ∣ m ∧ r = p ^ (4 * t + 1) * m ^ 2 := by
  classical
  have hr0 : r ≠ 0 := by obtain ⟨k, hk⟩ := hr; omega
  have h4 : ¬ 4 ∣ sigma 1 r := by omega
  let E := r.primeFactors.filter (fun p => Odd (r.factorization p))
  have hE := two_pow_odd_exponents_dvd_sigma hr
  change 2 ^ E.card ∣ _ at hE
  have hle : E.card ≤ 1 := by
    by_contra! h
    exact h4 ((pow_dvd_pow 2 (show 2 ≤ E.card by omega)).trans hE)
  have hpos : 0 < E.card := by
    by_contra! h
    have heven (p : ℕ) (hp : p ∈ r.primeFactors) : Even (r.factorization p) := by
      by_contra hn
      have hmem : p ∈ E := mem_filter.mpr ⟨hp, Nat.not_even_iff_odd.mp hn⟩
      have := card_pos.mpr ⟨p, hmem⟩
      omega
    obtain ⟨k, hk⟩ := odd_sigma_of_even_exponents hr heven
    omega
  obtain ⟨p, hpE⟩ := card_eq_one.mp (show E.card = 1 by omega)
  have hmem : p ∈ E := by simp [hpE]
  obtain ⟨hp, he⟩ := mem_filter.mp hmem
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hpo := odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hp) hr
  have hd : sigma 1 (p ^ r.factorization p) ∣ sigma 1 r := by
    rw [sigma_apply_prime_pow hpprime, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hr0]
    exact dvd_prod_of_mem _ hp
  obtain ⟨hpm, hem⟩ := prime_power_exception p (r.factorization p) hpprime hpo he
    (fun h => h4 (h.trans hd))
  have hall (q : ℕ) (hq : q ∈ r.primeFactors.erase p) : Even (r.factorization q) := by
    by_contra hn
    have hqE : q ∈ E := mem_filter.mpr ⟨mem_of_mem_erase hq, Nat.not_even_iff_odd.mp hn⟩
    exact ne_of_mem_erase hq (by simpa [hpE] using hqE)
  obtain ⟨t, m, hm⟩ := euler_of_unique_odd_exponent hr hp hpm hem hall
  exact ⟨p, t, m, hm⟩

theorem square_or_euler_of_not_four_dvd_sigma
    (prime_power_exception : ∀ p e : ℕ, p.Prime → Odd p → Odd e → ¬ 4 ∣ sigma 1 (p ^ e) →
      p % 4 = 1 ∧ e % 4 = 1)
    {r : ℕ} (hr : Odd r) (h4 : ¬ 4 ∣ sigma 1 r) :
    IsSquare r ∨ ∃ p t m : ℕ,
      p.Prime ∧ p % 4 = 1 ∧ Odd m ∧ ¬ p ∣ m ∧ r = p ^ (4 * t + 1) * m ^ 2 := by
  by_cases hs : Odd (sigma 1 r)
  · exact Or.inl (square_of_odd_sigma hr hs)
  · exact Or.inr (euler_of_sigma_mod_four prime_power_exception hr (by
      rw [Nat.odd_iff] at hs
      omega))

end OMA.R_oeis_a347878_R2.Arithmetic

namespace OMA.R_oeis_a347878_R2.Arithmetic

/-- The divisor sum of the square of a squarefree natural number is never 2 modulo 3. -/
theorem sqfree_sigma_square (m : ℕ) (hm : Squarefree m) :
    ArithmeticFunction.sigma 1 (m ^ 2) % 3 ≠ 2 := by
  revert hm
  refine Nat.recOnMul (motive := fun n =>
    Squarefree n → ArithmeticFunction.sigma 1 (n ^ 2) % 3 ≠ 2) ?_ ?_ ?_ ?_ m
  · simp
  · simp
  · intro p hp _
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp only [show (2 : ℕ) + 1 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_zero,
      pow_zero, pow_one, zero_add]
    have hpmod : p ≡ p % 3 [MOD 3] := (Nat.mod_mod p 3).symm
    have hsum : 1 + p + p ^ 2 ≡ 1 + p % 3 + (p % 3) ^ 2 [MOD 3] :=
      ((Nat.ModEq.refl 1).add hpmod).add (hpmod.pow 2)
    change (1 + p + p ^ 2) % 3 = _ at hsum
    rw [hsum]
    have hr : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> norm_num [hr]
  · intro a b ha hb hab
    obtain ⟨hc, hsa, hsb⟩ := Nat.squarefree_mul_iff.mp hab
    rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
      Nat.mul_mod]
    have hma : ArithmeticFunction.sigma 1 (a ^ 2) % 3 ≠ 2 := ha hsa
    have hmb : ArithmeticFunction.sigma 1 (b ^ 2) % 3 ≠ 2 := hb hsb
    have hra : ArithmeticFunction.sigma 1 (a ^ 2) % 3 = 0 ∨
        ArithmeticFunction.sigma 1 (a ^ 2) % 3 = 1 := by omega
    have hrb : ArithmeticFunction.sigma 1 (b ^ 2) % 3 = 0 ∨
        ArithmeticFunction.sigma 1 (b ^ 2) % 3 = 1 := by omega
    rcases hra with hra | hra <;> rcases hrb with hrb | hrb <;> norm_num [hra, hrb]

end OMA.R_oeis_a347878_R2.Arithmetic


namespace OMA.R_oeis_a347878_R2

open OMA.S_oeis_a347878 Arithmetic

def H1 : Prop :=
  ∀ r : ℕ, Odd r → ¬ Nat.Perfect r

def H2 : Prop :=
  ∀ m : ℕ, Odd m →
    arithDeriv (ArithmeticFunction.sigma 1 (m ^ 2)) ≠ m ^ 2 + 6 * m * arithDeriv m

def H3 : Prop :=
  ∀ m : ℕ, Odd m → ¬ Nat.Perfect (m ^ 2) → (3 ∣ m ∨ ¬ Squarefree m) →
    ArithmeticFunction.sigma 1 (m ^ 2) + 3 * arithDeriv (ArithmeticFunction.sigma 1 (m ^ 2)) ≠
      5 * m ^ 2 + 6 * arithDeriv (m ^ 2)

def H4 : Prop :=
  ∀ r p t m : ℕ, Odd r → ¬ Nat.Perfect r → p.Prime → p % 4 = 1 →
    Odd m → ¬ p ∣ m → r = p ^ (4 * t + 1) * m ^ 2 →
    ArithmeticFunction.sigma 1 r + 3 * arithDeriv (ArithmeticFunction.sigma 1 r) ≠
      5 * r + 6 * arithDeriv r

theorem main_excludes_twice_equation (h : type_of% @OMA.S_oeis_a347878.main)
    (r : ℕ) (hr : Odd r) :
    ArithmeticFunction.sigma 1 r + 3 * arithDeriv (ArithmeticFunction.sigma 1 r) ≠
      5 * r + 6 * arithDeriv r := by
  intro he
  have heq := (twice_equation r hr).mpr he
  have hpos := hr.pos
  have hev := (h (2 * r) ⟨by omega, heq⟩).2
  rw [heq] at hev
  exact Nat.not_even_iff_odd.mpr (rhs_twice_odd r hr) hev

theorem main_imp_conditions (h : type_of% @OMA.S_oeis_a347878.main) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨no_odd_perfect h, ?_, ?_, ?_⟩
  · intro m hm heq
    have hsq : arithDeriv (m ^ 2) = 2 * m * arithDeriv m := by
      rw [pow_two, deriv_mul]
      ring
    have hodd : Odd (m ^ 2) := hm.pow
    have hmem : inA342923 (m ^ 2) := ⟨hodd.pos, by
      change arithDeriv (ArithmeticFunction.sigma 1 (m ^ 2)) = _
      rw [heq, hsq]
      ring⟩
    have hev := (h (m ^ 2) hmem).2
    change Even (arithDeriv (ArithmeticFunction.sigma 1 (m ^ 2))) at hev
    rw [heq] at hev
    have hadd : Even (6 * m * arithDeriv m) := ⟨3 * m * arithDeriv m, by ring⟩
    exact Nat.not_even_iff_odd.mpr (hodd.add_even hadd) hev
  · intro m hm _ _
    exact main_excludes_twice_equation h (m ^ 2) hm.pow
  · intro r _ _ _ hr _ _ _ _ _ _
    exact main_excludes_twice_equation h r hr

end OMA.R_oeis_a347878_R2

namespace OMA.R_oeis_a347878_R2

open OMA.S_oeis_a347878 ArithmeticFunction Arithmetic

private theorem deriv_mul_comm (a b : ℕ) :
    arithDeriv (a * b) = a * arithDeriv b + b * arithDeriv a := by
  rw [deriv_mul]
  ac_rfl

private theorem even_deriv_of_four_dvd {n : ℕ} (hn : 4 ∣ n) : Even (arithDeriv n) := by
  obtain ⟨s, rfl⟩ := hn
  exact even_arithDeriv_four_mul deriv_mul_comm s

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a347878.main := by
  intro h1 h2 h3 h4 k hk
  refine ⟨hk.1, ?_⟩
  by_contra hnotEven
  have hodd := Nat.not_even_iff_odd.mp hnotEven
  have heq := hk.2
  by_cases hko : Odd k
  · have hnot4 : ¬ 4 ∣ sigma 1 k := by
      intro hd
      exact hnotEven (even_deriv_of_four_dvd hd)
    rcases square_or_euler_of_not_four_dvd_sigma prime_power_exception hko hnot4 with hsq |
      ⟨p, t, m, hp, _, _, _, he⟩
    · obtain ⟨m, hm⟩ := hsq
      have he : k = m ^ 2 := by simpa only [pow_two] using hm
      rw [he] at hko heq
      have hmo : Odd m := (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hko
      apply h2 m hmo
      change arithDeriv (sigma 1 (m ^ 2)) = _ at heq
      calc
        arithDeriv (sigma 1 (m ^ 2)) = m ^ 2 + 3 * arithDeriv (m ^ 2) := heq
        _ = m ^ 2 + 6 * m * arithDeriv m := by rw [pow_two, deriv_mul]; ring
    · rw [he] at hko
      have hexp : Odd (4 * t + 1) := ⟨2 * t, by omega⟩
      have hdo := odd_arithDeriv_prime_pow_mul_square deriv_mul_comm hp hexp hko
      rw [← he] at hko hdo
      rw [hk.2] at hodd
      obtain ⟨a, ha⟩ := hko
      obtain ⟨b, hb⟩ := hdo
      obtain ⟨c, hc⟩ := hodd
      omega
  · have hke : Even k := Nat.not_odd_iff_even.mp hko
    obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp hke
    by_cases hro : Odd r
    · have hperf := h1 r hro
      have htrans := (twice_equation r hro).mp heq
      have hnot4 : ¬ 4 ∣ sigma 1 r := by
        intro hd
        have hds := even_deriv_of_four_dvd hd
        obtain ⟨a, ha⟩ := hd
        obtain ⟨b, hb⟩ := hds
        obtain ⟨c, hc⟩ := hro
        omega
      rcases square_or_euler_of_not_four_dvd_sigma prime_power_exception hro hnot4 with hsq |
        ⟨p, t, m, hp, hpm, hmo, hnd, he⟩
      · obtain ⟨m, hm⟩ := hsq
        have he : r = m ^ 2 := by simpa only [pow_two] using hm
        rw [he] at hro hperf htrans
        have hmo : Odd m := (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hro
        have hrestrict : 3 ∣ m ∨ ¬ Squarefree m := by
          by_contra hn
          push Not at hn
          have hsmod := sqfree_sigma_square m hn.2
          have hm3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
          have hsquare : m ^ 2 % 3 = 1 := by
            rw [Nat.pow_mod]
            rcases hm3 with hm3 | hm3 <;> norm_num [hm3]
          have hright : (5 * m ^ 2) % 3 = 2 := by
            rw [Nat.mul_mod, hsquare]
          exact hsmod (by omega)
        exact h3 m hmo hperf hrestrict htrans
      · exact h4 r p t m hro hperf hp hpm hmo hnd he htrans
    · have hre : Even r := Nat.not_odd_iff_even.mp hro
      obtain ⟨s, rfl⟩ := even_iff_two_dvd.mp hre
      have hdo : Even (arithDeriv (2 * (2 * s))) :=
        even_deriv_of_four_dvd ⟨s, by omega⟩
      rw [heq] at hodd
      obtain ⟨a, ha⟩ := hdo
      obtain ⟨b, hb⟩ := hodd
      omega

end OMA.R_oeis_a347878_R2

namespace OMA.R_oeis_a347878_R2

theorem inclusion_iff : (type_of% @OMA.S_oeis_a347878.main) ↔ H1 ∧ H2 ∧ H3 ∧ H4 :=
  ⟨main_imp_conditions, fun ⟨h₁, h₂, h₃, h₄⟩ => main h₁ h₂ h₃ h₄⟩

end OMA.R_oeis_a347878_R2
