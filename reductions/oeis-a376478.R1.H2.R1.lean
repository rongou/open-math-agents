import OMAReductions.R_oeis_a376478_R1

/-!
# Necessary prime factors for an odd solution of Graham's divisor-sum equation

Writing an odd input as k = 3^a m with 3 coprime to m transforms the equation into
m = 1 + (3^(a+1)-1) s(m), where s(m) is its proper-divisor sum. Each prime q
dividing a nontrivial m must exceed 3^(a+1), by comparing s(m) with m/q.
A single prime power m would force q = 3^(a+1) by the geometric sum formula.

When 3 is absent, two distinct primes p < q are at least 5 and 7.
The geometric sum bounds give 24 σ(k) < 35 k, which contradicts the
required 2 σ(k) + 1 = 3 k. Thus all odd counterexamples must have at
least three distinct prime divisors.

Credit: @drobison00
-/
namespace OMA.R_oeis_a376478_R1_H2_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def aliquot (m : ℕ) := ∑ d ∈ m.properDivisors, d

private theorem sigma_eq (m : ℕ) (hm : 0 < m) : σ 1 m = aliquot m + m := by
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hm.ne', sum_insert Nat.self_notMem_properDivisors]
  exact Nat.add_comm _ _

private theorem prime_power_sum {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p-1) * aliquot (p^e) + 1 = p ^ e := by
  have h := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_le, ← sigma_one_apply_prime_pow hp, pow_succ,
    sigma_eq _ (pow_pos hp.pos e)] at h
  have hh := Nat.sub_add_cancel hp.one_le
  nlinarith [congrArg (fun x : ℕ => p^e * x) hh]

private theorem bound {p : ℕ} (hp : p.Prime) (e t : ℕ) (ht : t < p) :
    t * σ 1 (p^e) < (t+1) * p^e := by
  rw [sigma_eq _ (pow_pos hp.pos e)]
  have h := Nat.mul_le_mul_right (aliquot (p^e)) (show t ≤ p-1 by omega)
  have eq := prime_power_sum hp e
  nlinarith

private theorem small_support {m : ℕ} (hm : 1 < m) (hc : m.primeFactors.card ≤ 1) :
    ∃ p e : ℕ, p ∈ m.primeFactors ∧ m = p^e := by
  have hn : m ≠ 0 := by omega
  have hpos := (Nat.nonempty_primeFactors.mpr (by omega : 1 < m)).card_pos
  obtain ⟨p, hs⟩ := card_eq_one.mp (show m.primeFactors.card = 1 by omega)
  refine ⟨p, m.factorization p, hs ▸ mem_singleton_self p, ?_⟩
  have h := Nat.prod_primeFactors_pow_factorization hn
  simpa [hs] using h

private theorem two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (a b : ℕ) (hs : 12 < p^a*q^b) :
    2 * σ 1 (p^a*q^b) + 1 < 3 * (p^a*q^b) := by
  have hq7 : 7 ≤ q := by
    have := hq.eq_two_or_odd
    omega
  have hp' := bound hp a 4 (by omega)
  have hq' := bound hq b 6 (by omega)
  have hprod := Nat.mul_le_mul hp'.le hq'.le
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow a b)]
  nlinarith

private theorem coprime_three_support {m : ℕ} (hm : 1 < m) (hodd : Odd m) (h3 : ¬3 ∣ m)
    (heq : 2 * σ 1 m + 1 = 3 * m) : 3 ≤ m.primeFactors.card := by
  have size {p : ℕ} (hp : p ∈ m.primeFactors) : 5 ≤ p := by
    have h := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by rintro rfl; exact hodd.not_two_dvd_nat hd
    have h3' : p ≠ 3 := by rintro rfl; exact h3 hd
    have := h.eq_two_or_odd
    have := h.two_le
    omega
  by_contra! hc
  by_cases hl : m.primeFactors.card ≤ 1
  · obtain ⟨p,e,hp,hm'⟩ := small_support hm hl
    have hh := bound (Nat.prime_of_mem_primeFactors hp) e 4 (by have := size hp; omega)
    rw [← hm'] at hh
    omega
  obtain ⟨p,q,hpq,hs⟩ := card_eq_two.mp (show m.primeFactors.card = 2 by omega)
  have pm : p ∈ m.primeFactors := by simp [hs]
  have qm : q ∈ m.primeFactors := by simp [hs]
  have hprod := Nat.prod_primeFactors_pow_factorization (show m ≠ 0 by omega)
  rw [hs, prod_insert (by simpa using hpq), prod_singleton] at hprod
  have hdiv : p*q ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors pm) (Nat.prime_of_mem_primeFactors qm)).mpr hpq)
    (Nat.dvd_of_mem_primeFactors pm) (Nat.dvd_of_mem_primeFactors qm)
  have hbig := Nat.le_of_dvd (show 0 < m by omega) hdiv
  have hm12 : 12 < m := by nlinarith [Nat.mul_le_mul (size pm) (size qm)]
  rcases lt_or_gt_of_ne hpq with hl | hl
  · have h := two_primes (Nat.prime_of_mem_primeFactors pm) (Nat.prime_of_mem_primeFactors qm)
      (size pm) hl (m.factorization p) (m.factorization q) (by rwa [← hprod])
    rw [← hprod] at h
    omega
  · rw [mul_comm] at hprod
    have h := two_primes (Nat.prime_of_mem_primeFactors qm) (Nat.prime_of_mem_primeFactors pm)
      (size qm) hl (m.factorization q) (m.factorization p) (by rwa [← hprod])
    rw [← hprod] at h
    omega

private theorem stripped {a m : ℕ} (hm : 1 < m) (hcop : ¬3 ∣ m)
    (heq : 2 * σ 1 (3^a*m) + 1 = 3 * (3^a*m)) :
    (3*3^a-1)*aliquot m + 1 = m ∧
    (∀ q ∈ m.primeFactors, 3*3^a < q) ∧ 2 ≤ m.primeFactors.card := by
  let B := 3*3^a-1
  have hb : B+1 = 3*3^a := by dsimp [B]; have := Nat.one_le_pow a 3 (by decide); omega
  have ht : 2 * σ 1 (3^a) = B := by
    have h := prime_power_sum Nat.prime_three a
    rw [sigma_eq _ (by positivity)]
    dsimp [B]
    omega
  have hprod := (Nat.prime_three.coprime_iff_not_dvd.mpr hcop).pow_left a
  rw [isMultiplicative_sigma.map_mul_of_coprime hprod, ← mul_assoc, ht,
    sigma_eq m (by omega)] at heq
  have he : B*aliquot m + 1 = m := by
    nlinarith [congrArg (fun z : ℕ => z * m) hb]
  have lower (q : ℕ) (hq : q ∈ m.primeFactors) : 3*3^a < q := by
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hd' : m / q ∈ m.properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self (by omega) hq'.one_lt⟩
    have hle : m/q ≤ aliquot m := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd'
    have hgt : B < q := by
      by_contra! hk
      have h := Nat.mul_le_mul hk hle
      rw [Nat.mul_comm q, Nat.div_mul_cancel hd] at h
      omega
    have hne : q ≠ 3*3^a := by rintro h; rw [h] at hd; exact hcop ((dvd_mul_right _ _).trans hd)
    omega
  refine ⟨he, lower, ?_⟩
  by_contra! hc
  obtain ⟨q,e,hq,hm'⟩ := small_support hm (by omega)
  have h := prime_power_sum (Nat.prime_of_mem_primeFactors hq) e
  rw [← hm'] at h
  have hpos : 0 < aliquot m := by
    by_contra! h0
    have hzero : aliquot m = 0 := by omega
    rw [hzero, mul_zero, zero_add] at he
    omega
  have := Nat.mul_lt_mul_of_pos_right (show B < q - 1 by have := lower _ hq; omega) hpos
  omega

/-- With 3 absent, at least three distinct primes are necessary. -/
def H1 : Prop := ∀ m : ℕ, 1 < m → Odd m → ¬3 ∣ m → 3 ≤ m.primeFactors.card →
    2 * σ 1 m + 1 ≠ 3*m

/-- With a positive 3-adic valuation, the remaining cofactor has at least two
prime divisors, each strictly larger than the next power of 3. -/
def H2 : Prop := ∀ a m : ℕ, 0 < a → 1 < m → Odd m → ¬3 ∣ m →
    2 ≤ m.primeFactors.card → (∀ q ∈ m.primeFactors, 3*3^a < q) →
    (3*3^a-1)*(∑ d ∈ m.properDivisors, d) + 1 ≠ m

theorem main : H1 → H2 → OMA.R_oeis_a376478_R1.H2 := by
  intro h1 h2 k hk ho hs
  have eq : 2 * σ 1 k + 1 = 3*k := by
    rw [hs]
    have := Nat.odd_iff.mp ho
    omega
  by_cases hk1 : k = 1
  · exact Or.inl hk1
  obtain ⟨a,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' 3 (by decide)
  by_cases ha : a = 0
  · subst a
    simp only [pow_zero, one_mul] at hk hk1 ho eq
    exact False.elim (h1 m (by omega) ho hm (coprime_three_support (by omega) ho hm eq) eq)
  by_cases hm1 : m = 1
  · exact Or.inr ⟨a, by omega, by simp [hm1]⟩
  have hmm : 1 < m := by
    by_contra! ht
    have : m = 0 := by omega
    simp [this] at hk
  obtain ⟨he, hl, hc⟩ := stripped hmm hm eq
  exact False.elim (h2 a m (by omega) hmm (Nat.odd_mul.mp ho).2 hm hc hl he)

end OMA.R_oeis_a376478_R1_H2_R1
