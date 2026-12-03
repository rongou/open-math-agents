import OMAReductions.R_oeis_a248029_R1
import Mathlib

/-! An odd potential exception must have many distinct prime factors. The bound
uses both the two-adic divisibility of the divisor sum and the least prime
factor. Each prime at odd multiplicity contributes a factor of two. -/

namespace OMA.R_oeis_a248029_R1_H1_R1


private lemma geom_identity (p e : ℕ) :
    (∑ i ∈ Finset.range (e+1), p^i) * p + 1 = (∑ i ∈ Finset.range (e+1), p^i) + p^(e+1) := by
  induction e with
  | zero => simp [ Nat.add_comm]
  | succ e ih =>
    have step : (∑ i ∈ Finset.range ((e+1)+1), p^i) = (∑ i ∈ Finset.range (e+1), p^i) + p^(e+1) := Finset.sum_range_succ _ _
    rw [step, pow_succ p (e+1)]
    nlinarith only [ih]

private lemma one_factor (p e c : ℕ) (hp : 2*c+3 ≤ p) :
    (2*c+1) * (∑ i ∈ Finset.range (e+1), p^i) ^ 2 ≤ (2*c+3) * (p^e)^2 := by
  let G := (∑ i ∈ Finset.range (e+1), p^i)
  let X := p^e
  have hGX : X ≤ G := Finset.single_le_sum (f := fun i : ℕ => p^i)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))
  have id := geom_identity p e
  rw [pow_succ] at id
  change G*p+1 = G+X*p at id
  have linear : (2*c+2)*G ≤ (2*c+3)*X := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hGX
    rw [hv] at id ⊢
    nlinarith only [id, Nat.mul_le_mul_right v hp]
  have sq := Nat.pow_le_pow_left linear 2
  have coeff : (2*c+1)*(2*c+3) ≤ (2*c+2)^2 := by nlinarith
  have h := Nat.mul_le_mul_right (G^2) coeff
  have combined : (2*c+1)*G^2*(2*c+3) ≤ (2*c+3)*X^2*(2*c+3) := by
    nlinarith only [sq,h]
  exact Nat.le_of_mul_le_mul_right combined (by omega)

private lemma product_bound (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ)
    (ho : ∀ p ∈ s, Odd p ∧ 2*t+3 ≤ p) :
    (2*t+1)*(∏ p ∈ s, (∑ i ∈ Finset.range ((e p)+1), p^i))^2 ≤
      (2*(s.card+t)+1)*(∏ p ∈ s, p^(e p))^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have pn : p ∉ s := fun h => (hmax p h).false
    have hS := fun q (h : q ∈ s) => ho q (Finset.mem_insert_of_mem h)
    have hP := ho p (Finset.mem_insert_self _ _)
    have card : s.card ≤ p/2-1-t := by
      have m : s.card ≤ (Finset.range (p/2-1-t)).card := by
        apply Finset.card_le_card_of_injOn (fun q : ℕ => q/2-1-t)
        · intro q hq
          have lt := hmax q hq
          obtain ⟨⟨i, hi⟩,lo⟩ := hS q hq
          obtain ⟨j,hj⟩ := hP.1
          apply Finset.mem_range.mpr
          change q/2-1-t < p/2-1-t
          omega
        · intro q hq r hr eq
          obtain ⟨⟨i, hi⟩,lo⟩ := hS q hq
          obtain ⟨⟨j, hj⟩,lo'⟩ := hS r hr
          change q/2-1-t = r/2-1-t at eq
          omega
      simpa using m
    obtain ⟨j,hj⟩ := hP.1
    have primeBound := one_factor p (e p) (s.card+t) (by omega)
    have old := ih hS
    simp only [Finset.prod_insert pn, Finset.card_insert_of_notMem pn, mul_pow]
    calc
      _ = (∑ i ∈ Finset.range ((e p)+1), p^i)^2*((2*t+1)*(∏ q ∈ s, (∑ i ∈ Finset.range ((e q)+1), q^i))^2) := by ring
      _ ≤ (∑ i ∈ Finset.range ((e p)+1), p^i)^2*((2*(s.card+t)+1)*(∏ q ∈ s, q^(e q))^2) :=
        Nat.mul_le_mul_left _ old
      _ = ((2*(s.card+t)+1)*(∑ i ∈ Finset.range ((e p)+1), p^i)^2)*(∏ q ∈ s, q^(e q))^2 := by ring
      _ ≤ ((2*(s.card+t)+3)*(p^e p)^2)*(∏ q ∈ s, q^(e q))^2 :=
        Nat.mul_le_mul_right _ primeBound
      _ = _ := by ring

theorem divisor_sum_bound (n t : ℕ) (ho : Odd n)
    (least : ∀ p ∈ n.primeFactors, 2*t+3 ≤ p) :
    (2*t+1)*(∑ d ∈ n.divisors, d)^2 ≤ (2*(n.primeFactors.card+t)+1)*n^2 := by
  have hn : n ≠ 0 := by obtain ⟨j,hj⟩ := ho; omega
  have h := product_bound n.primeFactors n.factorization t (by
    intro p hp
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have ne : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat dvd
    exact ⟨prime.odd_of_ne_two ne, least p hp⟩)
  rw [Nat.sum_divisors hn]
  conv_rhs => rhs; rw [Nat.prod_primeFactors_pow_factorization hn]
  exact h


private lemma halve_to_interval (n k z : ℕ) (above : n < z) (hd : 2^k ∣ z)
    (bound : z ≤ 2^(k+1)*n) : ∃ d, d ∣ z ∧ n < d ∧ d ≤ 2*n := by
  induction k generalizing z with
  | zero =>
    exact ⟨z, dvd_refl _, above, by simpa using bound⟩
  | succ k ih =>
    by_cases fits : z ≤ 2*n
    · exact ⟨z, dvd_refl _, above, fits⟩
    obtain ⟨a, ha⟩ := hd
    let y := 2^k*a
    have hz : z = 2*y := by rw [ha, pow_succ]; dsimp [y]; ring
    have lim : 2^(k+1+1)*n = 2*(2^(k+1)*n) := by rw [pow_succ 2 (k+1)]; ring
    obtain ⟨d,hD,lower,upper⟩ := ih y (by omega) ⟨a,rfl⟩ (by omega)
    exact ⟨d,hD.trans ⟨2,by omega⟩,lower,upper⟩

private lemma multiplicity_even (p c : ℕ) (hp : Odd p) : Even ((∑ i ∈ Finset.range ((2*c+1)+1), p^i)) := by
  have pair (i : ℕ) : Even (p^i+p^(i+1)) := (hp.pow (n:=i)).add_odd (hp.pow (n:=i+1))
  induction c with
  | zero => simpa [Finset.sum_range_succ] using pair 0
  | succ c ih =>
    have eq : 2*(c+1)+1 = (2*c+1)+1+1 := by omega
    rw [eq]
    have h : (∑ i ∈ Finset.range ((2*c+1+1+1)+1), p^i) = (∑ i ∈ Finset.range ((2*c+1)+1), p^i)+(p^(2*c+1+1)+p^(2*c+1+1+1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n:=2*c+1+1)]
      ring
    rw [h]
    exact ih.add (pair _)

theorem powers_of_two (n : ℕ) (ho : Odd n) :
    2^(n.primeFactors.filter (fun p => Odd (n.factorization p))).card ∣ ∑ d ∈ n.divisors, d := by
  classical
  have hn : n ≠ 0 := by obtain ⟨a,ha⟩ := ho; omega
  rw [Nat.sum_divisors hn]
  let s := n.primeFactors.filter (fun p => Odd (n.factorization p))
  have hh : (∏ p ∈ s, (2:ℕ)) ∣ ∏ p ∈ s, (∑ i ∈ Finset.range ((n.factorization p)+1), p^i) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p h
    obtain ⟨mem, c, hc⟩ := Finset.mem_filter.mp h
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp mem
    have op := prime.odd_of_ne_two (fun he => ho.not_two_dvd_nat (he ▸ dvd))
    rw [hc]
    exact even_iff_two_dvd.mp (multiplicity_even p c op)
  have tail := Finset.prod_dvd_prod_of_subset s n.primeFactors (f := fun p => (∑ i ∈ Finset.range ((n.factorization p)+1), p^i))
    (Finset.filter_subset (fun p => Odd (n.factorization p)) n.primeFactors)
  simpa [s] using hh.trans tail

private lemma residual_bound (n k t : ℕ) (hn : 1 < n) (ho : Odd n)
    (div : 2^k ∣ ∑ d ∈ n.divisors, d) (least : ∀ p ∈ n.primeFactors, 2*t+3 ≤ p)
    (miss : ¬ ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ d ∈ n.divisors, d)) :
    (2*t+1)*(2^(k+1))^2 < 2*(n.primeFactors.card+t)+1 := by
  have above : n < ∑ d ∈ n.divisors, d := by
    have pos := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have large : 2^(k+1)*n < ∑ d ∈ n.divisors, d := by
    by_contra! le
    obtain ⟨d,hd,lo,hi⟩ := halve_to_interval n k _ above div le
    apply miss
    refine ⟨d-n,by omega,by omega,?_⟩
    rw [Nat.sub_add_cancel lo.le]
    exact dvd_mul_of_dvd_right hd _
  have sq := Nat.pow_lt_pow_left large (by decide : (2:ℕ) ≠ 0)
  have next := Nat.mul_lt_mul_of_pos_left sq (by omega : 0 < 2*t+1)
  have upper := divisor_sum_bound n t ho least
  by_contra! le
  have low := Nat.mul_le_mul_right (n^2) le
  rw [mul_pow] at next
  nlinarith only [next, upper, low]


/-- Odd divisor sum under the quantitative prime-factor restriction. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n →
    Odd (∑ d ∈ n.divisors, d) →
    (∀ k t : ℕ, 2^k ∣ (∑ d ∈ n.divisors, d) →
      (∀ p ∈ n.primeFactors, 2*t+3 ≤ p) →
      (2*t+1)*(2^(k+1))^2 < 2*(n.primeFactors.card+t)+1) →
    (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t → 2*b < (∑ j ∈ b.divisors, j)) ∧
    (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧
    (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) → u+1 < d → 2*u < d) ∧
    (∀ d : ℕ, d ∣ 2*(∑ j ∈ n.divisors, j) → n+2 < d → 2*n < d) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ j ∈ n.divisors, j)

/-- Even divisor sum under the quantitative prime-factor restriction. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n →
    Even (∑ d ∈ n.divisors, d) → 8 ≤ n.primeFactors.card →
    (∀ k t : ℕ, 2^k ∣ (∑ d ∈ n.divisors, d) →
      (∀ p ∈ n.primeFactors, 2*t+3 ≤ p) →
      (2*t+1)*(2^(k+1))^2 < 2*(n.primeFactors.card+t)+1) →
    (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t → 2*b < (∑ j ∈ b.divisors, j)) ∧
    (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧
    (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) → u+1 < d → 2*u < d) ∧
    (∀ d : ℕ, d ∣ 2*(∑ j ∈ n.divisors, j) → n+2 < d → 2*n < d) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ j ∈ n.divisors, j)

theorem main : H1 → H2 → OMA.R_oeis_a248029_R1.H1 := by
  intro hOdd hEven n hn ho previous
  by_cases found : ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ d ∈ n.divisors, d)
  · exact found
  have bound := fun k t div least => residual_bound n k t hn ho div least found
  rcases Nat.even_or_odd (∑ d ∈ n.divisors, d) with hs | hs
  · have div : 2^1 ∣ ∑ d ∈ n.divisors, d := by simpa using hs.two_dvd
    have h := residual_bound n 1 0 hn ho div (by
      intro p hp
      obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
      have ne : p ≠ 2 := fun he => ho.not_two_dvd_nat (he ▸ dvd)
      have := prime.two_le
      omega) found
    exact hEven n hn ho hs (by omega) bound previous
  · exact hOdd n hn ho hs bound previous

end OMA.R_oeis_a248029_R1_H1_R1
