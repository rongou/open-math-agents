import OMAStatements.S_oeis_a388020

namespace OMA.R_oeis_a388020_R2

open Finset OMA.S_oeis_a388020


theorem sigma_prime_mul_le (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    sigma (p*k) ≤ (p+1) * sigma k := by
  let scaled := k.divisors.image (p * ·)
  have cover : (p*k).divisors ⊆ k.divisors ∪ scaled := by
    intro d hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    have hb' : b ∈ k.divisors := Nat.mem_divisors.mpr ⟨hb,hk⟩
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl
    · simpa using Or.inl (b := b ∈ scaled) hb'
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨b,hb',rfl⟩))
  have hs : ∑ d ∈ scaled, d = p * sigma k := by
    rw [show scaled = k.divisors.image (p * ·) from rfl, Finset.sum_image]
    · simp [sigma, Finset.mul_sum]
    · exact (mul_right_injective₀ hp.ne_zero).injOn
  calc
    sigma (p*k) ≤ ∑ d ∈ k.divisors ∪ scaled, d := Finset.sum_le_sum_of_subset cover
    _ ≤ (∑ d ∈ k.divisors, d) + ∑ d ∈ scaled, d := by
      have H := Finset.sum_union_inter (s₁ := k.divisors) (s₂ := scaled) (f := fun d : ℕ => d)
      omega
    _ = (p+1) * sigma k := by rw [hs, add_mul, one_mul, add_comm]; rfl

theorem sigma_mul_strict (a k : ℕ) (ha : 0 < a) (hk : 1 < k) :
    k * sigma a < sigma (k*a) := by
  let scaled := a.divisors.image (k*·)
  have hh : 1 ∉ scaled := by
    intro h
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp h
    have : k = 1 := (mul_eq_one.mp hz).1
    omega
  have sub : insert 1 scaled ⊆ (k*a).divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | h
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by positivity⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.mem_divisors.mp hz).1,by positivity⟩
  have hsum : ∑ d ∈ scaled, d = k * sigma a := by
    rw [show scaled = a.divisors.image (k*·) from rfl, Finset.sum_image]
    · simp [sigma, Finset.mul_sum]
    · exact (mul_right_injective₀ (by omega : k ≠ 0)).injOn
  have H := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) sub
  rw [Finset.sum_insert hh, hsum] at H
  exact lt_of_lt_of_le (by omega : k * sigma a < 1 + k * sigma a) H

theorem sigma_twice {m : ℕ} (hm : Odd m) : sigma (2*m) = 3 * sigma m := by
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  simp only [sigma, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [h2]

private theorem odd_primitive_lt_three {m : ℕ} (hm : Odd m) (hab : 2*m < sigma m)
    (hprop : ∀ d ∈ m.properDivisors, sigma d ≤ 2*d) : sigma m < 3*m := by
  have h₁ : m ≠ 1 := by rintro rfl; norm_num [sigma] at hab
  have h₀ : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h₁
  subst m
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun e => h₀ (by simp [e]))
  have hpk : k ∈ (p*k).properDivisors := by
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by nlinarith [hp.two_le]⟩
  have hkSum := hprop k hpk
  have hp3 : 3 ≤ p := by
    by_contra! hp'
    have h2 : p = 2 := by have := hp.two_le; omega
    subst p
    have := hm.not_two_dvd_nat (dvd_mul_right 2 k)
    contradiction
  calc
    sigma (p*k) ≤ (p+1) * sigma k := sigma_prime_mul_le p k hp hkpos.ne'
    _ ≤ (p+1)*(2*k) := Nat.mul_le_mul_left _ hkSum
    _ < 3*(p*k) := by nlinarith [Nat.mul_le_mul_right k hp3]

private theorem strict_divisors_of_perfect {m : ℕ} (hm : Nat.Perfect m)
    {d : ℕ} (hd : d ∈ m.properDivisors) : sigma d < 2*d := by
  obtain ⟨hdvd,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hpos : 0 < m := by omega
  have hsum : sigma m = 2*m := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hm
  obtain ⟨k,hk⟩ := hdvd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Dvd.intro k hk.symm) hpos
  have hk' : 1 < k := by
    by_contra! h
    interval_cases k <;> simp_all
  have hbound := sigma_mul_strict d k hdpos hk'
  rw [Nat.mul_comm k d, ← hk, hsum, hk] at hbound
  by_contra! h
  nlinarith [Nat.mul_le_mul_left k h]

private theorem threshold_twice {m : ℕ} (hm : Odd m) (hm3 : sigma m < 3*m)
    (hs : 2*m ≤ sigma m) (hproper : ∀ d ∈ m.properDivisors, sigma d < 2*d) :
    inA388020 (2*m) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨j,hj⟩ := hm; omega
  · rw [sigma_twice hm]; omega
  · intro d hd
    obtain ⟨hdvd,hlt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
    have hmpos : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
    have hbpos := Nat.pos_of_dvd_of_pos hb hmpos
    rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl
    · simp only [one_mul] at *
      rcases (Nat.le_of_dvd hmpos hb).eq_or_lt with rfl | hb'
      · exact hm3
      · have := hproper b (Nat.mem_properDivisors.mpr ⟨hb,hb'⟩)
        omega
    · have hlt' : b < m := by omega
      have := hproper b (Nat.mem_properDivisors.mpr ⟨hb,hlt'⟩)
      rw [sigma_twice (hm.of_dvd_nat hb)]; omega

theorem identity_iff_no_odd_perfect :
    (∀ n, inA388020 n ↔ ∃ m, inA006038 m ∧ n = 2*m) ↔
      ∀ m : ℕ, Odd m → ¬ Nat.Perfect m := by
  constructor
  · intro he m hm hp
    have hmpos : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
    have hs : sigma m = 2*m := (Nat.perfect_iff_sum_divisors_eq_two_mul hmpos).mp hp
    have ht := threshold_twice hm (by omega) hs.ge (fun _ hd => strict_divisors_of_perfect hp hd)
    obtain ⟨m',hprim,eqn⟩ := (he _).mp ht
    have : m' = m := by omega
    subst m'
    have hh := hprim.2.1
    omega
  · intro noPerfect n
    constructor
    · rintro ⟨hmod,hs,hproper⟩
      let m := n / 2
      have en : n = 2*m := by dsimp [m]; omega
      have hm : Odd m := by exact ⟨m/2, by dsimp [m]; omega⟩
      have hmpos : 0 < m := by omega
      rw [en, sigma_twice hm] at hs
      have hnperf := noPerfect m hm
      have hne : sigma m ≠ 2*m := fun e => hnperf ((Nat.perfect_iff_sum_divisors_eq_two_mul hmpos).mpr e)
      refine ⟨m, ⟨hm,by omega,?_⟩,en⟩
      intro d hd
      obtain ⟨hdiv,hdlt⟩ := Nat.mem_properDivisors.mp hd
      have hmem : 2*d ∈ n.properDivisors := by
        rw [en]; exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left 2 hdiv,by omega⟩
      have h := hproper (2*d) hmem
      rw [sigma_twice (hm.of_dvd_nat hdiv)] at h
      omega
    · rintro ⟨m,⟨hm,hs,hproper⟩,rfl⟩
      apply threshold_twice hm (odd_primitive_lt_three hm hs hproper) hs.le
      intro d hd
      obtain ⟨hdiv,_⟩ := Nat.mem_properDivisors.mp hd
      have hod := hm.of_dvd_nat hdiv
      have hdpos : 0 < d := by obtain ⟨j,hj⟩ := hod; omega
      have hh := hproper d hd
      have hp := noPerfect d hod
      have hne : sigma d ≠ 2*d := fun e => hp ((Nat.perfect_iff_sum_divisors_eq_two_mul hdpos).mpr e)
      omega


-- Euler-form proof adapted from proofs/mse-468037.R1.H1.lean, contributions
-- recorded in upstream PRs 26760 and 28917; version 42097c8e05, Apache-2.0.
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- The geometric sum `1 + p + ⋯ + p^a` modulo 4 for odd `p`. -/
theorem geom_mod4 (p : ℕ) (a : ℕ) :
    (p % 4 = 1 → (∑ i ∈ range (a + 1), p ^ i) % 4 = (a + 1) % 4) ∧
    (p % 4 = 3 → (∑ i ∈ range (a + 1), p ^ i) % 4 = if a % 2 = 0 then 1 else 0) := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨ih1, ih3⟩ := ih
    constructor
    · intro hp
      rw [Finset.sum_range_succ, Nat.add_mod, ih1 hp, Nat.pow_mod, hp, one_pow]
      omega
    · intro hp
      rw [Finset.sum_range_succ, Nat.add_mod, ih3 hp, Nat.pow_mod, hp]
      rcases Nat.even_or_odd (a + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have h9 : 3 ^ (a + 1) % 4 = 1 := by
          rw [ht, ← two_mul, pow_mul, Nat.pow_mod]; norm_num
        rw [h9]; split_ifs <;> omega
      · have h9 : 3 ^ (a + 1) % 4 = 3 := by
          rw [ht, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
        rw [h9]; split_ifs <;> omega

/-- The Euler-form claim for odd `n`, proved over coprime factorizations. -/
theorem euler_prime_pow (p a : ℕ) (hp : p.Prime) (ha : 0 < a) : (Odd (p ^ a) →
    (σ 1 (p ^ a) % 2 = 1 → ∃ m, (p ^ a) = m ^ 2) ∧
    (σ 1 (p ^ a) % 4 = 2 → ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ q.Coprime m ∧
      (p ^ a) = q ^ k * m ^ 2)) := by
  intro hodd
  have hpo : Odd p := (Nat.odd_pow_iff ha.ne').mp hodd
  rw [sigma_one_apply_prime_pow hp]
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨t, ht⟩ := hpo; omega
  obtain ⟨g1, g3⟩ := geom_mod4 p a
  constructor
  · intro h2
    have hae : a % 2 = 0 := by
      rcases h4 with h | h
      · have := g1 h; omega
      · have := g3 h; split_ifs at this <;> omega
    exact ⟨p ^ (a / 2), by rw [← pow_mul]; congr 1; omega⟩
  · intro h2
    rcases h4 with h | h
    · have := g1 h
      exact ⟨p, a, 1, hp, h, by omega, Nat.coprime_one_right p, by simp⟩
    · have := g3 h; split_ifs at this <;> omega

theorem euler_mul (a b : ℕ) (hab : a.Coprime b) (ha : (Odd a →
    (σ 1 a % 2 = 1 → ∃ m, a = m ^ 2) ∧
    (σ 1 a % 4 = 2 → ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ q.Coprime m ∧
      a = q ^ k * m ^ 2))) (hb : (Odd b →
    (σ 1 b % 2 = 1 → ∃ m, b = m ^ 2) ∧
    (σ 1 b % 4 = 2 → ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ q.Coprime m ∧
      b = q ^ k * m ^ 2))) :
    (Odd (a * b) →
    (σ 1 (a * b) % 2 = 1 → ∃ m, (a * b) = m ^ 2) ∧
    (σ 1 (a * b) % 4 = 2 → ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ q.Coprime m ∧
      (a * b) = q ^ k * m ^ 2)) := by
  intro hodd
  have hao : Odd a := Nat.Odd.of_mul_left hodd
  have hbo : Odd b := Nat.Odd.of_mul_right hodd
  obtain ⟨a1, a2⟩ := ha hao
  obtain ⟨b1, b2⟩ := hb hbo
  rw [isMultiplicative_sigma.map_mul_of_coprime hab]
  constructor
  · intro h
    obtain ⟨hsa, hsb⟩ := Nat.odd_mul.mp (Nat.odd_iff.mpr h)
    obtain ⟨m, rfl⟩ := a1 (Nat.odd_iff.mp hsa)
    obtain ⟨m', rfl⟩ := b1 (Nat.odd_iff.mp hsb)
    exact ⟨m * m', by ring⟩
  · intro h
    have hm : (σ 1 a % 4 = 2 ∧ σ 1 b % 2 = 1) ∨ (σ 1 a % 2 = 1 ∧ σ 1 b % 4 = 2) := by
      have e := h
      rw [Nat.mul_mod] at e
      have ra : σ 1 a % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have rb : σ 1 b % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have ka : σ 1 a % 2 = σ 1 a % 4 % 2 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
      have kb : σ 1 b % 2 = σ 1 b % 4 % 2 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
      rw [ka, kb]
      interval_cases (σ 1 a % 4) <;> interval_cases (σ 1 b % 4) <;> simp_all
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨q, k, m, hq, hq4, hk4, hqm, rfl⟩ := a2 h1
      obtain ⟨m', rfl⟩ := b1 h2
      refine ⟨q, k, m * m', hq, hq4, hk4, ?_, by ring⟩
      refine Nat.Coprime.mul_right hqm ?_
      have hk : 0 < k := by omega
      have hqa : q ∣ q ^ k * m ^ 2 := Dvd.dvd.mul_right (dvd_pow_self q hk.ne') _
      exact (hab.of_dvd_left hqa).of_dvd_right (dvd_pow_self _ (by decide))
    · obtain ⟨m', rfl⟩ := a1 h1
      obtain ⟨q, k, m, hq, hq4, hk4, hqm, rfl⟩ := b2 h2
      refine ⟨q, k, m' * m, hq, hq4, hk4, ?_, by ring⟩
      refine Nat.Coprime.mul_right ?_ hqm
      have hk : 0 < k := by omega
      have hqb : q ∣ q ^ k * m ^ 2 := Dvd.dvd.mul_right (dvd_pow_self q hk.ne') _
      exact (hab.symm.of_dvd_left hqb).of_dvd_right (dvd_pow_self _ (by decide))

theorem euler_claim : ∀ n, (Odd n →
    (σ 1 n % 2 = 1 → ∃ m, n = m ^ 2) ∧
    (σ 1 n % 4 = 2 → ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ q.Coprime m ∧
      n = q ^ k * m ^ 2)) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p a hp ha => exact euler_prime_pow p a hp ha
  | zero => intro h; exact absurd h (by decide)
  | one =>
    intro _
    refine ⟨fun _ => ⟨1, rfl⟩, fun h => ?_⟩
    simp at h
  | coprime a b _ _ hab ha hb => exact euler_mul a b hab ha hb

/-- Euler's theorem: an odd perfect number has the form `q^k m^2`, `q ≡ k ≡ 1 (mod 4)`. -/
theorem euler_odd_perfect (N : ℕ) (hN : Odd N) (hp : N.Perfect) :
    ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ q.Coprime m ∧ N = q ^ k * m ^ 2 := by
  have hpos : 0 < N := hp.2
  have hs : σ 1 N = 2 * N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hp
  refine (euler_claim N hN).2 ?_
  rw [hs]
  obtain ⟨t, ht⟩ := hN
  omega

/-- Euler's special prime occurs to the first power. -/
def H1 : Prop :=
  ∀ q s : ℕ, q.Prime → q % 4 = 1 → Odd s → q.Coprime s →
    (q+1) * OMA.S_oeis_a388020.sigma (s^2) ≠ 2*q*s^2

/-- Euler's exponent is at least five and is one modulo four. -/
def H2 : Prop :=
  ∀ q k s : ℕ, q.Prime → q % 4 = 1 → 5 ≤ k → k % 4 = 1 → Odd s → q.Coprime s →
    (∑ i ∈ Finset.range (k+1), q^i) * OMA.S_oeis_a388020.sigma (s^2) ≠ 2*q^k*s^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a388020.main := by
  intro hi hlo
  apply identity_iff_no_odd_perfect.mpr
  intro N hodd hperf
  obtain ⟨q,k,s,hq,hq4,hk4,hcop,hN⟩ := euler_odd_perfect N hodd hperf
  have hs : Odd s := hodd.of_dvd_nat (by rw [hN]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  have hc : Nat.Coprime (q^k) (s^2) := (hcop.pow_left k).pow_right 2
  have hval : ArithmeticFunction.sigma 1 N = 2*N := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  rw [hN, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
    ArithmeticFunction.sigma_one_apply_prime_pow hq, ArithmeticFunction.sigma_one_apply] at hval
  change (∑ i ∈ Finset.range (k+1), q^i) * OMA.S_oeis_a388020.sigma (s^2) = 2*(q^k*s^2) at hval
  rw [← Nat.mul_assoc] at hval
  by_cases hk : k = 1
  · subst k
    apply hi q s hq hq4 hs hcop
    simpa [Finset.sum_range_succ, Nat.add_comm] using hval
  · exact hlo q k s hq hq4 (by omega) hk4 hs hcop hval

end OMA.R_oeis_a388020_R2
