import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2

/-! A repeated prime is supplied twice by one factor or by two distinct factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H1_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → ∀ q ∈ n.primeFactors,
      p ^ 2 ∣ 1 + q ^ n.factorization q → p ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r → p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r → p ≤ B

lemma usig_mul_of_coprime {x y : ℕ} (hxy : Nat.Coprime x y) :
    (∑ d ∈ (x * y).divisors, if Nat.Coprime d (x * y / d) then d else 0) =
      (∑ d ∈ x.divisors, if Nat.Coprime d (x / d) then d else 0) *
        (∑ d ∈ y.divisors, if Nat.Coprime d (y / d) then d else 0) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image (fun u hu v hv huv =>
    hxy.mul_injOn_divisors hu hv huv), Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hax := (Nat.mem_divisors.mp ha).1
  have hby := (Nat.mem_divisors.mp hb).1
  have e1 : Nat.Coprime a (y / b) :=
    (hxy.coprime_dvd_left hax).coprime_dvd_right (Nat.div_dvd_of_dvd hby)
  have e2 : Nat.Coprime b (x / a) :=
    (hxy.symm.coprime_dvd_left hby).coprime_dvd_right (Nat.div_dvd_of_dvd hax)
  have key : Nat.Coprime (a * b) (x * y / (a * b)) ↔
      Nat.Coprime a (x / a) ∧ Nat.Coprime b (y / b) := by
    rw [← Nat.div_mul_div_comm hax hby, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, e1⟩, ⟨e2, h.2⟩⟩⟩
  by_cases h1 : Nat.Coprime a (x / a) <;> by_cases h2 : Nat.Coprime b (y / b)
  · rw [if_pos (key.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
  · rw [if_neg (fun h => h2 (key.mp h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]

lemma usig_one : (∑ d ∈ (1 : ℕ).divisors, if Nat.Coprime d (1 / d) then d else 0) = 1 := by
  simp

lemma usig_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ d ∈ (p ^ k).divisors, if Nat.Coprime d (p ^ k / d) then d else 0) = 1 + p ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ i ∈ Finset.range j,
      (if Nat.Coprime (p ^ (i + 1)) (p ^ (j + 1) / p ^ (i + 1)) then p ^ (i + 1) else 0) = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos, if_neg]
    rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by omega), Nat.coprime_self]
    exact hp.one_lt.ne'
  rw [Finset.sum_congr rfl hmid, Nat.div_self (pow_pos hp.pos _)]
  simp

lemma usig_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  refine (Nat.multiplicative_factorization
    (fun m => ∑ d ∈ m.divisors, if Nat.Coprime d (m / d) then d else 0)
    (fun x y hxy => usig_mul_of_coprime hxy) usig_one hn).trans ?_
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => usig_prime_pow (Nat.prime_of_mem_primeFactors hp) ?_
  exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)

lemma usig_of_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hset : n.properDivisors.filter (fun d => Nat.Coprime d (n / d)) =
      Erdos1052.properUnitaryDivisors n := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_properDivisors, Erdos1052.properUnitaryDivisors,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, hlt⟩, hc⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, hlt⟩, hd, hc⟩
    · rintro ⟨⟨-, hlt⟩, hd, hc⟩
      exact ⟨⟨hd, hlt⟩, hc⟩
  rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
    ← Finset.sum_filter, hset, hs,
    Nat.div_self hpos, if_pos (Nat.coprime_one_right n)]
  ring

lemma balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← usig_eq_prod h.2.ne']
  exact usig_of_perfect h

lemma square_sources {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) (s : Finset ℕ)
    (hd : p ^ 2 ∣ ∏ q ∈ s, f q) :
    (∃ q ∈ s, p ^ 2 ∣ f q) ∨
    (∃ q ∈ s, ∃ r ∈ s, q ≠ r ∧ p ∣ f q ∧ p ∣ f r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hd
    have h := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
    exact False.elim (hp.not_dvd_one h)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    by_cases h : p ∣ f a
    · have haDiv := h
      obtain ⟨k, hk⟩ := h
      rw [hk, pow_two, Nat.mul_assoc] at hd
      have hd' := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      rcases hp.dvd_mul.mp hd' with hh | hh
      · exact Or.inl ⟨a, Finset.mem_insert_self .., by
          rw [hk, pow_two]; exact Nat.mul_dvd_mul_left p hh⟩
      · obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hh
        exact Or.inr ⟨a, Finset.mem_insert_self .., r, Finset.mem_insert_of_mem hr,
          fun he => ha (he ▸ hr), haDiv, hpr⟩
    · have ht := (hp.coprime_iff_not_dvd.mpr h).pow_left 2
      rcases ih (ht.dvd_of_dvd_mul_left hd) with ⟨q, hq, hdiv⟩ | ⟨q, hq, r, hr, hne, hq', hr'⟩
      · exact Or.inl ⟨q, Finset.mem_insert_of_mem hq, hdiv⟩
      · exact Or.inr ⟨q, Finset.mem_insert_of_mem hq, r, Finset.mem_insert_of_mem hr, hne, hq', hr'⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hc p hp ho he
  have pp := Nat.prime_of_mem_primeFactors hp
  have ep := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hd := (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization p)
  have hprod : p ^ 2 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [balance_eq hn]
    exact dvd_mul_of_dvd_right hd 2
  rcases square_sources pp _ _ hprod with ⟨q, hq, hs⟩ | ⟨q, hq, r, hr, hne, hs, ht⟩
  · exact (hA n hn hc p hp ho q hq hs).trans (le_max_left _ _)
  · exact (hB n hn hc p hp ho q hq r hr hne hs ht).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H1_R1
