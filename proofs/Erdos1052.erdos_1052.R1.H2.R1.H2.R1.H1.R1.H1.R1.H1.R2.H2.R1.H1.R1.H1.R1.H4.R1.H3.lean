import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1

/-!
Each of the seven specified odd primes divides the number exactly once.
Their contributions to the unitary divisor sum can therefore be evaluated together.
-/

open Finset

private lemma abundancy_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p)) = 2 := by
  have numerator : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have denominator : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
      apply prod_congr rfl
      intro p hp
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      simp [add_div, hp', add_comm]
    _ = 2 := by
      rw [prod_div_distrib, numerator, denominator]
      simp [hn.2.ne']

private lemma simple_exponent {n p : ℕ} (hp : p ∈ n.primeFactors) (hsq : ¬ p ^ 2 ∣ n) :
    n.factorization p = 1 := by
  obtain ⟨hprime, hdvd, hn⟩ := Nat.mem_primeFactors.mp hp
  have hpos := hprime.factorization_pos_of_dvd hn hdvd
  have hlt := mt (hprime.pow_dvd_iff_le_factorization hn).2 hsq
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro n hn S hS hlarge h3 h5 h7 h19 h31 h223 h607 htwo
  let small : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  let base := insert 2 (small ∪ S)
  let weight (p : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ n.factorization p
  have small_facts : ∀ p ∈ small, Nat.Prime p ∧ p ≠ 2 ∧ p < 2100 := by decide +kernel
  have small_dvd : ∀ p ∈ small, p ∣ n := by simp [small, h3, h5, h7, h19, h31, h223, h607]
  have small_sub : small ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(small_facts p hp).1, small_dvd p hp, hn.2.ne'⟩
  have repeated_sub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hprime, _, hsq⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn.2.ne'⟩
  have two_mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.2.ne'⟩
    have hval : 1 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').2 hval
  have base_sub : base ⊆ n.primeFactors := insert_subset two_mem (union_subset small_sub repeated_sub)
  have separate : Disjoint small S := disjoint_left.mpr fun {p} hp hS' =>
    ((small_facts p hp).2.2).not_ge (hlarge p hS')
  have two_out : 2 ∉ small ∪ S := by
    rw [mem_union, not_or]
    exact ⟨by decide, fun h => ((hS 2).mp h).2.1 rfl⟩
  have weight_simple (p : ℕ) (hp : p ∈ n.primeFactors) (hodd : p ≠ 2) (hout : p ∉ S) :
      weight p = 1 + 1 / (p : ℚ) := by
    have hsq : ¬ p ^ 2 ∣ n := fun h => hout ((hS p).mpr ⟨Nat.prime_of_mem_primeFactors hp, hodd, h⟩)
    simp [weight, simple_exponent hp hsq]
  have small_product : (∏ p ∈ small, weight p) = (8388608 : ℚ) / 4196191 := by
    calc
      _ = ∏ p ∈ small, (1 + 1 / (p : ℚ)) := prod_congr rfl fun p hp =>
        weight_simple p (small_sub hp) (small_facts p hp).2.1 (disjoint_left.mp separate hp)
      _ = _ := by decide +kernel
  have rest_product : (∏ p ∈ n.primeFactors \ base, weight p) =
      ∏ p ∈ n.primeFactors \ base, (1 + 1 / (p : ℚ)) := by
    apply prod_congr rfl
    intro p hp
    obtain ⟨hpn, hout⟩ := mem_sdiff.mp hp
    apply weight_simple p hpn
    · rintro rfl
      exact hout (mem_insert_self _ _)
    · exact fun h => hout (mem_insert_of_mem (mem_union_right _ h))
  have two_weight : weight 2 = 1 + 1 / (2 : ℚ) ^ padicValNat 2 n := by
    simp [weight, Nat.factorization_def n Nat.prime_two]
  have balance := (prod_sdiff (f := weight) base_sub).trans (abundancy_product hn)
  change (∏ p ∈ n.primeFactors \ base, weight p) * (∏ p ∈ insert 2 (small ∪ S), weight p) = 2 at balance
  rw [rest_product, prod_insert two_out, prod_union separate, small_product, two_weight] at balance
  change (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (∏ z ∈ S, weight z) *
    (∏ p ∈ n.primeFactors \ base, (1 + 1 / (p : ℚ))) = _
  linear_combination (4196191 / 8388608 : ℚ) * balance
