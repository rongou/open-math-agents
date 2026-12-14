import FormalConjectures.Wikipedia.RegularPrimes
import Mathlib.NumberTheory.ZetaValues

/-!
# Prime windows and Bernoulli numerators

Kummer's arithmetic-to-class-number implication is H1. In H2 each distinct prime hit above
the cutoff is charged only once. The product below the cutoff bounds all remaining exceptions.
Under the opposite implication of Kummer's criterion the window condition is also necessary.
-/

namespace OMA.R_RegularPrimes_regularprime_conjecture_R1

open RegularPrimes

def H1 : Prop :=
  ∀ prime : ℕ, prime.Prime → 2 < prime →
    (∀ index ∈ Finset.Icc 2 (prime - 3), Even index → ¬ (prime : ℤ) ∣ (bernoulli' index).num) →
    prime ∈ regularPrimes

def H2 : Prop :=
  ∀ bound cutoff : ℕ, ∃ lower upper : ℕ, bound < lower ∧ 3 ≤ lower ∧ lower ≤ upper ∧
    let window := (Finset.Icc lower upper).filter Nat.Prime
    let hits := fun prime : ℕ ↦ ((Finset.Icc 2 (prime - 3)).filter fun index ↦
      cutoff < index ∧ Even index ∧ (prime : ℤ) ∣ (bernoulli' index).num).card
    (∏ half ∈ Finset.Icc 1 (cutoff / 2), (bernoulli' (2 * half)).num.natAbs) <
      lower ^ ((window.card + ∑ prime ∈ window, (hits prime - 1)) - ∑ prime ∈ window, hits prime)

theorem positive_numerator (half : ℕ) (positive : 0 < half) : 0 < (bernoulli' (2 * half)).num.natAbs := by
  apply Int.natAbs_pos.mpr
  apply Rat.num_ne_zero.mpr
  rw [← bernoulli_eq_bernoulli'_of_ne_one (show 2 * half ≠ 1 by omega)]
  intro vanishes
  have series := hasSum_zeta_nat (k := half) (by omega)
  have strict := series.summable.tsum_pos (fun number ↦ by positivity) 1 (by norm_num)
  rw [series.tsum_eq, vanishes] at strict
  norm_num at strict

theorem product_positive (cutoff : ℕ) :
    0 < ∏ half ∈ Finset.Icc 1 (cutoff / 2), (bernoulli' (2 * half)).num.natAbs :=
  Finset.prod_pos fun half member ↦ positive_numerator half (Finset.mem_Icc.mp member).1

theorem low_hit {prime index cutoff : ℕ} (first : 2 ≤ index) (last : index ≤ cutoff)
    (even : Even index) (divides : (prime : ℤ) ∣ (bernoulli' index).num) :
    prime ∣ ∏ half ∈ Finset.Icc 1 (cutoff / 2), (bernoulli' (2 * half)).num.natAbs := by
  obtain ⟨half, same⟩ := even
  have index_eq : index = 2 * half := by omega
  have member : half ∈ Finset.Icc 1 (cutoff / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have divisor := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr divides)
  rw [index_eq] at divisor
  exact divisor.trans (Finset.dvd_prod_of_mem (fun half ↦ (bernoulli' (2 * half)).num.natAbs) member)

theorem fixed_indices (cutoff : ℕ) : ∃ threshold : ℕ, ∀ number : ℕ, threshold < number →
    ∀ index ∈ Finset.Icc 2 cutoff, Even index → ¬ (number : ℤ) ∣ (bernoulli' index).num := by
  refine ⟨∏ half ∈ Finset.Icc 1 (cutoff / 2), (bernoulli' (2 * half)).num.natAbs, ?_⟩
  intro number above index member even divides
  obtain ⟨first, last⟩ := Finset.mem_Icc.mp member
  exact (not_le_of_gt above) (Nat.le_of_dvd (product_positive cutoff) (low_hit first last even divides))

theorem repeat_correction (window : Finset ℕ) (hits : ℕ → ℕ) :
    (window.filter fun prime ↦ hits prime = 0).card + (∑ prime ∈ window, hits prime) =
      window.card + (∑ prime ∈ window, (hits prime - 1)) := by
  induction window using Finset.induction_on with
  | empty => simp
  | @insert prime window fresh previous =>
    have notFiltered : prime ∉ window.filter (fun candidate ↦ hits candidate = 0) :=
      fun member ↦ fresh (Finset.mem_filter.mp member).1
    rw [Finset.filter_insert, Finset.sum_insert fresh, Finset.sum_insert fresh, Finset.card_insert_of_notMem fresh]
    by_cases zero : hits prime = 0
    · rw [if_pos zero, Finset.card_insert_of_notMem notFiltered, zero]
      omega
    · rw [if_neg zero]
      omega

theorem product_escape (window : Finset ℕ) (lower total : ℕ)
    (primeOnly : ∀ prime ∈ window, Nat.Prime prime) (lowerBound : ∀ prime ∈ window, lower ≤ prime)
    (positive : 0 < total) (surplus : total < lower ^ window.card) : ∃ prime ∈ window, ¬ prime ∣ total := by
  by_contra! all
  have subset : window ⊆ total.primeFactors := fun prime member ↦
    (primeOnly prime member).mem_primeFactors (all prime member) (by omega)
  have divides := (Finset.prod_dvd_prod_of_subset window total.primeFactors id subset).trans (Nat.prod_primeFactors_dvd total)
  have limit := Nat.le_of_dvd positive divides
  have powerBound := Finset.prod_le_prod (f := fun _ : ℕ ↦ lower) (g := id) (s := window)
    (fun _ _ ↦ Nat.zero_le _) lowerBound
  rw [Finset.prod_const] at powerBound
  omega

theorem windows_necessary
    (criterion : ∀ prime ∈ regularPrimes, ∀ index ∈ Finset.Icc 2 (prime - 3),
      Even index → ¬ (prime : ℤ) ∣ (bernoulli' index).num)
    (infinitude : RegularPrimeConjecture) : H2 := by
  intro bound cutoff
  let product := ∏ half ∈ Finset.Icc 1 (cutoff / 2), (bernoulli' (2 * half)).num.natAbs
  obtain ⟨prime, regular, above⟩ := Set.infinite_iff_exists_gt.mp infinitude (max 2 (max bound product))
  have isPrime : prime.Prime := regular.choose
  have singleton : ({prime} : Finset ℕ).filter Nat.Prime = {prime} := by
    simp [Finset.filter_singleton, isPrime]
  have emptyHits : ((Finset.Icc 2 (prime - 3)).filter fun index ↦ cutoff < index ∧ Even index ∧
      (prime : ℤ) ∣ (bernoulli' index).num) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro index within hit
    exact criterion prime regular index within hit.2.1 hit.2.2
  have smaller : product < prime := by omega
  refine ⟨prime, prime, by omega, by omega, le_rfl, ?_⟩
  simpa [Finset.Icc_self, singleton, emptyHits, product] using smaller

theorem main : H1 → H2 → type_of% @RegularPrimes.regularprime_conjecture := by
  intro criterion windows
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  obtain ⟨lower, upper, past, three, _, inequality⟩ := windows bound bound
  let window := (Finset.Icc lower upper).filter Nat.Prime
  let tails := fun prime : ℕ ↦ (Finset.Icc 2 (prime - 3)).filter fun index ↦
    bound < index ∧ Even index ∧ (prime : ℤ) ∣ (bernoulli' index).num
  let hits := fun prime : ℕ ↦ (tails prime).card
  let clean := window.filter fun prime ↦ hits prime = 0
  let product := ∏ half ∈ Finset.Icc 1 (bound / 2), (bernoulli' (2 * half)).num.natAbs
  change product < lower ^ ((window.card + ∑ prime ∈ window, (hits prime - 1)) - ∑ prime ∈ window, hits prime) at inequality
  have count := repeat_correction window hits
  change clean.card + (∑ prime ∈ window, hits prime) = window.card + (∑ prime ∈ window, (hits prime - 1)) at count
  have exponent : (window.card + (∑ prime ∈ window, (hits prime - 1))) - (∑ prime ∈ window, hits prime) = clean.card := by omega
  rw [exponent] at inequality
  have properties {prime : ℕ} (member : prime ∈ clean) : Nat.Prime prime ∧ lower ≤ prime ∧ hits prime = 0 := by
    obtain ⟨inWindow, zero⟩ := Finset.mem_filter.mp member
    obtain ⟨within, isPrime⟩ := Finset.mem_filter.mp inWindow
    exact ⟨isPrime, (Finset.mem_Icc.mp within).1, zero⟩
  obtain ⟨prime, member, skips⟩ := product_escape clean lower product (fun _ hit ↦ (properties hit).1)
    (fun _ hit ↦ (properties hit).2.1) (product_positive bound) inequality
  obtain ⟨isPrime, large, zero⟩ := properties member
  refine ⟨prime, criterion prime isPrime (by omega) ?_, by omega⟩
  intro index within even divides
  obtain ⟨first, _⟩ := Finset.mem_Icc.mp within
  by_cases high : bound < index
  · have listed : index ∈ tails prime := Finset.mem_filter.mpr ⟨within, high, even, divides⟩
    have empty : tails prime = ∅ := Finset.card_eq_zero.mp zero
    simp [empty] at listed
  · exact skips (low_hit first (by omega) even divides)

end OMA.R_RegularPrimes_regularprime_conjecture_R1
