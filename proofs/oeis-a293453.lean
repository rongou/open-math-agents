import OMAStatements.S_oeis_a293453

namespace OMA.A293453Certificate
open OMA.S_oeis_a293453
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma sigma_mul {a b : ℕ} (h : Nat.Coprime a b) : σ 1 (a * b) = σ 1 a * σ 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma sigma_pow {p k : ℕ} (hp : p.Prime) : σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i :=
  sigma_one_apply_prime_pow hp

lemma s56 : σ 1 273456 = 795212 := by
  rw [show (273456 : ℕ) = 2^4 * (3^4 * 211^1) by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s57 : σ 1 273457 = 273458 := by
  rw [show (273457 : ℕ) = 273457^1 by norm_num, sigma_pow] <;>
    norm_num [Finset.sum_range_succ]
lemma s58 : σ 1 273458 = 416028 := by
  rw [show (273458 : ℕ) = 2^1 * (73^1 * 1873^1) by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s59 : σ 1 273459 = 364616 := by
  rw [show (273459 : ℕ) = 3^1 * 91153^1 by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s60 : σ 1 273460 = 636804 := by
  rw [show (273460 : ℕ) = 2^2 * (5^1 * (11^2 * 113^1)) by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s61 : σ 1 273461 = 275424 := by
  rw [show (273461 : ℕ) = 151^1 * 1811^1 by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s62 : σ 1 273462 = 663552 := by
  rw [show (273462 : ℕ) = 2^1 * (3^1 * (7^1 * (17^1 * 383^1))) by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s63 : σ 1 273463 = 278008 := by
  rw [show (273463 : ℕ) = 61^1 * 4483^1 by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s64 : σ 1 273464 = 512760 := by
  rw [show (273464 : ℕ) = 2^3 * 34183^1 by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s65 : σ 1 273465 = 486720 := by
  rw [show (273465 : ℕ) = 3^2 * (5^1 * (59^1 * 103^1)) by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s66 : σ 1 273466 = 410202 := by
  rw [show (273466 : ℕ) = 2^1 * 136733^1 by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s67 : σ 1 273467 = 296400 := by
  rw [show (273467 : ℕ) = 19^1 * (37^1 * 389^1) by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma s68 : σ 1 273468 = 687568 := by
  rw [show (273468 : ℕ) = 2^2 * (3^1 * (13^1 * 1753^1)) by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma half56 : σ 1 397606 = 689472 := by
  rw [show (397606 : ℕ) = 2^1 * (11^2 * (31^1 * 53^1)) by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma half60 : σ 1 318402 = 846963 := by
  rw [show (318402 : ℕ) = 2^1 * (3^2 * (7^2 * 19^2)) by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma half62 : σ 1 331776 = 991111 := by
  rw [show (331776 : ℕ) = 2^12 * 3^4 by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma half68 : σ 1 343784 = 750690 := by
  rw [show (343784 : ℕ) = 2^3 * (7^2 * 877^1) by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]
lemma small : σ 1 392 = 855 := by
  rw [show (392 : ℕ) = 2^3 * 7^2 by norm_num]
  (repeat rw [sigma_mul]); (repeat rw [sigma_pow]); all_goals norm_num [Finset.sum_range_succ]

lemma split_sum {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.divisors) :
    σ 1 n = (∑ d ∈ S, d) + (∑ d ∈ n.divisors \ S, d) := by
  rw [sigma_one_apply, ← Finset.sum_sdiff (f := fun d => d) hS]
  ac_rfl

lemma zk {n : ℕ} : IsZumkeller n ↔
    1 ≤ n ∧ ∃ S ⊆ n.divisors, 2 * (∑ d ∈ S, d) = σ 1 n := by
  constructor <;> rintro ⟨hn, S, hS, heq⟩ <;> refine ⟨hn, S, hS, ?_⟩ <;>
    have := split_sum hS <;> omega

lemma deficient {n : ℕ} (hh : σ 1 n < 2 * n) : ¬ IsZumkeller n := by
  intro hz
  obtain ⟨hn, S, hS, heq⟩ := zk.mp hz
  have hsum := split_sum hS
  have hmem := Nat.mem_divisors_self n (by omega)
  by_cases h : n ∈ S
  · have := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h
    omega
  · have := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_sdiff.2 ⟨hmem, h⟩)
    omega

lemma odd_sum {n : ℕ} (hh : σ 1 n % 2 = 1) : ¬ IsZumkeller n := by
  intro hz
  obtain ⟨_, S, _, heq⟩ := zk.mp hz
  omega

lemma z56 : IsZumkeller 273456 := by
  apply zk.mpr
  refine ⟨by norm_num, {273456, 91152, 30384, 2532, 81, 1}, ?_, ?_⟩
  · norm_num [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_divisors]
  · rw [s56]; rfl
lemma z60 : IsZumkeller 273460 := by
  apply zk.mpr
  refine ⟨by norm_num, {273460, 27346, 13673, 2486, 1243, 121, 55, 11, 5, 2}, ?_, ?_⟩
  · norm_num [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_divisors]
  · rw [s60]; rfl
lemma z62 : IsZumkeller 273462 := by
  apply zk.mpr
  refine ⟨by norm_num, {273462, 45577, 8043, 2681, 1149, 766, 51, 42, 3, 2}, ?_, ?_⟩
  · norm_num [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_divisors]
  · rw [s62]; rfl
lemma z68 : IsZumkeller 273468 := by
  apply zk.mpr
  refine ⟨by norm_num, {273468, 68367, 1753, 156, 39, 1}, ?_, ?_⟩
  · norm_num [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_divisors]
  · rw [s68]; rfl

lemma obstruction : ¬ IsZumkeller 343784 := by
  intro hz
  obtain ⟨_, S, hS, heq⟩ := zk.mp hz
  rw [half68] at heq
  have hp : Nat.Prime 877 := by norm_num
  let A := S.filter (· ∣ 392)
  let B := S.filter (fun d => ¬ d ∣ 392)
  have hsplit : (∑ d ∈ A, d) + (∑ d ∈ B, d) = ∑ d ∈ S, d :=
    Finset.sum_filter_add_sum_filter_not S (· ∣ 392) (fun d => d)
  have hAle : (∑ d ∈ A, d) ≤ 855 := by
    rw [← small, sigma_one_apply]
    apply Finset.sum_le_sum_of_subset
    intro d hd
    have hd' := Finset.mem_filter.1 hd
    exact Nat.mem_divisors.2 ⟨hd'.2, by norm_num⟩
  have hBdvd : 877 ∣ ∑ d ∈ B, d := by
    apply Finset.dvd_sum
    intro d hd
    have hd' := Finset.mem_filter.1 hd
    have hdn : d ∣ 392 * 877 := Nat.dvd_of_mem_divisors (hS hd'.1)
    by_contra hc
    have hcop : Nat.Coprime d 877 := (hp.coprime_iff_not_dvd.2 hc).symm
    exact hd'.2 (hcop.dvd_of_dvd_mul_right hdn)
  obtain ⟨k, hk⟩ := hBdvd
  omega

lemma cneg [DecidablePred IsZumkeller] (m : ℕ) {n : ℕ}
    (hm : m = n + 1) (h : ¬ IsZumkeller n) :
    Nat.count IsZumkeller m = Nat.count IsZumkeller n := by
  rw [hm, Nat.count_succ, if_neg h, Nat.add_zero]

lemma cpos [DecidablePred IsZumkeller] (m : ℕ) {n : ℕ}
    (hm : m = n + 1) (h : IsZumkeller n) :
    Nat.count IsZumkeller m = Nat.count IsZumkeller n + 1 := by
  rw [hm, Nat.count_succ, if_pos h]

lemma term_false {n : ℕ} (h : ¬ IsZumkeller (σ 1 n / 2)) : ¬ IsTerm n := by
  intro ht
  apply h
  rw [sigma_one_apply]
  exact ht.2

end OMA.A293453Certificate

open OMA.A293453Certificate OMA.S_oeis_a293453

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293453.main) := by
  classical
  intro h
  have c60 : Nat.count IsZumkeller 273460 = Nat.count IsZumkeller 273456 + 1 := by
    rw [cneg 273460 (n := 273459) rfl (deficient (by norm_num [s59])),
      cneg 273459 (n := 273458) rfl (deficient (by norm_num [s58])),
      cneg 273458 (n := 273457) rfl (deficient (by norm_num [s57])),
      cpos 273457 rfl z56]
  have c62 : Nat.count IsZumkeller 273462 = Nat.count IsZumkeller 273456 + 2 := by
    rw [cneg 273462 (n := 273461) rfl (deficient (by norm_num [s61])),
      cpos 273461 rfl z60, c60]
  have c68 : Nat.count IsZumkeller 273468 = Nat.count IsZumkeller 273456 + 3 := by
    rw [cneg 273468 (n := 273467) rfl (deficient (by norm_num [s67])),
      cneg 273467 (n := 273466) rfl (deficient (by norm_num [s66])),
      cneg 273466 (n := 273465) rfl (deficient (by norm_num [s65])),
      cneg 273465 (n := 273464) rfl (deficient (by norm_num [s64])),
      cneg 273464 (n := 273463) rfl (deficient (by norm_num [s63])),
      cpos 273463 rfl z62, c62]
  obtain ⟨i, hi, ht⟩ := h (Nat.count IsZumkeller 273456)
  interval_cases i
  · rw [Nat.add_zero, Nat.nth_count z56] at ht
    refine term_false ?_ ht
    rw [s56]
    exact deficient (n := 397606) (by norm_num [half56])
  · rw [← c60, Nat.nth_count z60] at ht
    refine term_false ?_ ht
    rw [s60]
    exact odd_sum (n := 318402) (by norm_num [half60])
  · rw [← c62, Nat.nth_count z62] at ht
    refine term_false ?_ ht
    rw [s62]
    exact odd_sum (n := 331776) (by norm_num [half62])
  · rw [← c68, Nat.nth_count z68] at ht
    refine term_false ?_ ht
    rw [s68]
    exact obstruction