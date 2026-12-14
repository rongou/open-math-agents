import FormalConjectures.OEIS.«193279»

/-! Shorter proof of `OeisA193279.a_eq_self_of_perfect_of_even`. -/

open Finset Nat ArithmeticFunction

theorem OMA.solution : type_of% @OeisA193279.a_eq_self_of_perfect_of_even := by
  intro n hp he
  obtain ⟨k, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hp.2.ne'
  rcases k with _ | k
  · exact absurd he (not_even_iff_odd.2 (by simpa using hm))
  set p := 2 ^ (k + 2) - 1
  have h2 : 2 * 2 ^ (k + 1) = p + 1 ∧ 3 ≤ p := by
    have := Nat.one_le_two_pow (n := k); simp [p, pow_succ]; omega
  have hs : sigma 1 (2 ^ (k + 1)) = p := by
    rw [sigma_one_apply_prime_pow prime_two, geomSum_eq le_rfl]; simp [p]
  have h := (perfect_iff_sum_divisors_eq_two_mul hp.2).1 hp
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime
    ((coprime_two_left.2 hm).pow_left _), hs] at h
  obtain ⟨j, rfl⟩ : p ∣ m :=
    Coprime.dvd_of_dvd_mul_left (by simp : Coprime p (p + 1)) ⟨sigma 1 m, by nlinarith⟩
  have hj : ∑ d ∈ (p * j).properDivisors, d = j := by
    have := sum_divisors_eq_sum_properDivisors_add_self (n := p * j)
    rw [← sigma_one_apply] at this; nlinarith
  have hj1 : j = 1 := by
    rcases sum_properDivisors_dvd (by rw [hj]; exact dvd_mul_left j p) with h1 | h1
    · exact hj ▸ h1
    · have : 0 < j := pos_of_ne_zero fun h0 => by simp [h0] at hm
      nlinarith
  subst hj1; rw [mul_one] at hp ⊢
  suffices key : (2 ^ (k + 1) * p).properDivisors.powerset.image (fun s => ∑ x ∈ s, x) =
      range (2 ^ (k + 1) * p + 1) by simp [OeisA193279.a, key]
  ext x; simp only [mem_image, mem_powerset, mem_range]
  refine ⟨fun ⟨s, hs, hx⟩ => by
    have := sum_le_sum_of_subset (f := fun i : ℕ => i) hs; have := hp.1; omega, fun hx => ?_⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hx) with rfl | hx
  · exact ⟨_, Subset.rfl, hp.1⟩
  have hr : x % p < p := mod_lt _ (by omega)
  have hq : x / p < 2 ^ (k + 1) := Nat.div_lt_of_lt_mul (by nlinarith)
  let u := (x % p).bitIndices.toFinset.image (2 ^ ·)
  let v := (x / p).bitIndices.toFinset.image (p * 2 ^ ·)
  refine ⟨u ∪ v, union_subset ?_ ?_, ?_⟩
  · intro a ha; rcases mem_image.1 ha with ⟨i, hi, rfl⟩
    have hlt : 2 ^ i < p := (two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hi)).trans_lt hr
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.1
      ((Nat.pow_lt_pow_iff_right (a := 2) (by simp)).1 (by rw [Nat.pow_succ']; omega))
    exact mem_properDivisors.2 ⟨(pow_dvd_pow 2 hik).mul_right p, by nlinarith⟩
  · intro a ha; rcases mem_image.1 ha with ⟨i, hi, rfl⟩
    have hik : i < k + 1 := (Nat.pow_lt_pow_iff_right (by simp)).1
      ((two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hi)).trans_lt hq)
    exact mem_properDivisors.2 ⟨by rw [mul_comm p]; exact mul_dvd_mul_right (pow_dvd_pow 2 hik.le) p,
      by nlinarith [Nat.pow_lt_pow_right (a := 2) (by simp) hik]⟩
  · have hd : Disjoint u v := disjoint_left.2 fun _ ha hb => by
      rcases mem_image.1 ha with ⟨i, hi, rfl⟩; rcases mem_image.1 hb with ⟨l, hl, h⟩
      have := two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hi)
      have := Nat.one_le_two_pow (n := l); nlinarith
    have hinj := Nat.pow_right_injective (a := 2) le_rfl
    rw [sum_union hd, sum_image fun _ _ _ _ h => hinj h,
      sum_image fun _ _ _ _ h => hinj (Nat.eq_of_mul_eq_mul_left (by omega) h),
      ← mul_sum, sum_toFinset_bitIndices_two_pow, sum_toFinset_bitIndices_two_pow, mod_add_div]
