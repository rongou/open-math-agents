import OMAStatements.S_arxiv_2301_00962

open OMA.S_arxiv_2301_00962

namespace OMA.P_arxiv_2301_00962

lemma key (p q a b : ℕ) (hp : 0 < p) (hcop : Nat.Coprime p q) (ha : a < p) (hb : b < q)
    (c : ℤ) (i j : ℕ) (h : (q * i + p * j : ℤ) = a * q + b * p + c * q * p) :
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ c ∧ (i : ℤ) = a + t * p ∧ (j : ℤ) = b + (c - t) * q := by
  have hco : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hdvd : (p : ℤ) ∣ (q : ℤ) * ((i : ℤ) - a) := ⟨b - j + c * q, by linear_combination h⟩
  obtain ⟨t, ht⟩ := hco.dvd_of_dvd_mul_left hdvd
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hq' : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have ha' : (a : ℤ) < p := by exact_mod_cast ha
  have hb' : (b : ℤ) < q := by exact_mod_cast hb
  have hi0 : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have ht0 : 0 ≤ t := by
    by_contra hneg
    push_neg at hneg
    have h1 : t ≤ -1 := by omega
    have h2 : (p : ℤ) * t ≤ -p := by nlinarith
    linarith
  have hj : (j : ℤ) = b + (c - t) * q := by
    have h3 : (p : ℤ) * j = p * (b + (c - t) * q) := by
      linear_combination h - (q : ℤ) * ht
    exact mul_left_cancel₀ hp'.ne' h3
  have htc : t ≤ c := by
    by_contra hneg
    push_neg at hneg
    have h1 : c - t ≤ -1 := by omega
    have h2 : (c - t) * q ≤ -q := by nlinarith
    linarith
  exact ⟨t, ht0, htc, by linear_combination ht, hj⟩

end OMA.P_arxiv_2301_00962

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00962.main := by
  intro p q hp hpq hcop a b ha hb c
  have hset : {m : ℕ × ℕ | (q * m.1 + p * m.2 : ℤ) = a * q + b * p + c * q * p} =
      {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧ m = (a + k * p, b + (c.toNat - k) * q)} := by
    ext ⟨i, j⟩
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨t, ht0, htc, hi, hj⟩ := OMA.P_arxiv_2301_00962.key p q a b hp hcop ha hb c i j h
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
      refine ⟨k, htc, ?_⟩
      have hc0 : (0 : ℤ) ≤ c := le_trans ht0 htc
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
      have hkn : k ≤ n := by exact_mod_cast htc
      rw [Int.toNat_natCast]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [Nat.add_sub_cancel_left]
      have hi' : i = a + k * p := by exact_mod_cast hi
      have hj2 : (j : ℤ) = b + d * q := by rw [hj]; push_cast; ring
      have hj' : j = b + d * q := by exact_mod_cast hj2
      rw [hi', hj']
    · rintro ⟨k, hk, hm⟩
      have hc0 : (0 : ℤ) ≤ c := le_trans (Nat.cast_nonneg k) hk
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
      have hkn : k ≤ n := by exact_mod_cast hk
      rw [Int.toNat_natCast] at hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [Nat.add_sub_cancel_left] at hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      push_cast
      ring
  refine ⟨hset, ?_⟩
  rw [hset]
  by_cases hc : 0 ≤ c
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc
    have himg : {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ (n : ℤ) ∧
        m = (a + k * p, b + ((n : ℤ).toNat - k) * q)} =
        ((Finset.range (n + 1)).image (fun k => (a + k * p, b + (n - k) * q)) : Set (ℕ × ℕ)) := by
      ext m
      simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio, Int.toNat_natCast]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, by omega, rfl⟩
    have hinj : Function.Injective (fun k : ℕ => (a + k * p, b + (n - k) * q)) := by
      intro k1 k2 h
      have h1 : a + k1 * p = a + k2 * p := congrArg Prod.fst h
      exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h1)
    rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_range,
      max_eq_left (by omega : (-1 : ℤ) ≤ n)]
    push_cast
    ring
  · push_neg at hc
    have hempty : {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧
        m = (a + k * p, b + (c.toNat - k) * q)} = ∅ := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk, -⟩
      omega
    rw [hempty, Set.ncard_empty, max_eq_right (by omega : c ≤ -1)]
    norm_num
