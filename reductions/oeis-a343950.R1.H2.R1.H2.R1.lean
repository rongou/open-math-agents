import OMAReductions.R_oeis_a343950_R1_H2_R1

-- Reduction of oeis-a343950.R1.H2.R1.H2.
-- Credit: @woud420

namespace OMA.R_oeis_a343950_R1_H2_R1_H2_R1

lemma quadratic_family (t : ℕ) :
    ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < 40 * t ^ 2 + 64 * t + 35 ∧
      (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
      d * (2 * (40 * t ^ 2 + 64 * t + 35) + d) =
        4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z) := by
  refine ⟨2, 4 * t + 3, 1, 0, by omega, by omega, ?_, Or.inl (by norm_num), ?_⟩
  · nlinarith
  · ring

lemma quadratic_family_seven (t : ℕ) :
    ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < 40 * t ^ 2 + 24 * t + 39 ∧
      (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
      d * (2 * (40 * t ^ 2 + 24 * t + 39) + d) =
        4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z) := by
  refine ⟨4, 4 * t + 1, 1, 1, by omega, by omega, ?_, Or.inl (by norm_num), ?_⟩
  · nlinarith
  · ring

theorem quadratic_family_seven_strictMono : StrictMono (fun t : ℕ => 40 * t ^ 2 + 24 * t + 39) := by
  intro a b hab
  have hs : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hab) 2
  nlinarith

theorem quadratic_family_seven_infinite :
    Set.Infinite (Set.range (fun t : ℕ => 40 * t ^ 2 + 24 * t + 39)) :=
  Set.infinite_range_of_injective quadratic_family_seven_strictMono.injective

theorem quadratic_family_strictMono : StrictMono (fun t : ℕ => 40 * t ^ 2 + 64 * t + 35) := by
  intro a b hab
  have hs : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hab) 2
  nlinarith

theorem quadratic_family_infinite :
    Set.Infinite (Set.range (fun t : ℕ => 40 * t ^ 2 + 64 * t + 35)) :=
  Set.infinite_range_of_injective quadratic_family_strictMono.injective

lemma odd_divisor_nine (a k : ℕ) (ha : a % 2 = 1)
    (hd : a ∣ 9 * (2 ^ k) ^ 2) : a = 1 ∨ a = 3 ∨ a = 9 := by
  have hc : a.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha)
  have hcp : a.Coprime ((2 ^ k) ^ 2) := (hc.pow_right k).pow_right 2
  have h9 : a ∣ 9 := hcp.dvd_of_dvd_mul_right hd
  have ha9 : a ≤ 9 := Nat.le_of_dvd (by decide) h9
  interval_cases a <;> norm_num at *

theorem diagonal_mod8_three_only43 (n : ℕ) (hn : n % 8 = 3) (h43 : n ≠ 43) :
    ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) := by
  rintro ⟨k, a, b, hab, hprod, heq⟩
  by_cases hk : k < 2
  · have ha : a ≤ 6 := by
      interval_cases k <;> norm_num at * <;> nlinarith
    interval_cases k <;> norm_num at * <;>
      interval_cases a <;> norm_num at * <;> omega
  · have hk2 : 2 ≤ k := by omega
    have h4 : 4 ∣ 2 ^ k := by
      change 2 ^ 2 ∣ 2 ^ k
      exact Nat.pow_dvd_pow 2 hk2
    obtain ⟨u, hu⟩ := h4
    have hu4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
    have h16 : 16 ∣ (2 ^ k) ^ 2 := by
      rw [hu]
      refine ⟨u ^ 2, ?_⟩
      ring
    have hab16 : 16 ∣ a * b := by rw [hprod]; exact dvd_mul_of_dvd_right h16 9
    have hodd : a % 2 = 1 ∨ b % 2 = 1 := by omega
    rcases hodd with ha | hb
    · have ha9 := odd_divisor_nine a k ha ⟨b, hprod.symm⟩
      have hd : (a * b) % 16 = 0 := Nat.mod_eq_zero_of_dvd hab16
      rcases ha9 with rfl | rfl | rfl <;> norm_num at * <;> omega
    · have hb9 := odd_divisor_nine b k hb ⟨a, by simpa [Nat.mul_comm] using hprod.symm⟩
      rcases hb9 with rfl | rfl | rfl <;> norm_num at * <;> nlinarith

theorem diagonal_mod8_three_iff (n : ℕ) (hn : n % 8 = 3) :
    (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) ↔ n = 43 := by
  constructor
  · intro h
    by_contra h43
    exact diagonal_mod8_three_only43 n hn h43 h
  · rintro rfl
    exact ⟨1, 1, 36, by decide, by decide, by decide⟩

theorem diagonal_mod8_seven_classification (n : ℕ) (hn : n % 8 = 7) :
    (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) ↔
    ∃ k : ℕ, 2 ≤ k ∧
      (n + 1 = 4 * 2 ^ k + 9 * (2 ^ k) ^ 2 ∨
       n + 9 = 4 * 2 ^ k + (2 ^ k) ^ 2) := by
  constructor
  · rintro ⟨k, a, b, hab, hprod, heq⟩
    have hk2 : 2 ≤ k := by
      by_contra hn2
      have hk : k < 2 := by omega
      have ha : a ≤ 6 := by
        interval_cases k <;> norm_num at * <;> nlinarith
      interval_cases k <;> norm_num at * <;>
        interval_cases a <;> norm_num at * <;> omega
    have h4 : 4 ∣ 2 ^ k := by
      change 2 ^ 2 ∣ 2 ^ k
      exact Nat.pow_dvd_pow 2 hk2
    obtain ⟨u, hu⟩ := h4
    have hu4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
    have h16 : 16 ∣ (2 ^ k) ^ 2 := by
      rw [hu]
      refine ⟨u ^ 2, ?_⟩
      ring
    have hab16 : 16 ∣ a * b := by rw [hprod]; exact dvd_mul_of_dvd_right h16 9
    have hodd : a % 2 = 1 ∨ b % 2 = 1 := by omega
    rcases hodd with ha | hb
    · have ha9 := odd_divisor_nine a k ha ⟨b, hprod.symm⟩
      have hd : (a * b) % 16 = 0 := Nat.mod_eq_zero_of_dvd hab16
      rcases ha9 with rfl | rfl | rfl
      · refine ⟨k, hk2, Or.inl ?_⟩
        norm_num at hprod
        omega
      · norm_num at * <;> omega
      · refine ⟨k, hk2, Or.inr ?_⟩
        have hb_eq : b = (2 ^ k) ^ 2 := by omega
        omega
    · have hb9 := odd_divisor_nine b k hb ⟨a, by simpa [Nat.mul_comm] using hprod.symm⟩
      rcases hb9 with rfl | rfl | rfl <;> norm_num at * <;> nlinarith
  · rintro ⟨k, hk2, h | h⟩
    · have hu4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
      refine ⟨k, 1, 9 * (2 ^ k) ^ 2, ?_, by ring, ?_⟩
      · nlinarith
      · omega
    · have hu4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
      refine ⟨k, 9, (2 ^ k) ^ 2, ?_, by ring, ?_⟩
      · nlinarith
      · omega

theorem family_nondiagonal (t : ℕ) :
    ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧
      (40 * t ^ 2 + 64 * t + 35) + a = 4 * 2 ^ k + b) := by
  apply diagonal_mod8_three_only43 _ (by omega)
  by_cases ht : t = 0 <;> simp_all <;> omega

lemma pow_two_mod33 (k : ℕ) : 2 ^ k % 33 = 2 ^ (k % 10) % 33 := by
  have hk : k = 10 * (k / 10) + k % 10 := by omega
  conv_lhs => rw [hk, pow_add, pow_mul]
  simp [Nat.mul_mod, Nat.pow_mod]

lemma family_seven_mod33 (t k : ℕ) :
    (40 * t ^ 2 + 24 * t + 48) % 33 ≠ ((2 ^ k) ^ 2 + 4 * 2 ^ k) % 33 := by
  have hf : ∀ x ∈ Finset.range 33, ∀ y ∈ Finset.range 10,
      (40 * x ^ 2 + 24 * x + 48) % 33 ≠ ((2 ^ y) ^ 2 + 4 * 2 ^ y) % 33 := by decide
  have ht : t % 33 ∈ Finset.range 33 := by
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hk : k % 10 ∈ Finset.range 10 := by
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := hf (t % 33) ht (k % 10) hk
  have hp := pow_two_mod33 k
  have htmod : (40 * t ^ 2 + 24 * t + 48) % 33 =
      (40 * (t % 33) ^ 2 + 24 * (t % 33) + 48) % 33 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have hpmod : ((2 ^ k) ^ 2 + 4 * 2 ^ k) % 33 =
      ((2 ^ (k % 10)) ^ 2 + 4 * 2 ^ (k % 10)) % 33 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hp]
  rw [htmod, hpmod]
  exact h

theorem family_seven_nondiagonal (t : ℕ) :
    ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧
      (40 * t ^ 2 + 24 * t + 39) + a = 4 * 2 ^ k + b) := by
  rintro ⟨k, a, b, hab, hprod, heq⟩
  by_cases hk : k < 2
  · have ha : a ≤ 6 := by
      interval_cases k <;> norm_num at * <;> nlinarith
    interval_cases k <;> norm_num at * <;>
      interval_cases a <;> norm_num at * <;>
      by_cases ht : t = 0 <;> simp_all <;> (first | omega | nlinarith)
  · have hk2 : 2 ≤ k := by omega
    have h4 : 4 ∣ 2 ^ k := by
      change 2 ^ 2 ∣ 2 ^ k
      exact Nat.pow_dvd_pow 2 hk2
    obtain ⟨u, hu⟩ := h4
    have h16 : 16 ∣ (2 ^ k) ^ 2 := by
      rw [hu]
      refine ⟨u ^ 2, ?_⟩
      ring
    have hpar : (t ^ 2) % 2 = t % 2 := by
      rw [Nat.pow_mod]
      have ht : t % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases h : t % 2 <;> norm_num [h]
    have hm : (40 * t ^ 2 + 24 * t + 39) % 16 = 7 := by omega
    have hab16 : 16 ∣ a * b := by rw [hprod]; exact dvd_mul_of_dvd_right h16 9
    have hodd : a % 2 = 1 ∨ b % 2 = 1 := by omega
    rcases hodd with ha | hb
    · have ha9 := odd_divisor_nine a k ha ⟨b, hprod.symm⟩
      have hd : (a * b) % 16 = 0 := Nat.mod_eq_zero_of_dvd hab16
      rcases ha9 with rfl | rfl | rfl
      · norm_num at * <;> omega
      · norm_num at * <;> omega
      · have hb_eq : b = (2 ^ k) ^ 2 := by omega
        have heq' : 40 * t ^ 2 + 24 * t + 48 = (2 ^ k) ^ 2 + 4 * 2 ^ k := by omega
        exact family_seven_mod33 t k (congrArg (fun n : ℕ => n % 33) heq')
    · have hb9 := odd_divisor_nine b k hb ⟨a, by simpa [Nat.mul_comm] using hprod.symm⟩
      rcases hb9 with rfl | rfl | rfl <;> norm_num at * <;> nlinarith

theorem non_diagonal_three_infinite :
    Set.Infinite {n : ℕ |
      7 < n ∧ n % 8 = 3 ∧
      ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) ∧
      ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
        (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
        d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z)} := by
  apply quadratic_family_infinite.mono
  rintro n ⟨t, rfl⟩
  dsimp only
  refine ⟨by nlinarith, by omega, family_nondiagonal t, quadratic_family t⟩

theorem non_diagonal_seven_infinite :
    Set.Infinite {n : ℕ |
      7 < n ∧ n % 8 = 7 ∧
      ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) ∧
      ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
        (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
        d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z)} := by
  apply quadratic_family_seven_infinite.mono
  rintro n ⟨t, rfl⟩
  dsimp only
  exact ⟨by nlinarith, by omega, family_seven_nondiagonal t, quadratic_family_seven t⟩

lemma third_family (t : ℕ) :
    ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < 120 * t ^ 2 + 152 * t + 51 ∧
      (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
      d * (2 * (120 * t ^ 2 + 152 * t + 51) + d) =
        4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z) := by
  refine ⟨2, 12 * t + 7, 3, 0, by omega, by omega, ?_, Or.inl (by norm_num), ?_⟩
  · nlinarith
  · ring

lemma fourth_family (t : ℕ) :
    ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < 120 * t ^ 2 + 32 * t + 15 ∧
      (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
      d * (2 * (120 * t ^ 2 + 32 * t + 15) + d) =
        4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z) := by
  refine ⟨4, 12 * t + 1, 3, 1, by omega, by omega, ?_, Or.inl (by norm_num), ?_⟩
  · nlinarith
  · ring

lemma pow_two_mod7 (k : ℕ) : 2 ^ k % 7 = 2 ^ (k % 3) % 7 := by
  have hk : k = 3 * (k / 3) + k % 3 := by omega
  conv_lhs => rw [hk, pow_add, pow_mul]
  simp [Nat.mul_mod, Nat.pow_mod]

lemma pow_two_mod23 (k : ℕ) : 2 ^ k % 23 = 2 ^ (k % 11) % 23 := by
  have hk : k = 11 * (k / 11) + k % 11 := by omega
  conv_lhs => rw [hk, pow_add, pow_mul]
  simp [Nat.mul_mod, Nat.pow_mod]

lemma fourth_family_mod7 (t k : ℕ) :
    (120 * t ^ 2 + 32 * t + 24) % 7 ≠ ((2 ^ k) ^ 2 + 4 * 2 ^ k) % 7 := by
  have hf : ∀ x ∈ Finset.range 7, ∀ y ∈ Finset.range 3,
      (120 * x ^ 2 + 32 * x + 24) % 7 ≠ ((2 ^ y) ^ 2 + 4 * 2 ^ y) % 7 := by decide
  have ht : t % 7 ∈ Finset.range 7 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hk : k % 3 ∈ Finset.range 3 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := hf (t % 7) ht (k % 3) hk
  have hp := pow_two_mod7 k
  have htmod : (120 * t ^ 2 + 32 * t + 24) % 7 =
      (120 * (t % 7) ^ 2 + 32 * (t % 7) + 24) % 7 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have hpmod : ((2 ^ k) ^ 2 + 4 * 2 ^ k) % 7 =
      ((2 ^ (k % 3)) ^ 2 + 4 * 2 ^ (k % 3)) % 7 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hp]
  rw [htmod, hpmod]
  exact h

lemma fourth_family_mod23 (t k : ℕ) :
    (120 * t ^ 2 + 32 * t + 16) % 23 ≠ (9 * (2 ^ k) ^ 2 + 4 * 2 ^ k) % 23 := by
  have hf : ∀ x ∈ Finset.range 23, ∀ y ∈ Finset.range 11,
      (120 * x ^ 2 + 32 * x + 16) % 23 ≠ (9 * (2 ^ y) ^ 2 + 4 * 2 ^ y) % 23 := by decide
  have ht : t % 23 ∈ Finset.range 23 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hk : k % 11 ∈ Finset.range 11 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := hf (t % 23) ht (k % 11) hk
  have hp := pow_two_mod23 k
  have htmod : (120 * t ^ 2 + 32 * t + 16) % 23 =
      (120 * (t % 23) ^ 2 + 32 * (t % 23) + 16) % 23 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have hpmod : (9 * (2 ^ k) ^ 2 + 4 * 2 ^ k) % 23 =
      (9 * (2 ^ (k % 11)) ^ 2 + 4 * 2 ^ (k % 11)) % 23 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hp]
  rw [htmod, hpmod]
  exact h

theorem third_family_nondiagonal (t : ℕ) :
    ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧
      (120 * t ^ 2 + 152 * t + 51) + a = 4 * 2 ^ k + b) := by
  apply diagonal_mod8_three_only43 _ (by omega)
  intro heq
  nlinarith

theorem fourth_family_nondiagonal (t : ℕ) :
    ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧
      (120 * t ^ 2 + 32 * t + 15) + a = 4 * 2 ^ k + b) := by
  intro h
  have hn : (120 * t ^ 2 + 32 * t + 15) % 8 = 7 := by omega
  obtain ⟨k, hk, h1 | h9⟩ := (diagonal_mod8_seven_classification _ hn).mp h
  · have eq : 120 * t ^ 2 + 32 * t + 16 = 9 * (2 ^ k) ^ 2 + 4 * 2 ^ k := by omega
    exact fourth_family_mod23 t k (congrArg (fun n : ℕ => n % 23) eq)
  · have eq : 120 * t ^ 2 + 32 * t + 24 = (2 ^ k) ^ 2 + 4 * 2 ^ k := by omega
    exact fourth_family_mod7 t k (congrArg (fun n : ℕ => n % 7) eq)

lemma old_three_mod3 (s : ℕ) : (40 * s ^ 2 + 64 * s + 35) % 3 ≠ 0 := by
  have hs : s % 3 < 3 := Nat.mod_lt _ (by decide)
  have he : (40 * s ^ 2 + 64 * s + 35) % 3 =
      ((s % 3) ^ 2 + s % 3 + 2) % 3 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  rw [he]
  interval_cases h : s % 3 <;> norm_num [h]

lemma old_seven_mod3 (s : ℕ) : (40 * s ^ 2 + 24 * s + 39) % 3 ≠ 2 := by
  have hs : s % 3 < 3 := Nat.mod_lt _ (by decide)
  have he : (40 * s ^ 2 + 24 * s + 39) % 3 = (s % 3) ^ 2 % 3 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  rw [he]
  interval_cases h : s % 3 <;> norm_num [h]

lemma third_fresh (t : ℕ) :
    ¬ (∃ s : ℕ, 120 * (3 * t) ^ 2 + 152 * (3 * t) + 51 = 40 * s ^ 2 + 64 * s + 35) := by
  rintro ⟨s, heq⟩
  have hnew : (120 * (3 * t) ^ 2 + 152 * (3 * t) + 51) % 3 = 0 := by omega
  have hold := old_three_mod3 s
  rw [heq] at hnew
  exact hold hnew

lemma fourth_fresh (t : ℕ) :
    ¬ (∃ s : ℕ, 120 * (3 * t + 1) ^ 2 + 32 * (3 * t + 1) + 15 = 40 * s ^ 2 + 24 * s + 39) := by
  rintro ⟨s, heq⟩
  have hnew : (120 * (3 * t + 1) ^ 2 + 32 * (3 * t + 1) + 15) % 3 = 2 := by omega
  have hold := old_seven_mod3 s
  rw [heq] at hnew
  exact hold hnew

lemma third_fresh_strictMono : StrictMono (fun t : ℕ => 120 * (3 * t) ^ 2 + 152 * (3 * t) + 51) := by
  intro a b hab
  have hs : (3 * a) ^ 2 ≤ (3 * b) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

lemma fourth_fresh_strictMono : StrictMono (fun t : ℕ => 120 * (3 * t + 1) ^ 2 + 32 * (3 * t + 1) + 15) := by
  intro a b hab
  have hs : (3 * a + 1) ^ 2 ≤ (3 * b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith


theorem third_fresh_infinite :
    Set.Infinite {n : ℕ |
      7 < n ∧ n % 8 = 3 ∧ n ≠ 43 ∧
      ¬ (∃ s : ℕ, n = 40 * s ^ 2 + 64 * s + 35) ∧
      ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) ∧
      ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
        (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
        d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z)} := by
  apply (Set.infinite_range_of_injective third_fresh_strictMono.injective).mono
  rintro n ⟨t, rfl⟩
  dsimp only
  refine ⟨by nlinarith, by omega, by nlinarith, third_fresh t, ?_, ?_⟩
  · exact third_family_nondiagonal (3 * t)
  · exact third_family (3 * t)

theorem fourth_fresh_infinite :
    Set.Infinite {n : ℕ |
      7 < n ∧ n % 8 = 7 ∧
      ¬ (∃ s : ℕ, n = 40 * s ^ 2 + 24 * s + 39) ∧
      ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) ∧
      ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
        (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
        d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z)} := by
  apply (Set.infinite_range_of_injective fourth_fresh_strictMono.injective).mono
  rintro n ⟨t, rfl⟩
  dsimp only
  exact ⟨by nlinarith, by omega, fourth_fresh t, fourth_family_nondiagonal (3 * t + 1),
    fourth_family (3 * t + 1)⟩

lemma small_witness (n : ℕ) (hn : 7 < n) (hbound : n < 512) (hm : n % 4 = 3) :
    ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
      (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
      d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z) := by
  let table : List (ℕ × ℕ × ℕ × ℕ) := [
    (2, 4, 6, 0),
    (2, 8, 14, 0),
    (2, 7, 9, 0),
    (8, 8, 18, 2),
    (2, 8, 8, 0),
    (7, 4, 6, 1),
    (2, 3, 1, 0),
    (4, 1, 1, 1),
    (2, 11, 9, 0),
    (2, 28, 48, 0),
    (2, 7, 3, 0),
    (4, 20, 24, 1),
    (11, 4, 6, 1),
    (4, 13, 9, 1),
    (19, 8, 18, 2),
    (8, 21, 23, 2),
    (4, 40, 64, 1),
    (2, 52, 94, 0),
    (11, 8, 6, 2),
    (2, 20, 14, 0),
    (22, 4, 14, 1),
    (2, 15, 7, 0),
    (3, 8, 2, 2),
    (4, 5, 1, 1),
    (4, 8, 2, 1),
    (32, 4, 24, 1),
    (2, 11, 3, 0),
    (4, 40, 42, 1),
    (2, 16, 6, 0),
    (4, 64, 96, 1),
    (2, 56, 72, 0),
    (31, 4, 18, 1),
    (2, 7, 1, 0),
    (32, 4, 18, 1),
    (19, 4, 6, 1),
    (2, 76, 112, 0),
    (2, 75, 107, 0),
    (2, 35, 23, 0),
    (8, 37, 27, 2),
    (4, 13, 3, 1),
    (2, 52, 48, 0),
    (55, 8, 46, 2),
    (12, 4, 2, 1),
    (2, 104, 168, 0),
    (2, 20, 6, 0),
    (2, 99, 149, 0),
    (4, 37, 21, 1),
    (2, 92, 126, 0),
    (2, 24, 8, 0),
    (23, 4, 6, 1),
    (4, 12, 2, 1),
    (40, 4, 18, 1),
    (2, 95, 123, 0),
    (2, 119, 183, 0),
    (2, 92, 112, 0),
    (4, 61, 49, 1),
    (76, 8, 64, 2),
    (4, 44, 24, 1),
    (64, 4, 42, 1),
    (4, 9, 1, 1),
    (4, 68, 56, 1),
    (2, 43, 21, 0),
    (26, 4, 6, 1),
    (2, 36, 14, 0),
    (44, 8, 18, 2),
    (4, 17, 3, 1),
    (2, 183, 329, 0),
    (4, 109, 129, 1),
    (35, 4, 10, 1),
    (2, 27, 7, 0),
    (90, 4, 70, 1),
    (16, 4, 2, 1),
    (2, 127, 161, 0),
    (84, 4, 58, 1),
    (43, 4, 14, 1),
    (2, 192, 328, 0),
    (118, 4, 112, 1),
    (8, 44, 18, 2),
    (2, 11, 1, 0),
    (2, 83, 63, 0),
    (2, 119, 129, 0),
    (76, 4, 42, 1),
    (98, 8, 72, 2),
    (82, 4, 48, 1),
    (8, 9, 1, 2),
    (2, 32, 8, 0),
    (2, 28, 6, 0),
    (2, 167, 229, 0),
    (40, 4, 10, 1),
    (79, 8, 42, 2),
    (92, 4, 56, 1),
    (86, 4, 48, 1),
    (40, 8, 10, 2),
    (31, 8, 6, 2),
    (70, 4, 30, 1),
    (8, 53, 21, 2),
    (2, 163, 201, 0),
    (2, 152, 174, 0),
    (19, 4, 2, 1),
    (2, 55, 21, 0),
    (2, 167, 203, 0),
    (4, 257, 441, 1),
    (2, 152, 166, 0),
    (38, 8, 8, 2),
    (4, 33, 7, 1),
    (4, 197, 267, 1),
    (4, 221, 327, 1),
    (170, 8, 168, 2),
    (20, 4, 2, 1),
    (68, 4, 24, 1),
    (2, 139, 129, 0),
    (2, 48, 14, 0),
    (2, 32, 6, 0),
    (4, 313, 569, 1),
    (2, 23, 3, 0),
    (4, 13, 1, 1),
    (146, 4, 112, 1),
    (92, 4, 42, 1),
    (54, 8, 14, 2),
    (55, 4, 14, 1),
    (162, 4, 134, 1),
    (184, 16, 178, 3),
    (4, 61, 21, 1),
    (64, 28, 24, 5),
    (99, 4, 46, 1),
    (2, 92, 48, 0)]
  have hc : ∀ i : Fin 126,
      let (y, z, d, k) := table.getD i.val (0, 0, 0, 0)
      0 < y ∧ 0 < z ∧ y + z < 11 + 4 * i.val ∧
        (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
        d * (2 * (11 + 4 * i.val) + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z) := by
    decide +kernel
  have hi : (n - 11) / 4 < 126 := by omega
  have heq : 11 + 4 * ((n - 11) / 4) = n := by omega
  have h := hc ⟨(n - 11) / 4, hi⟩
  simp only [heq] at h
  rcases hval : table.getD ((n - 11) / 4) (0, 0, 0, 0) with ⟨y, z, d, k⟩
  simp only [hval] at h
  exact ⟨y, z, d, k, h⟩

def H1 : Prop := ∀ n : ℕ, 512 ≤ n → n % 8 = 3 → n ≠ 43 →
  ¬ (∃ t : ℕ, n = 40 * t ^ 2 + 64 * t + 35) →
  ¬ (∃ t : ℕ, n = 120 * t ^ 2 + 152 * t + 51) →
  ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
    (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
    d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z)

def H2 : Prop := ∀ n : ℕ, 512 ≤ n → n % 8 = 7 →
  ¬ (∃ k : ℕ, 2 ≤ k ∧
    (n + 1 = 4 * 2 ^ k + 9 * (2 ^ k) ^ 2 ∨ n + 9 = 4 * 2 ^ k + (2 ^ k) ^ 2)) →
  ¬ (∃ t : ℕ, n = 40 * t ^ 2 + 24 * t + 39) →
  ¬ (∃ t : ℕ, n = 120 * t ^ 2 + 32 * t + 15) →
  ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
    (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
    d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z)

theorem main : H1 → H2 → OMA.R_oeis_a343950_R1_H2_R1.H2 := by
  intro h1 h2 n hn hmod hdiag
  by_cases hsmall : n < 512
  · exact small_witness n hn hsmall hmod
  have hlarge : 512 ≤ n := by omega
  by_cases hfamily : ∃ t : ℕ, n = 40 * t ^ 2 + 64 * t + 35
  · obtain ⟨t, rfl⟩ := hfamily
    exact quadratic_family t
  · by_cases hfamily7 : ∃ t : ℕ, n = 40 * t ^ 2 + 24 * t + 39
    · obtain ⟨t, rfl⟩ := hfamily7
      exact quadratic_family_seven t
    · by_cases hfamily3new : ∃ t : ℕ, n = 120 * t ^ 2 + 152 * t + 51
      · obtain ⟨t, rfl⟩ := hfamily3new
        exact third_family t
      · by_cases hfamily7new : ∃ t : ℕ, n = 120 * t ^ 2 + 32 * t + 15
        · obtain ⟨t, rfl⟩ := hfamily7new
          exact fourth_family t
        · have hmod8 : n % 8 = 3 ∨ n % 8 = 7 := by omega
          rcases hmod8 with h3 | h7
          · have h43 : n ≠ 43 := by
              intro heq
              exact hdiag ((diagonal_mod8_three_iff n h3).mpr heq)
            exact h1 n hlarge h3 h43 hfamily hfamily3new
          · have hclasses : ¬ (∃ k : ℕ, 2 ≤ k ∧
                (n + 1 = 4 * 2 ^ k + 9 * (2 ^ k) ^ 2 ∨ n + 9 = 4 * 2 ^ k + (2 ^ k) ^ 2)) := by
              intro h
              exact hdiag ((diagonal_mod8_seven_classification n h7).mpr h)
            exact h2 n hlarge h7 hclasses hfamily7 hfamily7new

end OMA.R_oeis_a343950_R1_H2_R1_H2_R1
