import OMAReductions.R_oeis_a003679_R3

-- Finite certificate: bitset of sums of three pentagonal numbers below 33067 (kernel-checked).

namespace OMA.F1A003679

open OMA.S_oeis_a003679

/-! Bitset certificate: the sums of three pentagonal numbers below 33067 form the set bits of
`S3`, built by three shift-or passes over `pent 0, ..., pent 148`. -/

theorem fold_bit (f : ℕ → ℕ) (X n : ℕ) : ∀ (L : List ℕ) (init : ℕ),
    (L.foldl (fun acc a => acc ||| (X <<< f a)) init).testBit n = true ↔
      (init.testBit n = true ∨ ∃ a ∈ L, f a ≤ n ∧ X.testBit (n - f a) = true)
  | [], init => by simp
  | a :: L, init => by
    rw [List.foldl_cons, fold_bit f X n L, Nat.testBit_or, Nat.testBit_shiftLeft]
    constructor
    · rintro (h | ⟨b, hb, h1, h2⟩)
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · exact Or.inl h
        · rw [Bool.and_eq_true, decide_eq_true_iff] at h
          exact Or.inr ⟨a, List.mem_cons_self, h.1, h.2⟩
      · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, h1, h2⟩
    · rintro (h | ⟨b, hb, h1, h2⟩)
      · exact Or.inl (by rw [h, Bool.true_or])
      · rcases List.mem_cons.mp hb with rfl | hb
        · refine Or.inl ?_
          rw [Bool.or_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff]
          exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨b, hb, h1, h2⟩

def P (X : ℕ) : ℕ := (List.range 149).foldl (fun acc a => acc ||| (X <<< pent a)) 0

theorem P_bit (X n : ℕ) : (P X).testBit n = true ↔
    ∃ a, a < 149 ∧ pent a ≤ n ∧ X.testBit (n - pent a) = true := by
  unfold P
  rw [fold_bit pent X n]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]

def S3 : ℕ := P (P (P 1))

theorem S3_bit (n : ℕ) : S3.testBit n = true ↔
    ∃ a b c, a < 149 ∧ b < 149 ∧ c < 149 ∧ n = pent a + pent b + pent c := by
  unfold S3
  constructor
  · intro h
    obtain ⟨c, hc, hc1, h⟩ := (P_bit _ _).mp h
    obtain ⟨b, hb, hb1, h⟩ := (P_bit _ _).mp h
    obtain ⟨a, ha, ha1, h⟩ := (P_bit _ _).mp h
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨a, b, c, ha, hb, hc, by omega⟩
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    refine (P_bit _ _).mpr ⟨c, hc, by omega, ?_⟩
    refine (P_bit _ _).mpr ⟨b, hb, by omega, ?_⟩
    refine (P_bit _ _).mpr ⟨a, ha, by omega, ?_⟩
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega

/-- The 210 numbers below 33067 that are not sums of three pentagonal numbers. -/
def E : List ℕ := [
  4, 8, 9, 16, 19, 20, 21, 26, 30, 31, 33, 38, 42, 43, 50, 54, 55, 60, 65, 67, 77, 81, 84, 88,
  89, 90, 96, 99, 100, 101, 111, 112, 113, 120, 125, 131, 135, 138, 142, 154, 159, 160, 166,
  170, 171, 183, 195, 204, 205, 207, 217, 224, 225, 226, 229, 230, 236, 240, 241, 243, 255, 265,
  275, 277, 286, 306, 308, 345, 346, 348, 359, 371, 375, 383, 395, 396, 402, 417, 418, 429, 436,
  440, 441, 450, 453, 486, 491, 520, 523, 525, 536, 551, 558, 561, 573, 597, 615, 619, 631, 643,
  648, 655, 680, 681, 690, 696, 701, 761, 810, 840, 843, 846, 890, 894, 905, 906, 951, 975, 985,
  987, 1056, 1059, 1095, 1110, 1125, 1165, 1200, 1222, 1251, 1265, 1321, 1381, 1395, 1413, 1416,
  1425, 1441, 1463, 1536, 1551, 1563, 1600, 1621, 1676, 1686, 1698, 1737, 1749, 1771, 1776,
  1836, 1840, 1866, 1911, 1935, 1975, 2025, 2033, 2073, 2126, 2130, 2221, 2310, 2361, 2398,
  2448, 2487, 2505, 2580, 2706, 2736, 2841, 2861, 2910, 2985, 2991, 3010, 3171, 3201, 3210,
  3480, 3618, 3801, 3831, 3861, 3948, 4061, 4191, 4300, 4380, 4601, 4776, 4876, 5118, 5341,
  5346, 5715, 5829, 6075, 6096, 6225, 6430, 6600, 8055, 8691, 10911, 15216, 18750, 20250, 33066]

def EM : ℕ := E.foldl (fun acc e => acc ||| (1 <<< id e)) 0

theorem EM_bit (n : ℕ) : EM.testBit n = true ↔ n ∈ E := by
  unfold EM
  rw [fold_bit id 1 n]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, id,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨a, h1, h2, h3⟩
    have : n = a := by omega
    exact this ▸ h1
  · intro h; exact ⟨n, h, le_rfl, Nat.sub_self n⟩

/-- The certificate: below 33067 the set bits of `S3` are exactly the complement of `E`. -/
theorem cert : S3 &&& (2 ^ 33067 - 1) = (2 ^ 33067 - 1) ^^^ EM := by decide +kernel

theorem S3_iff (n : ℕ) (hn : n < 33067) : S3.testBit n = true ↔ n ∉ E := by
  have h := congrArg (fun x => x.testBit n) cert
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hn,
    decide_true, Bool.and_true, Bool.true_xor] at h
  rw [h, Bool.not_eq_true', ← Bool.not_eq_true, EM_bit]

theorem pent_mono' {k l : ℕ} (h : k ≤ l) : pent k ≤ pent l := by
  unfold pent
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem idx_lt {n a : ℕ} (hn : n ≤ 33066) (h : pent a ≤ n) : a < 149 := by
  by_contra hlt
  have h1 : pent 149 ≤ pent a := pent_mono' (by omega)
  have h2 : pent 149 = 33227 := by unfold pent; norm_num
  omega

theorem key (n : ℕ) (hn : n ≤ 33066) : n ∈ NotSum3 ↔ n ∈ E := by
  classical
  have hn3 : (n ∈ NotSum3) ↔ ¬ ∃ a b c : ℕ, n = pent a + pent b + pent c := Iff.rfl
  rw [hn3, ← not_iff_not, not_not, ← S3_iff n (by omega), S3_bit]
  constructor
  · rintro ⟨a, b, c, h⟩
    exact ⟨a, b, c, idx_lt hn (by omega), idx_lt hn (by omega), idx_lt hn (by omega), h⟩
  · rintro ⟨a, b, c, -, -, -, h⟩
    exact ⟨a, b, c, h⟩

theorem E_le : ∀ n ∈ E, n ≤ 33066 := by decide +kernel

theorem H2_holds : OMA.R_oeis_a003679_R3.H2 := by
  have hset : NotSum3 ∩ Set.Iic 33066 = ((E.toFinset : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩; exact (key n h2).mp h1
    · intro h; exact ⟨(key n (E_le n h)).mpr h, E_le n h⟩
  refine ⟨?_, (key 33066 le_rfl).mpr (by decide +kernel)⟩
  rw [hset, Set.ncard_coe_finset]
  decide +kernel

end OMA.F1A003679

theorem OMA.solution : OMA.R_oeis_a003679_R3.H2 := OMA.F1A003679.H2_holds
