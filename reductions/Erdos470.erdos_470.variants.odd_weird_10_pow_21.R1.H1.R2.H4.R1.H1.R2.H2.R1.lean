import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2
import Mathlib

/-! Split of the parent H2 (small excess E = sigma(n) - 2n below 80, E = 2 mod 4) by the value of E.
The 20 possible values of E are shared out over four pieces, so each piece is one kernel-checked
search of about three minutes. Each piece states, for its values of E, that every n of the parent
shape (below 10^21, odd, 3 divides n, ten prime factors, 3-adic valuation from 1 to 21) with
sigma(n) = 2n + E has a divisor in the parent's core list for E (for E = 2 the list is empty,
so that piece says no such n exists). main checks that the four lists are exactly the parent's
lists and that the four pieces cover every allowed E. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2_H2_R1

open ArithmeticFunction

/-- Excess 2, 10, 22, 26, 66, 62, 34: every n of the parent shape with that excess has one of the listed cores as a divisor. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 ∈ Finset.Icc 1 21 →
    ∀ p ∈ ([(2, []),
      (10, [9, 21]),
      (22, [21, 57, 117, 195, 255]),
      (26, [69, 75, 105, 117, 153, 165, 255, 399]),
      (66, [45, 63, 105, 165, 171, 195, 231, 255, 285, 351, 429, 477, 561, 627, 645, 705, 777, 783, 861, 897, 915, 957, 1239, 1725, 1911, 1989, 2067, 2277, 2451, 2499, 2679, 2775, 2967, 3075, 3219, 4257, 4641, 4797, 5031, 5187, 5661, 6417, 7917, 8463, 9177, 11739, 12765, 13485, 22971, 23529, 28101]),
      (62, [45, 105, 117, 165, 177, 183, 195, 231, 273, 285, 357, 441, 477, 561, 615, 621, 645, 651, 705, 741, 777, 795, 837, 861, 897, 957, 1275, 1551, 1827, 1881, 2091, 2175, 2325, 2451, 2709, 2775, 3591, 4059, 5301, 6003, 7395, 9435, 10695, 14007, 15873, 19227, 19437, 20553, 22287, 27531]),
      (34, [33, 63, 75, 93, 105, 195, 273, 285, 435, 483, 663, 765])] : List (ℕ × List ℕ)),
    sigma 1 n = 2 * n + p.1 → ∃ b ∈ p.2, b ∣ n

/-- Excess 30, 70, 58, 46: every n of the parent shape with that excess has one of the listed cores as a divisor. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 ∈ Finset.Icc 1 21 →
    ∀ p ∈ ([(30, [27, 45, 63, 75, 87, 105, 153, 165, 399, 483, 627, 663]),
      (70, [45, 63, 69, 147, 165, 171, 195, 201, 255, 273, 297, 351, 525, 549, 663, 705, 741, 837, 861, 915, 969, 1161, 1209, 1221, 1239, 1287, 1683, 1947, 1995, 2067, 2175, 2679, 2703, 2775, 3045, 3075, 3219, 3255, 3567, 3885, 3927, 4389, 4515, 4653, 5499, 6273, 6579, 6699, 7161, 8091, 8835, 10353, 11067, 11571, 12255, 15351, 17157, 18447, 18879, 23001]),
      (58, [45, 57, 105, 165, 189, 195, 231, 357, 429, 441, 555, 609, 645, 777, 795, 819, 837, 987, 1275, 1419, 1551, 1599, 1887, 2091, 2139, 2175, 2583, 3663, 4437, 4743, 5049, 5865, 5967, 6279, 10005, 16269]),
      (46, [45, 75, 99, 105, 129, 189, 273, 333, 345, 357, 429, 465, 513, 555, 615, 1023, 1131, 1311, 1479, 1827, 2691, 2805, 2907, 3135, 3315, 4785])] : List (ℕ × List ℕ)),
    sigma 1 n = 2 * n + p.1 → ∃ b ∈ p.2, b ∣ n

/-- Excess 18, 14, 74, 54, 42: every n of the parent shape with that excess has one of the listed cores as a divisor. -/
def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 ∈ Finset.Icc 1 21 →
    ∀ p ∈ ([(18, [15, 51, 231]),
      (14, [33, 39, 45]),
      (74, [45, 63, 105, 147, 165, 195, 213, 219, 255, 273, 297, 345, 549, 741, 795, 885, 903, 957, 969, 999, 1113, 1161, 1173, 1209, 1221, 1269, 1353, 1407, 1683, 1947, 1989, 2175, 2325, 2379, 2691, 2703, 3069, 3075, 3225, 3243, 3567, 3927, 3999, 4389, 5247, 5313, 7161, 7191, 7293, 7353, 8487, 8835, 9177, 9867, 10353, 10545, 12369, 13311, 13395, 14007, 16095, 16779, 17205, 18753, 19803, 20163, 22533, 24123, 26961, 27183, 28509, 33189, 38019, 40641]),
      (54, [45, 51, 99, 105, 159, 165, 195, 231, 369, 429, 465, 483, 609, 621, 819, 903, 987, 1419, 1443, 1599, 1725, 1767, 2139, 2175, 2331, 3393, 3591, 3627, 3933, 5187, 8265, 8463, 14421]),
      (42, [39, 99, 105, 123, 135, 165, 225, 231, 261, 285, 345, 357, 555, 651, 765, 1023, 1275, 1311, 1449])] : List (ℕ × List ℕ)),
    sigma 1 n = 2 * n + p.1 → ∃ b ∈ p.2, b ∣ n

/-- Excess 6, 78, 50, 38: every n of the parent shape with that excess has one of the listed cores as a divisor. -/
def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 ∈ Finset.Icc 1 21 →
    ∀ p ∈ ([(6, [15]),
      (78, [45, 75, 105, 147, 153, 165, 195, 207, 231, 285, 345, 351, 357, 399, 885, 897, 969, 987, 1023, 1095, 1107, 1113, 1173, 1269, 1353, 1407, 1491, 1881, 2211, 2331, 2379, 2583, 3111, 3363, 3393, 3717, 3843, 3999, 4371, 4551, 5481, 5859, 6201, 7293, 7917, 8037, 8127, 8463, 9435, 9657, 10101, 10323, 10455, 10965, 10989, 11193, 11739, 12441, 13485, 13515, 14421, 14877, 14973, 15903, 17835, 18705, 19065, 22737, 24087, 24969, 26367, 29469, 31161, 31863, 32637, 35409, 45849, 82251]),
      (50, [45, 105, 141, 147, 165, 273, 297, 333, 351, 369, 399, 429, 435, 465, 513, 561, 609, 615, 621, 693, 903, 1071, 1275, 1425, 1443, 1479, 1767, 1953, 2871, 3315, 3519, 3705, 6555, 7161, 8211, 12597]),
      (38, [63, 105, 111, 165, 225, 255, 261, 273, 285, 297, 345, 357, 435, 585, 651, 759, 975, 1683, 4389])] : List (ℕ × List ℕ)),
    sigma 1 n = 2 * n + p.1 → ∃ b ∈ p.2, b ∣ n

theorem bridge144 {ex : ℕ → ℕ} {lc : ℕ → List ℕ} (hex : ∀ n, ex n = sigma 1 n - 2 * n)
    (h : ∀ n < 10 ^ 21, Odd n → 3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 ∈ Finset.Icc 1 21 →
      ∀ e, sigma 1 n = 2 * n + e → e % 4 = 2 → e < 80 → ∃ b ∈ lc e, b ∣ n) :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 ∈ Finset.Icc 1 21 →
      ex n % 4 = 2 → ex n < 80 → ∃ b ∈ lc (ex n), b ∣ n := by
  intro n hn ho _ _ h3 hc hf h4 h80
  rw [hex] at h4 h80 ⊢
  exact h n hn ho h3 hc hf _ (by omega) h4 h80

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2.H2 := by
  intro k1 k2 k3 k4
  refine bridge144 (fun _ => rfl) ?_
  intro n hn ho h3 hc hf e he h4 h80
  have hE : e = 2 ∨ e = 6 ∨ e = 10 ∨ e = 14 ∨ e = 18 ∨ e = 22 ∨ e = 26 ∨ e = 30 ∨ e = 34 ∨ e = 38 ∨ e = 42 ∨ e = 46 ∨ e = 50 ∨ e = 54 ∨ e = 58 ∨ e = 62 ∨ e = 66 ∨ e = 70 ∨ e = 74 ∨ e = 78 := by omega
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨b, hb, hbn⟩ := k1 n hn ho h3 hc hf (2, []) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k4 n hn ho h3 hc hf (6, [15]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k1 n hn ho h3 hc hf (10, [9, 21]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k3 n hn ho h3 hc hf (14, [33, 39, 45]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k3 n hn ho h3 hc hf (18, [15, 51, 231]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k1 n hn ho h3 hc hf (22, [21, 57, 117, 195, 255]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k1 n hn ho h3 hc hf (26, [69, 75, 105, 117, 153, 165, 255, 399]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k2 n hn ho h3 hc hf (30, [27, 45, 63, 75, 87, 105, 153, 165, 399, 483, 627, 663]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k1 n hn ho h3 hc hf (34, [33, 63, 75, 93, 105, 195, 273, 285, 435, 483, 663, 765]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k4 n hn ho h3 hc hf (38, [63, 105, 111, 165, 225, 255, 261, 273, 285, 297, 345, 357, 435, 585, 651, 759, 975, 1683, 4389]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k3 n hn ho h3 hc hf (42, [39, 99, 105, 123, 135, 165, 225, 231, 261, 285, 345, 357, 555, 651, 765, 1023, 1275, 1311, 1449]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k2 n hn ho h3 hc hf (46, [45, 75, 99, 105, 129, 189, 273, 333, 345, 357, 429, 465, 513, 555, 615, 1023, 1131, 1311, 1479, 1827, 2691, 2805, 2907, 3135, 3315, 4785]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k4 n hn ho h3 hc hf (50, [45, 105, 141, 147, 165, 273, 297, 333, 351, 369, 399, 429, 435, 465, 513, 561, 609, 615, 621, 693, 903, 1071, 1275, 1425, 1443, 1479, 1767, 1953, 2871, 3315, 3519, 3705, 6555, 7161, 8211, 12597]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k3 n hn ho h3 hc hf (54, [45, 51, 99, 105, 159, 165, 195, 231, 369, 429, 465, 483, 609, 621, 819, 903, 987, 1419, 1443, 1599, 1725, 1767, 2139, 2175, 2331, 3393, 3591, 3627, 3933, 5187, 8265, 8463, 14421]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k2 n hn ho h3 hc hf (58, [45, 57, 105, 165, 189, 195, 231, 357, 429, 441, 555, 609, 645, 777, 795, 819, 837, 987, 1275, 1419, 1551, 1599, 1887, 2091, 2139, 2175, 2583, 3663, 4437, 4743, 5049, 5865, 5967, 6279, 10005, 16269]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k1 n hn ho h3 hc hf (62, [45, 105, 117, 165, 177, 183, 195, 231, 273, 285, 357, 441, 477, 561, 615, 621, 645, 651, 705, 741, 777, 795, 837, 861, 897, 957, 1275, 1551, 1827, 1881, 2091, 2175, 2325, 2451, 2709, 2775, 3591, 4059, 5301, 6003, 7395, 9435, 10695, 14007, 15873, 19227, 19437, 20553, 22287, 27531]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k1 n hn ho h3 hc hf (66, [45, 63, 105, 165, 171, 195, 231, 255, 285, 351, 429, 477, 561, 627, 645, 705, 777, 783, 861, 897, 915, 957, 1239, 1725, 1911, 1989, 2067, 2277, 2451, 2499, 2679, 2775, 2967, 3075, 3219, 4257, 4641, 4797, 5031, 5187, 5661, 6417, 7917, 8463, 9177, 11739, 12765, 13485, 22971, 23529, 28101]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k2 n hn ho h3 hc hf (70, [45, 63, 69, 147, 165, 171, 195, 201, 255, 273, 297, 351, 525, 549, 663, 705, 741, 837, 861, 915, 969, 1161, 1209, 1221, 1239, 1287, 1683, 1947, 1995, 2067, 2175, 2679, 2703, 2775, 3045, 3075, 3219, 3255, 3567, 3885, 3927, 4389, 4515, 4653, 5499, 6273, 6579, 6699, 7161, 8091, 8835, 10353, 11067, 11571, 12255, 15351, 17157, 18447, 18879, 23001]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k3 n hn ho h3 hc hf (74, [45, 63, 105, 147, 165, 195, 213, 219, 255, 273, 297, 345, 549, 741, 795, 885, 903, 957, 969, 999, 1113, 1161, 1173, 1209, 1221, 1269, 1353, 1407, 1683, 1947, 1989, 2175, 2325, 2379, 2691, 2703, 3069, 3075, 3225, 3243, 3567, 3927, 3999, 4389, 5247, 5313, 7161, 7191, 7293, 7353, 8487, 8835, 9177, 9867, 10353, 10545, 12369, 13311, 13395, 14007, 16095, 16779, 17205, 18753, 19803, 20163, 22533, 24123, 26961, 27183, 28509, 33189, 38019, 40641]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel
  · obtain ⟨b, hb, hbn⟩ := k4 n hn ho h3 hc hf (78, [45, 75, 105, 147, 153, 165, 195, 207, 231, 285, 345, 351, 357, 399, 885, 897, 969, 987, 1023, 1095, 1107, 1113, 1173, 1269, 1353, 1407, 1491, 1881, 2211, 2331, 2379, 2583, 3111, 3363, 3393, 3717, 3843, 3999, 4371, 4551, 5481, 5859, 6201, 7293, 7917, 8037, 8127, 8463, 9435, 9657, 10101, 10323, 10455, 10965, 10989, 11193, 11739, 12441, 13485, 13515, 14421, 14877, 14973, 15903, 17835, 18705, 19065, 22737, 24087, 24969, 26367, 29469, 31161, 31863, 32637, 35409, 45849, 82251]) (by decide +kernel) he
    refine ⟨b, ?_, hbn⟩
    clear hbn
    revert hb
    revert b
    decide +kernel

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2_H2_R1
