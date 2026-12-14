import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1

/-!
Separate the valuation-15 slice by the exponent of five. Each of the
45 explicit cases has a checked proper-divisor subset summing to the
abundance excess. The three finite classification hypotheses use the
same abundance-window construction as the preceding valuation-16 slice.

Research by Maurizio Parton with Codex. The reduction and explicit
witness method use the direct parent and the valuation split in #170337.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1

open Finset ArithmeticFunction

private theorem sigma_mul_value {m n a b : ℕ} (hm : sigma 1 m = a) (hn : sigma 1 n = b)
    (hc : Nat.Coprime m n) : sigma 1 (m*n) = a*b :=
  (isMultiplicative_sigma.map_mul_of_coprime hc).trans (congrArg₂ (·*·) hm hn)

private theorem checkedSubset (n e : ℕ) (s : Finset ℕ)
    (h : ∀ d ∈ s, d ∣ n ∧ d < n ∧ d ≤ e) (hs : ∑ d ∈ s, d = e) :
    ∃ t ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ (e : ℤ)),
      (∑ d ∈ t, (d : ℤ)) = (e : ℤ) := by
  refine ⟨s, ?_, ?_⟩
  · intro d hd
    obtain ⟨dvd, lt, le⟩ := h d hd
    exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨dvd, lt⟩, by exact_mod_cast le⟩
  · rw [← Nat.cast_sum]
    exact congrArg (fun value : ℕ => (value : ℤ)) hs

private theorem sigma3 : sigma 1 (3^15) = 21523360 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private theorem sigmaCase0 : sigma 1 7735156660500774705 = 15470313440440320000 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (43^1) = 44 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (79^1) = 80 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 79)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (89^1) = 90 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (137^2) = 18907 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (19^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1) (43^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 43^1) (79^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 43^1 * 79^1) (89^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 43^1 * 79^1 * 89^1) (137^2))
  exact sigma6

private theorem witness0 :
    let E : ℤ := (sigma 1 7735156660500774705 : ℤ) - 2*(7735156660500774705 : ℤ)
    ∃ s ⊆ (7735156660500774705 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase0]
  have hex : ((15470313440440320000 : ℕ) : ℤ) - 2*(7735156660500774705 : ℤ) = ((119438770590 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 7735156660500774705 119438770590 {1, 3, 5, 15, 19,
      27, 43, 45, 57, 79,
      81, 89, 95, 129, 135,
      137, 171, 215, 237, 243,
      267, 285, 387, 395, 405,
      411, 445, 513, 645, 685,
      711, 729, 801, 855, 1161,
      1185, 1215, 1233, 1335, 6011505,
      1108290681, 118324452915}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase1 : sigma 1 12111226364183591025 = 24222453259769856000 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (79^1) = 80 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 79)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (167^1) = 168 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 167)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (367^2) = 135057 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 367)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^2) (19^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 19^1) (79^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 19^1 * 79^1) (167^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 19^1 * 79^1 * 167^1) (367^2))
  exact sigma5

private theorem witness1 :
    let E : ℤ := (sigma 1 12111226364183591025 : ℤ) - 2*(12111226364183591025 : ℤ)
    ∃ s ⊆ (12111226364183591025 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase1]
  have hex : ((24222453259769856000 : ℕ) : ℤ) - 2*(12111226364183591025 : ℤ) = ((531402673950 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 12111226364183591025 531402673950 {3, 9, 15, 19, 25,
      45, 57, 75, 79, 81,
      95, 135, 167, 171, 225,
      237, 243, 367, 395, 405,
      475, 501, 513, 675, 711,
      729, 835, 855, 1101, 1185,
      1215, 1425, 1501, 1503, 1539,
      1835, 1975, 2025, 2133, 2187,
      2505, 3173, 492075, 88750647, 5465814309,
      525847583475}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase2 : sigma 1 19305268554378327525 = 38610538619127820800 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (73^1) = 74 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 73)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (181^1) = 182 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (463^2) = 214833 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 463)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^2) (19^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 19^1) (73^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 19^1 * 73^1) (181^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 19^1 * 73^1 * 181^1) (463^2))
  exact sigma5

private theorem witness2 :
    let E : ℤ := (sigma 1 19305268554378327525 : ℤ) - 2*(19305268554378327525 : ℤ)
    ∃ s ⊆ (19305268554378327525 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase2]
  have hex : ((38610538619127820800 : ℕ) : ℤ) - 2*(19305268554378327525 : ℤ) = ((1510371165750 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 19305268554378327525 1510371165750 {3, 9, 19, 25, 27,
      45, 57, 73, 75, 81,
      95, 135, 181, 219, 225,
      243, 285, 365, 405, 463,
      475, 513, 543, 657, 675,
      729, 855, 905, 1095, 1215,
      1387, 1389, 1425, 1539, 1629,
      1825, 1971, 2025, 2187, 2315,
      2565, 3285, 3439, 3645, 4161,
      4167, 4275, 4525, 4617, 4887,
      3215535, 96195195, 17411330295, 1492860356775}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase3 : sigma 1 44527282180589181519 = 89054568024634517760 := by
  have h1 : sigma 1 (7^2) = 57 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (13^1) = 14 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (233^1) = 234 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 233)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1109^2) = 1230991 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1109)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^2) (13^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 13^1) (17^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 13^1 * 17^1) (233^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 13^1 * 17^1 * 233^1) (1109^2))
  exact sigma5

private theorem witness3 :
    let E : ℤ := (sigma 1 44527282180589181519 : ℤ) - 2*(44527282180589181519 : ℤ)
    ∃ s ⊆ (44527282180589181519 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase3]
  have hex : ((89054568024634517760 : ℕ) : ℤ) - 2*(44527282180589181519 : ℤ) = ((3663456154722 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 44527282180589181519 3663456154722 {7, 9, 13, 17, 27,
      39, 49, 51, 63, 91,
      117, 119, 147, 153, 189,
      221, 233, 243, 273, 351,
      357, 441, 459, 567, 637,
      663, 699, 729, 819, 833,
      1053, 1071, 1109, 1323, 1377,
      1547, 1631, 1911, 1989, 16977681,
      104900240133, 3558538915281}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase4 : sigma 1 44649032720882076135 = 89298067454203207680 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (61^1) = 62 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (911^1) = 912 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 911)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1009^2) = 1019091 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1009)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (61^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 61^1) (911^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 61^1 * 911^1) (1009^2))
  exact sigma5

private theorem witness4 :
    let E : ℤ := (sigma 1 44649032720882076135 : ℤ) - 2*(44649032720882076135 : ℤ)
    ∃ s ⊆ (44649032720882076135 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase4]
  have hex : ((89298067454203207680 : ℕ) : ℤ) - 2*(44649032720882076135 : ℤ) = ((2012439055410 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 44649032720882076135 2012439055410 {5, 9, 11, 15, 27,
      33, 45, 55, 61, 99,
      135, 165, 183, 243, 297,
      305, 405, 495, 549, 671,
      729, 891, 911, 915, 1009,
      1215, 1485, 1647, 2013, 81729,
      11198891, 822602385, 27755213805, 1983849943977}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase5 : sigma 1 48877600531341373605 = 97755202539736519680 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (61^1) = 62 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (853^1) = 854 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 853)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1091^2) = 1191373 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1091)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (61^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 61^1) (853^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 61^1 * 853^1) (1091^2))
  exact sigma5

private theorem witness5 :
    let E : ℤ := (sigma 1 48877600531341373605 : ℤ) - 2*(48877600531341373605 : ℤ)
    ∃ s ⊆ (48877600531341373605 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase5]
  have hex : ((97755202539736519680 : ℕ) : ℤ) - 2*(48877600531341373605 : ℤ) = ((1477053772470 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 48877600531341373605 1477053772470 {3, 9, 15, 27, 33,
      45, 55, 61, 81, 99,
      135, 165, 243, 297, 305,
      405, 495, 549, 671, 729,
      853, 891, 915, 1091, 1215,
      120285, 4860405, 198109395, 47724316695, 1429126356303}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase6 : sigma 1 49043706003147884301 = 98087415557945425920 := by
  have h1 : sigma 1 (7^1) = 8 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (13^1) = 14 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (31^1) = 32 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (41^1) = 42 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (43^1) = 44 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (829^2) = 688071 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 829)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^1) (13^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 13^1) (31^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 13^1 * 31^1) (41^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 13^1 * 31^1 * 41^1) (43^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 13^1 * 31^1 * 41^1 * 43^1) (829^2))
  exact sigma6

private theorem witness6 :
    let E : ℤ := (sigma 1 49043706003147884301 : ℤ) - 2*(49043706003147884301 : ℤ)
    ∃ s ⊆ (49043706003147884301 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase6]
  have hex : ((98087415557945425920 : ℕ) : ℤ) - 2*(49043706003147884301 : ℤ) = ((3551649657318 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 49043706003147884301 3551649657318 {3, 7, 9, 13, 27,
      31, 39, 41, 43, 63,
      81, 91, 117, 123, 129,
      189, 217, 243, 273, 279,
      287, 301, 351, 369, 387,
      403, 533, 559, 567, 651,
      729, 819, 829, 837, 861,
      1053, 610173, 1098898359, 132609941289, 3417940195943}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase7 : sigma 1 62040930320856451041 = 124081861634486784000 := by
  have h1 : sigma 1 (7^2) = 57 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (59^1) = 60 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 59)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (67^1) = 68 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (89^1) = 90 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (151^2) = 22953 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^2) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 11^1) (59^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 11^1 * 59^1) (67^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 11^1 * 59^1 * 67^1) (89^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 11^1 * 59^1 * 67^1 * 89^1) (151^2))
  exact sigma6

private theorem witness7 :
    let E : ℤ := (sigma 1 62040930320856451041 : ℤ) - 2*(62040930320856451041 : ℤ)
    ∃ s ⊆ (62040930320856451041 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase7]
  have hex : ((124081861634486784000 : ℕ) : ℤ) - 2*(62040930320856451041 : ℤ) = ((992773881918 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 62040930320856451041 992773881918 {3, 9, 11, 21, 27,
      33, 59, 63, 67, 77,
      81, 89, 99, 147, 151,
      177, 189, 201, 231, 243,
      267, 297, 413, 441, 453,
      531, 539, 567, 603, 623,
      649, 693, 729, 737, 801,
      891, 979, 1057, 1239, 1323,
      1359, 1407, 1593, 1449009, 493117227,
      992279295513}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase8 : sigma 1 83502903046723595145 = 167005809048621312000 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (37^1) = 38 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 37)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (61^1) = 62 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (109^1) = 110 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (499^2) = 249501 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 499)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (19^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1) (37^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 37^1) (61^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 37^1 * 61^1) (109^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 37^1 * 61^1 * 109^1) (499^2))
  exact sigma6

private theorem witness8 :
    let E : ℤ := (sigma 1 83502903046723595145 : ℤ) - 2*(83502903046723595145 : ℤ)
    ∃ s ⊆ (83502903046723595145 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase8]
  have hex : ((167005809048621312000 : ℕ) : ℤ) - 2*(83502903046723595145 : ℤ) = ((2955174121710 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 83502903046723595145 2955174121710 {1, 3, 5, 9, 15,
      27, 45, 57, 61, 81,
      95, 109, 111, 135, 171,
      183, 185, 243, 285, 305,
      327, 333, 405, 499, 513,
      545, 549, 555, 703, 729,
      855, 915, 981, 999, 1159,
      1215, 1497, 1635, 1647, 1665,
      2071, 2109, 2187, 2257, 304695,
      83707749, 16353325305, 2938736755485}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase9 : sigma 1 85865685720817027635 = 171731373576759705600 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^3) = 5220 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (31^1) = 32 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (107^1) = 108 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (271^2) = 73713 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 271)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (17^3))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^3) (31^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^3 * 31^1) (107^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^3 * 31^1 * 107^1) (271^2))
  exact sigma5

private theorem witness9 :
    let E : ℤ := (sigma 1 85865685720817027635 : ℤ) - 2*(85865685720817027635 : ℤ)
    ∃ s ⊆ (85865685720817027635 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase9]
  have hex : ((171731373576759705600 : ℕ) : ℤ) - 2*(85865685720817027635 : ℤ) = ((2135125650330 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 85865685720817027635 2135125650330 {3, 9, 15, 17, 27,
      31, 45, 51, 85, 93,
      107, 135, 153, 155, 243,
      255, 271, 279, 289, 321,
      405, 459, 465, 527, 535,
      729, 765, 813, 837, 867,
      1215, 1355, 226827, 165356883, 12241743435,
      2122718311629}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase10 : sigma 1 102058362432628412085 = 204116725644537139200 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (59^1) = 60 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 59)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (1291^1) = 1292 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1291)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1303^2) = 1699113 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1303)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (59^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 59^1) (1291^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 59^1 * 1291^1) (1303^2))
  exact sigma5

private theorem witness10 :
    let E : ℤ := (sigma 1 102058362432628412085 : ℤ) - 2*(102058362432628412085 : ℤ)
    ∃ s ⊆ (102058362432628412085 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase10]
  have hex : ((204116725644537139200 : ℕ) : ℤ) - 2*(102058362432628412085 : ℤ) = ((779280315030 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 102058362432628412085 779280315030 {1, 3, 5, 9, 11,
      15, 27, 45, 55, 59,
      81, 135, 165, 177, 243,
      295, 297, 405, 495, 531,
      649, 729, 885, 891, 1215,
      1291, 1303, 216513, 5845851, 504389997,
      29750707107, 749019145545}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase11 : sigma 1 114523442909835964425 = 229046893752378723840 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (83^1) = 84 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (521^1) = 522 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 521)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (659^2) = 434941 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 659)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^2) (17^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^1) (83^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^1 * 83^1) (521^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^1 * 83^1 * 521^1) (659^2))
  exact sigma5

private theorem witness11 :
    let E : ℤ := (sigma 1 114523442909835964425 : ℤ) - 2*(114523442909835964425 : ℤ)
    ∃ s ⊆ (114523442909835964425 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase11]
  have hex : ((229046893752378723840 : ℕ) : ℤ) - 2*(114523442909835964425 : ℤ) = ((7932706794990 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 114523442909835964425 7932706794990 {1, 3, 15, 17, 25,
      27, 45, 51, 75, 81,
      83, 85, 135, 153, 225,
      243, 249, 255, 405, 415,
      425, 459, 521, 659, 729,
      747, 765, 1215, 1245, 1275,
      1377, 1411, 1563, 1977, 2025,
      2075, 2187, 2241, 2295, 2605,
      3295, 1167561, 161418825, 5656510025, 137873360475,
      7789014304425}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase12 : sigma 1 115112277252671550885 = 230224561600036147200 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (59^1) = 60 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 59)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (1171^1) = 1172 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1171)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1453^2) = 2112663 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1453)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (59^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 59^1) (1171^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 59^1 * 1171^1) (1453^2))
  exact sigma5

private theorem witness12 :
    let E : ℤ := (sigma 1 115112277252671550885 : ℤ) - 2*(115112277252671550885 : ℤ)
    ∃ s ⊆ (115112277252671550885 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase12]
  have hex : ((230224561600036147200 : ℕ) : ℤ) - 2*(115112277252671550885 : ℤ) = ((7094693045430 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 115112277252671550885 7094693045430 {1, 3, 5, 11, 15,
      27, 33, 55, 59, 81,
      99, 135, 165, 177, 243,
      295, 297, 405, 495, 531,
      649, 729, 885, 891, 1171,
      1215, 1453, 1485, 853659, 11651607,
      285013215, 8494021503, 229338580581, 6856562913255}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase13 : sigma 1 121727143204121462085 = 243454290158913899520 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (13^1) = 14 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (61^1) = 62 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (67^1) = 68 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (5651^2) = 31939453 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5651)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (13^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 13^1) (61^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 13^1 * 61^1) (67^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 13^1 * 61^1 * 67^1) (5651^2))
  exact sigma5

private theorem witness13 :
    let E : ℤ := (sigma 1 121727143204121462085 : ℤ) - 2*(121727143204121462085 : ℤ)
    ∃ s ⊆ (121727143204121462085 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase13]
  have hex : ((243454290158913899520 : ℕ) : ℤ) - 2*(121727143204121462085 : ℤ) = ((3750670975350 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 121727143204121462085 3750670975350 {5, 9, 13, 15, 27,
      39, 45, 61, 65, 67,
      81, 135, 183, 195, 201,
      243, 305, 335, 351, 405,
      549, 585, 603, 729, 793,
      871, 915, 1005, 1053, 1215,
      1647, 1755, 1809, 2187, 2379,
      2613, 2745, 3015, 3159, 3645,
      3965, 4087, 4355, 4941, 5265,
      5427, 578097, 7971615, 162089505, 7759913643,
      218877351849, 3523863006549}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase14 : sigma 1 122837178716523475281 = 245674361944292520960 := by
  have h1 : sigma 1 (7^1) = 8 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^2) = 133 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (773^1) = 774 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 773)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (877^2) = 770007 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 877)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^1) (11^2))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 11^2) (17^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 11^2 * 17^1) (773^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 11^2 * 17^1 * 773^1) (877^2))
  exact sigma5

private theorem witness14 :
    let E : ℤ := (sigma 1 122837178716523475281 : ℤ) - 2*(122837178716523475281 : ℤ)
    ∃ s ⊆ (122837178716523475281 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase14]
  have hex : ((245674361944292520960 : ℕ) : ℤ) - 2*(122837178716523475281 : ℤ) = ((4511245570398 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 122837178716523475281 4511245570398 {7, 9, 11, 17, 21,
      27, 33, 51, 63, 77,
      81, 99, 119, 121, 153,
      187, 189, 231, 243, 297,
      357, 363, 459, 561, 567,
      693, 729, 773, 847, 877,
      318087, 410803893, 14620906377, 4496213533779}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase15 : sigma 1 129649542632110131939 = 259299088886434222080 := by
  have h1 : sigma 1 (7^1) = 8 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^2) = 133 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (743^1) = 744 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 743)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (919^2) = 845481 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 919)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^1) (11^2))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 11^2) (17^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 11^2 * 17^1) (743^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 11^2 * 17^1 * 743^1) (919^2))
  exact sigma5

private theorem witness15 :
    let E : ℤ := (sigma 1 129649542632110131939 : ℤ) - 2*(129649542632110131939 : ℤ)
    ∃ s ⊆ (129649542632110131939 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase15]
  have hex : ((259299088886434222080 : ℕ) : ℤ) - 2*(129649542632110131939 : ℤ) = ((3622213958202 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 129649542632110131939 3622213958202 {3, 7, 11, 17, 21,
      27, 33, 51, 63, 77,
      81, 99, 119, 121, 153,
      187, 189, 231, 243, 297,
      357, 363, 459, 561, 567,
      693, 729, 743, 847, 891,
      919, 1071, 1089, 1309, 1377,
      1683, 2057, 2079, 2187, 2229,
      2541, 2673, 2757, 341037, 25765047,
      497773593, 355797502641, 3265892543673}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase16 : sigma 1 136611674901776972925 = 273223357363637560320 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (37^1) = 38 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 37)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (421^1) = 422 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 421)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1031^2) = 1063993 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^2) (23^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 23^1) (37^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 23^1 * 37^1) (421^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 23^1 * 37^1 * 421^1) (1031^2))
  exact sigma5

private theorem witness16 :
    let E : ℤ := (sigma 1 136611674901776972925 : ℤ) - 2*(136611674901776972925 : ℤ)
    ∃ s ⊆ (136611674901776972925 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase16]
  have hex : ((273223357363637560320 : ℕ) : ℤ) - 2*(136611674901776972925 : ℤ) = ((7560083614470 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 136611674901776972925 7560083614470 {3, 9, 15, 23, 25,
      27, 37, 69, 75, 81,
      111, 115, 135, 185, 207,
      225, 243, 333, 345, 405,
      421, 555, 575, 621, 729,
      851, 925, 999, 1031, 164025,
      8286543, 418755825, 56313555075, 7503342843627}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase17 : sigma 1 152992588626212118795 = 305985188708685158400 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (59^1) = 60 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 59)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (1013^1) = 1014 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1013)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1801^2) = 3245403 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1801)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (59^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 59^1) (1013^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 59^1 * 1013^1) (1801^2))
  exact sigma5

private theorem witness17 :
    let E : ℤ := (sigma 1 152992588626212118795 : ℤ) - 2*(152992588626212118795 : ℤ)
    ∃ s ⊆ (152992588626212118795 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase17]
  have hex : ((305985188708685158400 : ℕ) : ℤ) - 2*(152992588626212118795 : ℤ) = ((11456260920810 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 152992588626212118795 11456260920810 {3, 5, 11, 15, 27,
      33, 45, 55, 59, 81,
      99, 135, 165, 177, 295,
      297, 405, 495, 531, 649,
      729, 885, 891, 1013, 1215,
      1485, 1593, 1801, 136755, 14523381,
      365546115, 7668818289, 147859551585, 11300352331491}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase18 : sigma 1 159371990368472339865 = 318743992309543234560 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (61^1) = 62 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (601^1) = 602 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 601)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (2347^2) = 5510757 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2347)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (61^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 61^1) (601^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 61^1 * 601^1) (2347^2))
  exact sigma5

private theorem witness18 :
    let E : ℤ := (sigma 1 159371990368472339865 : ℤ) - 2*(159371990368472339865 : ℤ)
    ∃ s ⊆ (159371990368472339865 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase18]
  have hex : ((318743992309543234560 : ℕ) : ℤ) - 2*(159371990368472339865 : ℤ) = ((11572598554830 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 159371990368472339865 11572598554830 {1, 3, 5, 9, 11,
      15, 27, 33, 45, 61,
      81, 99, 135, 165, 183,
      243, 297, 305, 405, 495,
      549, 601, 671, 729, 891,
      915, 1215, 1485, 1647, 1803,
      2187, 2347, 2673, 2745, 3005,
      3355, 3645, 4455, 4941, 5409,
      6039, 6561, 6611, 7041, 7874185,
      508156011, 327744827091, 11244337623405}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase19 : sigma 1 217928172066442314345 = 435856361649339663360 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (61^1) = 62 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (577^1) = 578 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 577)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (2801^2) = 7848403 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2801)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (61^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 61^1) (577^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 61^1 * 577^1) (2801^2))
  exact sigma5

private theorem witness19 :
    let E : ℤ := (sigma 1 217928172066442314345 : ℤ) - 2*(217928172066442314345 : ℤ)
    ∃ s ⊆ (217928172066442314345 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase19]
  have hex : ((435856361649339663360 : ℕ) : ℤ) - 2*(217928172066442314345 : ℤ) = ((17516455034670 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 217928172066442314345 17516455034670 {3, 5, 9, 11, 15,
      33, 45, 55, 61, 81,
      99, 135, 165, 183, 297,
      305, 405, 495, 549, 577,
      671, 729, 891, 915, 1215,
      1485, 1647, 1731, 2013, 2187,
      2673, 2745, 2801, 2885, 3355,
      3645, 4455, 4941, 5193, 6039,
      6347, 8019, 8235, 624640005, 51474988161,
      17464355328159}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase20 : sigma 1 247854828374918595585 = 495709675386579763200 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (211^1) = 212 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (233^1) = 234 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 233)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (401^2) = 161203 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 401)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (19^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1) (23^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 23^1) (211^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 23^1 * 211^1) (233^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 23^1 * 211^1 * 233^1) (401^2))
  exact sigma6

private theorem witness20 :
    let E : ℤ := (sigma 1 247854828374918595585 : ℤ) - 2*(247854828374918595585 : ℤ)
    ∃ s ⊆ (247854828374918595585 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase20]
  have hex : ((495709675386579763200 : ℕ) : ℤ) - 2*(247854828374918595585 : ℤ) = ((18636742572030 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 247854828374918595585 18636742572030 {1, 5, 9, 15, 19,
      23, 45, 57, 69, 81,
      95, 115, 135, 171, 207,
      211, 233, 243, 345, 401,
      405, 437, 513, 621, 633,
      699, 729, 855, 1035, 1055,
      1165, 1203, 1215, 1311, 1539,
      1863, 1899, 2005, 2097, 2185,
      2187, 2565, 3105, 3495, 3609,
      1965465, 53067555, 4493583945, 600926379309, 18031267534851}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase21 : sigma 1 308334499103432860245 = 616669012484315919360 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (61^1) = 62 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (557^1) = 558 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 557)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (3391^2) = 11502273 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3391)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (61^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 61^1) (557^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 61^1 * 557^1) (3391^2))
  exact sigma5

private theorem witness21 :
    let E : ℤ := (sigma 1 308334499103432860245 : ℤ) - 2*(308334499103432860245 : ℤ)
    ∃ s ⊆ (308334499103432860245 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase21]
  have hex : ((616669012484315919360 : ℕ) : ℤ) - 2*(308334499103432860245 : ℤ) = ((14277450198870 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 308334499103432860245 14277450198870 {3, 5, 11, 15, 27,
      33, 45, 55, 61, 99,
      135, 165, 183, 243, 297,
      305, 405, 495, 549, 557,
      671, 729, 891, 915, 1215,
      1485, 1647, 152595, 931409361, 17075838285,
      251977407309, 14007465380079}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase22 : sigma 1 363569410866873723975 = 727138843869401026560 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (83^1) = 84 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (367^1) = 368 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 367)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1399^2) = 1958601 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1399)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^2) (17^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^1) (83^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^1 * 83^1) (367^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^1 * 83^1 * 367^1) (1399^2))
  exact sigma5

private theorem witness22 :
    let E : ℤ := (sigma 1 363569410866873723975 : ℤ) - 2*(363569410866873723975 : ℤ)
    ∃ s ⊆ (363569410866873723975 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase22]
  have hex : ((727138843869401026560 : ℕ) : ℤ) - 2*(363569410866873723975 : ℤ) = ((22135653578610 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 363569410866873723975 22135653578610 {1, 3, 5, 9, 15,
      25, 27, 45, 75, 81,
      83, 85, 135, 153, 225,
      243, 249, 367, 405, 415,
      425, 459, 675, 729, 747,
      1101, 1215, 1245, 1275, 1377,
      1399, 1411, 1835, 2025, 2075,
      2187, 2241, 2295, 3303, 3645,
      1783725, 49349725, 2436715245, 44967289725, 1118452297455,
      20969746108425}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase23 : sigma 1 512828177411295525195 = 1025656358631282892800 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (13^2) = 183 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (43^1) = 44 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (479^1) = 480 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 479)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1433^2) = 2054923 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1433)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (13^2))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 13^2) (43^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 13^2 * 43^1) (479^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 13^2 * 43^1 * 479^1) (1433^2))
  exact sigma5

private theorem witness23 :
    let E : ℤ := (sigma 1 512828177411295525195 : ℤ) - 2*(512828177411295525195 : ℤ)
    ∃ s ⊆ (512828177411295525195 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase23]
  have hex : ((1025656358631282892800 : ℕ) : ℤ) - 2*(512828177411295525195 : ℤ) = ((3808691842410 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 512828177411295525195 3808691842410 {1, 3, 5, 13, 27,
      39, 43, 45, 65, 81,
      117, 129, 135, 169, 195,
      215, 243, 351, 387, 405,
      479, 507, 559, 585, 729,
      845, 1053, 1161, 1215, 1433,
      1437, 1521, 156735, 88300027, 3132075141,
      3805471296315}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase24 : sigma 1 521942121843356682585 = 1043884284706675077120 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (13^1) = 14 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (61^1) = 62 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (103^1) = 104 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 103)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (281^1) = 282 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 281)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (563^2) = 317533 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 563)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (13^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 13^1) (61^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 13^1 * 61^1) (103^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 13^1 * 61^1 * 103^1) (281^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 13^1 * 61^1 * 103^1 * 281^1) (563^2))
  exact sigma6

private theorem witness24 :
    let E : ℤ := (sigma 1 521942121843356682585 : ℤ) - 2*(521942121843356682585 : ℤ)
    ∃ s ⊆ (521942121843356682585 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase24]
  have hex : ((1043884284706675077120 : ℕ) : ℤ) - 2*(521942121843356682585 : ℤ) = ((41019961711950 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 521942121843356682585 41019961711950 {3, 9, 13, 27, 39,
      45, 61, 65, 81, 103,
      117, 135, 183, 195, 243,
      281, 305, 351, 405, 515,
      549, 563, 585, 729, 793,
      843, 915, 927, 1053, 446459,
      89068289, 7736138523, 281366724951, 40730769323595}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase25 : sigma 1 539318266311713328495 = 1078636573184062464000 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (149^1) = 150 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 149)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (241^1) = 242 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 241)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (263^1) = 264 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 263)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (269^2) = 72631 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 269)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (149^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 149^1) (241^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 149^1 * 241^1) (263^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 149^1 * 241^1 * 263^1) (269^2))
  exact sigma6

private theorem witness25 :
    let E : ℤ := (sigma 1 539318266311713328495 : ℤ) - 2*(539318266311713328495 : ℤ)
    ∃ s ⊆ (539318266311713328495 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase25]
  have hex : ((1078636573184062464000 : ℕ) : ℤ) - 2*(539318266311713328495 : ℤ) = ((40560635807010 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 539318266311713328495 40560635807010 {5, 9, 11, 15, 27,
      33, 45, 55, 81, 99,
      135, 149, 165, 241, 243,
      263, 269, 297, 405, 447,
      495, 729, 745, 789, 807,
      891, 1205, 1215, 1315, 1341,
      1345, 1485, 1639, 2169, 2187,
      2235, 2367, 133155, 2941515, 35818695,
      640386405, 85747567917, 2576274507315, 37897934426055}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase26 : sigma 1 557775999073839074355 = 1115552039867054899200 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^2) = 381 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (31^1) = 32 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (137^1) = 138 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (139^1) = 140 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (191^2) = 36673 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (19^2))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^2) (31^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^2 * 31^1) (137^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^2 * 31^1 * 137^1) (139^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^2 * 31^1 * 137^1 * 139^1) (191^2))
  exact sigma6

private theorem witness26 :
    let E : ℤ := (sigma 1 557775999073839074355 : ℤ) - 2*(557775999073839074355 : ℤ)
    ∃ s ⊆ (557775999073839074355 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase26]
  have hex : ((1115552039867054899200 : ℕ) : ℤ) - 2*(557775999073839074355 : ℤ) = ((41719376750490 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 557775999073839074355 41719376750490 {1, 5, 15, 19, 27,
      31, 45, 57, 81, 93,
      95, 135, 137, 139, 155,
      171, 191, 243, 279, 285,
      361, 405, 411, 417, 465,
      513, 573, 589, 685, 695,
      837, 855, 955, 1083, 1215,
      177147, 34372615, 1318822965, 166349529495, 41551673836005}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase27 : sigma 1 576014835881803623345 = 1152029716557142924800 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (29^2) = 871 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (53^1) = 54 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 53)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (3079^2) = 9483321 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3079)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (19^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1) (29^2))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 29^2) (53^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 19^1 * 29^2 * 53^1) (3079^2))
  exact sigma5

private theorem witness27 :
    let E : ℤ := (sigma 1 576014835881803623345 : ℤ) - 2*(576014835881803623345 : ℤ)
    ∃ s ⊆ (576014835881803623345 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase27]
  have hex : ((1152029716557142924800 : ℕ) : ℤ) - 2*(576014835881803623345 : ℤ) = ((44793535678110 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 576014835881803623345 44793535678110 {3, 5, 9, 19, 27,
      29, 45, 53, 57, 81,
      87, 95, 135, 145, 159,
      243, 261, 265, 285, 405,
      435, 477, 513, 551, 729,
      783, 795, 841, 855, 1007,
      1215, 1305, 1431, 1537, 1539,
      1653, 2187, 2349, 2385, 2523,
      2565, 2755, 3021, 3079, 3645,
      3915, 4205, 4611, 4018095, 3449936367,
      300535022763, 44489546645571}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase28 : sigma 1 579630640750521677955 = 1159261284502989158400 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (59^1) = 60 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 59)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (773^1) = 774 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 773)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (4013^2) = 16108183 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 4013)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (59^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 59^1) (773^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 59^1 * 773^1) (4013^2))
  exact sigma5

private theorem witness28 :
    let E : ℤ := (sigma 1 579630640750521677955 : ℤ) - 2*(579630640750521677955 : ℤ)
    ∃ s ⊆ (579630640750521677955 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase28]
  have hex : ((1159261284502989158400 : ℕ) : ℤ) - 2*(579630640750521677955 : ℤ) = ((3001945802490 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 579630640750521677955 3001945802490 {1, 9, 11, 15, 27,
      33, 45, 55, 59, 81,
      99, 135, 165, 177, 243,
      295, 297, 405, 495, 531,
      649, 729, 773, 885, 891,
      1485, 76527, 975159, 71744535, 950145971,
      148117625865, 2852805225843}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase29 : sigma 1 588033879902482158765 = 1176067796670827343360 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (23^2) = 553 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (307^1) = 308 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 307)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1723^2) = 2970453 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1723)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (17^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^1) (23^2))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^1 * 23^2) (307^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^1 * 23^2 * 307^1) (1723^2))
  exact sigma5

private theorem witness29 :
    let E : ℤ := (sigma 1 588033879902482158765 : ℤ) - 2*(588033879902482158765 : ℤ)
    ∃ s ⊆ (588033879902482158765 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase29]
  have hex : ((1176067796670827343360 : ℕ) : ℤ) - 2*(588033879902482158765 : ℤ) = ((36865863025830 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 588033879902482158765 36865863025830 {1, 5, 9, 15, 17,
      23, 27, 45, 51, 69,
      85, 115, 135, 153, 207,
      243, 255, 307, 345, 391,
      405, 459, 529, 621, 729,
      765, 921, 1035, 1173, 1215,
      1377, 1535, 1723, 2014227, 145844955,
      6037981137, 221470152129, 36638207018397}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase30 : sigma 1 598054230082620201807 = 1196108476725657600000 := by
  have h1 : sigma 1 (7^3) = 400 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (41^1) = 42 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (79^1) = 80 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 79)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (293^2) = 86143 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 293)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^3))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^3) (19^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^3 * 19^1) (23^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^3 * 19^1 * 23^1) (41^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^3 * 19^1 * 23^1 * 41^1) (79^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 7^3 * 19^1 * 23^1 * 41^1 * 79^1) (293^2))
  exact sigma6

private theorem witness30 :
    let E : ℤ := (sigma 1 598054230082620201807 : ℤ) - 2*(598054230082620201807 : ℤ)
    ∃ s ⊆ (598054230082620201807 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase30]
  have hex : ((1196108476725657600000 : ℕ) : ℤ) - 2*(598054230082620201807 : ℤ) = ((16560417196386 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 598054230082620201807 16560417196386 {1, 7, 9, 19, 21,
      27, 41, 49, 57, 63,
      69, 79, 81, 123, 133,
      147, 161, 171, 189, 207,
      237, 243, 287, 293, 343,
      369, 399, 437, 441, 483,
      513, 553, 567, 621, 711,
      729, 861, 879, 352107, 2468622177,
      138493281843, 16419454929639}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase31 : sigma 1 617152959547708905675 = 1234305967676727859200 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (53^1) = 54 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 53)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (487^1) = 488 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 487)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1873^2) = 3510003 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1873)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^2) (19^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 19^1) (53^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 19^1 * 53^1) (487^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 19^1 * 53^1 * 487^1) (1873^2))
  exact sigma5

private theorem witness31 :
    let E : ℤ := (sigma 1 617152959547708905675 : ℤ) - 2*(617152959547708905675 : ℤ)
    ∃ s ⊆ (617152959547708905675 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase31]
  have hex : ((1234305967676727859200 : ℕ) : ℤ) - 2*(617152959547708905675 : ℤ) = ((48581310047850 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 617152959547708905675 48581310047850 {1, 3, 15, 19, 25,
      45, 53, 57, 75, 81,
      95, 135, 159, 171, 225,
      243, 265, 285, 405, 475,
      477, 487, 513, 729, 795,
      855, 1007, 1215, 69255, 15976035,
      2112477975, 105728334561, 1864363583889, 46609089597225}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase32 : sigma 1 655121977729681383585 = 1310244001497557867520 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^2) = 307 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (577^1) = 578 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 577)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1543^2) = 2382393 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1543)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (17^2))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^2) (23^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^2 * 23^1) (577^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^2 * 23^1 * 577^1) (1543^2))
  exact sigma5

private theorem witness32 :
    let E : ℤ := (sigma 1 655121977729681383585 : ℤ) - 2*(655121977729681383585 : ℤ)
    ∃ s ⊆ (655121977729681383585 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase32]
  have hex : ((1310244001497557867520 : ℕ) : ℤ) - 2*(655121977729681383585 : ℤ) = ((46038195100350 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 655121977729681383585 46038195100350 {3, 9, 15, 17, 23,
      27, 45, 51, 69, 81,
      85, 115, 135, 153, 207,
      243, 255, 289, 345, 405,
      459, 577, 621, 729, 765,
      867, 1035, 1173, 1215, 708237,
      10623555, 4153810005, 377452919385, 45656577029155}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase33 : sigma 1 682358691249203183523 = 1364717414103734845440 := by
  have h1 : sigma 1 (7^1) = 8 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (103^2) = 10713 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 103)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (131^1) = 132 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 131)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (139^2) = 19461 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 11^1) (23^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 11^1 * 23^1) (103^2))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 11^1 * 23^1 * 103^2) (131^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 11^1 * 23^1 * 103^2 * 131^1) (139^2))
  exact sigma6

private theorem witness33 :
    let E : ℤ := (sigma 1 682358691249203183523 : ℤ) - 2*(682358691249203183523 : ℤ)
    ∃ s ⊆ (682358691249203183523 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase33]
  have hex : ((1364717414103734845440 : ℕ) : ℤ) - 2*(682358691249203183523 : ℤ) = ((31605328478394 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 682358691249203183523 31605328478394 {1, 3, 7, 9, 11,
      23, 27, 33, 63, 69,
      77, 81, 99, 103, 131,
      139, 161, 189, 207, 231,
      243, 253, 297, 309, 393,
      483, 567, 621, 693, 721,
      729, 759, 891, 917, 121437,
      19768293, 434130432813, 31171178146311}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase34 : sigma 1 689086168517237627241 = 1378172369628912844800 := by
  have h1 : sigma 1 (7^2) = 57 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (43^1) = 44 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (79^1) = 80 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 79)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (859^2) = 738741 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 859)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^2) (17^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 17^1) (23^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 17^1 * 23^1) (43^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 17^1 * 23^1 * 43^1) (79^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 17^1 * 23^1 * 43^1 * 79^1) (859^2))
  exact sigma6

private theorem witness34 :
    let E : ℤ := (sigma 1 689086168517237627241 : ℤ) - 2*(689086168517237627241 : ℤ)
    ∃ s ⊆ (689086168517237627241 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase34]
  have hex : ((1378172369628912844800 : ℕ) : ℤ) - 2*(689086168517237627241 : ℤ) = ((32594437590318 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 689086168517237627241 32594437590318 {3, 7, 9, 21, 23,
      43, 49, 51, 63, 69,
      79, 81, 119, 129, 147,
      153, 161, 189, 207, 237,
      243, 301, 357, 387, 391,
      441, 459, 483, 553, 567,
      711, 729, 731, 833, 859,
      903, 989, 1071, 1127, 1161,
      1173, 1323, 1343, 1377, 1449,
      1659, 4682409, 379275129, 28155325317, 32565898284003}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase35 : sigma 1 725255666148096722331 = 1450511390179498752000 := by
  have h1 : sigma 1 (7^2) = 57 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (149^1) = 150 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 149)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (5231^2) = 27368593 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5231)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^2) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 11^1) (23^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 11^1 * 23^1) (149^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^2 * 11^1 * 23^1 * 149^1) (5231^2))
  exact sigma5

private theorem witness35 :
    let E : ℤ := (sigma 1 725255666148096722331 : ℤ) - 2*(725255666148096722331 : ℤ)
    ∃ s ⊆ (725255666148096722331 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase35]
  have hex : ((1450511390179498752000 : ℕ) : ℤ) - 2*(725255666148096722331 : ℤ) = ((57883305307338 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 725255666148096722331 57883305307338 {7, 9, 11, 21, 23,
      27, 33, 49, 63, 69,
      77, 81, 99, 147, 161,
      189, 207, 231, 243, 253,
      297, 441, 447, 483, 539,
      567, 621, 693, 729, 759,
      891, 1043, 1127, 1323, 1341,
      1449, 1617, 1639, 1701, 1771,
      2079, 1240029, 60015263, 6166266183, 4556367340569,
      53320710421737}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase36 : sigma 1 745014343682420027307 = 1490028750552738816000 := by
  have h1 : sigma 1 (7^3) = 400 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (13^1) = 14 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (563^1) = 564 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 563)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1103^2) = 1217713 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1103)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^3))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^3) (13^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^3 * 13^1) (17^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^3 * 13^1 * 17^1) (563^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^3 * 13^1 * 17^1 * 563^1) (1103^2))
  exact sigma5

private theorem witness36 :
    let E : ℤ := (sigma 1 745014343682420027307 : ℤ) - 2*(745014343682420027307 : ℤ)
    ∃ s ⊆ (745014343682420027307 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase36]
  have hex : ((1490028750552738816000 : ℕ) : ℤ) - 2*(745014343682420027307 : ℤ) = ((63187898761386 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 745014343682420027307 63187898761386 {1, 3, 7, 13, 17,
      21, 27, 39, 49, 51,
      63, 81, 91, 117, 147,
      153, 189, 221, 243, 273,
      343, 351, 357, 441, 459,
      563, 567, 637, 663, 729,
      819, 833, 1029, 1053, 1071,
      1103, 1323, 1547, 1689, 1701,
      1911, 1989, 2187, 2457, 2499,
      3087, 3159, 3213, 3309, 3941,
      531441, 29545677, 1830093993, 36929303649, 775515376629,
      62373593863161}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase37 : sigma 1 752770699350811879275 = 1505541436301250017280 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (47^2) = 2257 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 47)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (151^1) = 152 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (523^2) = 274053 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 523)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^2) (23^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 23^1) (47^2))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 23^1 * 47^2) (151^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 23^1 * 47^2 * 151^1) (523^2))
  exact sigma5

private theorem witness37 :
    let E : ℤ := (sigma 1 752770699350811879275 : ℤ) - 2*(752770699350811879275 : ℤ)
    ∃ s ⊆ (752770699350811879275 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase37]
  have hex : ((1505541436301250017280 : ℕ) : ℤ) - 2*(752770699350811879275 : ℤ) = ((37599626258730 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 752770699350811879275 37599626258730 {3, 5, 9, 15, 23,
      25, 45, 47, 69, 81,
      115, 135, 141, 151, 207,
      225, 235, 243, 345, 405,
      423, 453, 523, 575, 621,
      675, 705, 729, 1035, 1081,
      1175, 1215, 1269, 1359, 1569,
      1725, 1863, 2025, 2115, 2187,
      2209, 2265, 2615, 3105, 3243,
      3473, 20514675, 1528753581, 646662764763, 36951414182955}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase38 : sigma 1 767380274042505954615 = 1534760550311696547840 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (43^1) = 44 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (47^1) = 48 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 47)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (317^1) = 318 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 317)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (991^2) = 983073 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 991)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (17^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^1) (43^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^1 * 43^1) (47^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^1 * 43^1 * 47^1) (317^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 17^1 * 43^1 * 47^1 * 317^1) (991^2))
  exact sigma6

private theorem witness38 :
    let E : ℤ := (sigma 1 767380274042505954615 : ℤ) - 2*(767380274042505954615 : ℤ)
    ∃ s ⊆ (767380274042505954615 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase38]
  have hex : ((1534760550311696547840 : ℕ) : ℤ) - 2*(767380274042505954615 : ℤ) = ((2226684638610 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 767380274042505954615 2226684638610 {3, 9, 15, 17, 43,
      45, 47, 51, 81, 85,
      129, 135, 141, 153, 215,
      235, 243, 255, 317, 387,
      405, 423, 459, 645, 705,
      729, 731, 799, 951, 991,
      1161, 1215, 1269, 1377, 1585,
      1935, 2021, 557685, 22851963, 2646554067,
      80578678743, 2143435976145}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase39 : sigma 1 773583772319623994175 = 1547167613186655832320 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (101^1) = 102 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 101)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (193^1) = 194 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 193)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (2551^2) = 6510153 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2551)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^2) (17^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^1) (101^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^1 * 101^1) (193^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^1 * 101^1 * 193^1) (2551^2))
  exact sigma5

private theorem witness39 :
    let E : ℤ := (sigma 1 773583772319623994175 : ℤ) - 2*(773583772319623994175 : ℤ)
    ∃ s ⊆ (773583772319623994175 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase39]
  have hex : ((1547167613186655832320 : ℕ) : ℤ) - 2*(773583772319623994175 : ℤ) = ((68547407843970 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 773583772319623994175 68547407843970 {3, 9, 15, 17, 25,
      27, 45, 51, 75, 81,
      85, 101, 135, 153, 193,
      225, 243, 255, 303, 425,
      459, 505, 579, 675, 729,
      765, 909, 965, 1215, 1275,
      1377, 1515, 1717, 1737, 2025,
      2187, 2295, 2525, 1003833, 42631191,
      677956311, 26918853525, 640445552415, 67879321820775}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase40 : sigma 1 806267116189828791135 = 1612534289251427942400 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (131^1) = 132 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 131)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (239^1) = 240 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 239)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (271^1) = 272 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 271)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (347^2) = 120757 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 347)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (131^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 131^1) (239^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 131^1 * 239^1) (271^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 131^1 * 239^1 * 271^1) (347^2))
  exact sigma6

private theorem witness40 :
    let E : ℤ := (sigma 1 806267116189828791135 : ℤ) - 2*(806267116189828791135 : ℤ)
    ∃ s ⊆ (806267116189828791135 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase40]
  have hex : ((1612534289251427942400 : ℕ) : ℤ) - 2*(806267116189828791135 : ℤ) = ((56871770360130 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 806267116189828791135 56871770360130 {3, 5, 9, 11, 15,
      27, 33, 45, 55, 81,
      99, 131, 135, 165, 239,
      271, 297, 347, 393, 405,
      495, 655, 717, 729, 813,
      891, 1041, 1179, 1195, 409113,
      158156955, 20360232981, 661109946795, 56190141603805}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase41 : sigma 1 836217943604959874049 = 1672435920341488619520 := by
  have h1 : sigma 1 (7^1) = 8 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (13^1) = 14 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (73^1) = 74 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 73)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (113^1) = 114 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 113)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (2137^2) = 4568907 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2137)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (7^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 7^1) (13^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 13^1) (17^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 13^1 * 17^1) (73^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 13^1 * 17^1 * 73^1) (113^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^15 * 7^1 * 13^1 * 17^1 * 73^1 * 113^1) (2137^2))
  exact sigma6

private theorem witness41 :
    let E : ℤ := (sigma 1 836217943604959874049 : ℤ) - 2*(836217943604959874049 : ℤ)
    ∃ s ⊆ (836217943604959874049 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase41]
  have hex : ((1672435920341488619520 : ℕ) : ℤ) - 2*(836217943604959874049 : ℤ) = ((33131568871422 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 836217943604959874049 33131568871422 {3, 7, 13, 17, 21,
      27, 39, 51, 63, 73,
      81, 91, 113, 117, 119,
      153, 189, 219, 221, 243,
      273, 339, 351, 357, 459,
      511, 567, 657, 663, 729,
      791, 819, 949, 1017, 1053,
      1071, 1241, 1377, 1469, 1533,
      1547, 1701, 1921, 1971, 2137,
      277641, 8142201, 724000641, 1040922444537, 32089913979039}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase42 : sigma 1 844405584670139343525 = 1688811201004309804800 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^2) = 307 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (163^1) = 164 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (269^1) = 270 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 269)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (431^2) = 186193 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 431)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^2) (17^2))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^2) (163^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^2 * 163^1) (269^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^2 * 17^2 * 163^1 * 269^1) (431^2))
  exact sigma5

private theorem witness42 :
    let E : ℤ := (sigma 1 844405584670139343525 : ℤ) - 2*(844405584670139343525 : ℤ)
    ∃ s ⊆ (844405584670139343525 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase42]
  have hex : ((1688811201004309804800 : ℕ) : ℤ) - 2*(844405584670139343525 : ℤ) = ((31664031117750 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 844405584670139343525 31664031117750 {1, 3, 9, 15, 17,
      25, 27, 51, 75, 81,
      85, 135, 153, 163, 225,
      243, 255, 269, 289, 405,
      425, 431, 459, 489, 675,
      729, 765, 807, 815, 1215,
      1275, 118827, 11447001, 342138141, 46188649035,
      31617488754135}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase43 : sigma 1 961270521326370029115 = 1922541123688321812480 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (67^1) = 68 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (293^1) = 294 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 293)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (7877^2) = 62055007 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7877)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (67^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 67^1) (293^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 67^1 * 293^1) (7877^2))
  exact sigma5

private theorem witness43 :
    let E : ℤ := (sigma 1 961270521326370029115 : ℤ) - 2*(961270521326370029115 : ℤ)
    ∃ s ⊆ (961270521326370029115 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase43]
  have hex : ((1922541123688321812480 : ℕ) : ℤ) - 2*(961270521326370029115 : ℤ) = ((81035581754250 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 961270521326370029115 81035581754250 {1, 3, 9, 11, 15,
      27, 45, 55, 67, 81,
      99, 135, 201, 243, 293,
      297, 335, 405, 495, 603,
      729, 737, 879, 891, 1005,
      1465, 298485, 3956283, 106819641, 6169179753,
      38253300327, 80991048190635}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase44 : sigma 1 961758723716331320835 = 1923517466515451197440 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (67^1) = 68 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (293^1) = 294 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 293)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (7879^2) = 62086521 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7879)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^15) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^15 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1) (67^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 67^1) (293^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^15 * 5^1 * 11^1 * 67^1 * 293^1) (7879^2))
  exact sigma5

private theorem witness44 :
    let E : ℤ := (sigma 1 961758723716331320835 : ℤ) - 2*(961758723716331320835 : ℤ)
    ∃ s ⊆ (961758723716331320835 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase44]
  have hex : ((1923517466515451197440 : ℕ) : ℤ) - 2*(961758723716331320835 : ℤ) = ((19082788555770 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 961758723716331320835 19082788555770 {1, 3, 5, 11, 15,
      27, 33, 55, 67, 81,
      99, 135, 165, 201, 243,
      293, 297, 335, 495, 603,
      729, 737, 879, 891, 1005,
      1215, 1465, 1485, 1809, 2187,
      2211, 2637, 2673, 3015, 3223,
      3645, 3685, 4395, 9611865, 8506995695,
      469472322195, 18604799584965}
    (by decide +kernel) (by decide +kernel)

private theorem subsetCase2 (n : ℕ) (hn : n ∈ ({44527282180589181519,
       49043706003147884301,
       62040930320856451041,
       122837178716523475281,
       129649542632110131939,
       598054230082620201807,
       682358691249203183523,
       689086168517237627241,
       725255666148096722331,
       745014343682420027307,
       836217943604959874049} : Finset ℕ)) :
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness3
  · exact witness6
  · exact witness7
  · exact witness14
  · exact witness15
  · exact witness30
  · exact witness33
  · exact witness34
  · exact witness35
  · exact witness36
  · exact witness41

private theorem subsetCase3 (n : ℕ) (hn : n ∈ ({7735156660500774705,
       44649032720882076135,
       48877600531341373605,
       83502903046723595145,
       85865685720817027635,
       102058362432628412085,
       115112277252671550885,
       121727143204121462085,
       152992588626212118795,
       159371990368472339865,
       217928172066442314345,
       247854828374918595585,
       308334499103432860245,
       512828177411295525195,
       521942121843356682585,
       539318266311713328495,
       557775999073839074355,
       576014835881803623345,
       579630640750521677955,
       588033879902482158765,
       655121977729681383585,
       767380274042505954615,
       806267116189828791135,
       961270521326370029115,
       961758723716331320835} : Finset ℕ)) :
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness0
  · exact witness4
  · exact witness5
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness12
  · exact witness13
  · exact witness17
  · exact witness18
  · exact witness19
  · exact witness20
  · exact witness21
  · exact witness23
  · exact witness24
  · exact witness25
  · exact witness26
  · exact witness27
  · exact witness28
  · exact witness29
  · exact witness32
  · exact witness38
  · exact witness40
  · exact witness43
  · exact witness44

private theorem subsetCase4 (n : ℕ) (hn : n ∈ ({12111226364183591025,
       19305268554378327525,
       114523442909835964425,
       136611674901776972925,
       363569410866873723975,
       617152959547708905675,
       752770699350811879275,
       773583772319623994175,
       844405584670139343525} : Finset ℕ)) :
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness1
  · exact witness2
  · exact witness11
  · exact witness16
  · exact witness22
  · exact witness31
  · exact witness37
  · exact witness39
  · exact witness42

def H1 : Prop :=
∀ b q j : ℕ, 3 ≤ b.factorization 3 → b.factorization 3 < 15 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

def H2 : Prop :=
  ∀ b q j : ℕ, b.factorization 3 = 15 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card → n.factorization 5 = 0 → n ∈ ({44527282180589181519,
       49043706003147884301,
       62040930320856451041,
       122837178716523475281,
       129649542632110131939,
       598054230082620201807,
       682358691249203183523,
       689086168517237627241,
       725255666148096722331,
       745014343682420027307,
       836217943604959874049} : Finset ℕ)

def H3 : Prop :=
  ∀ b q j : ℕ, b.factorization 3 = 15 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card → n.factorization 5 = 1 → n ∈ ({7735156660500774705,
       44649032720882076135,
       48877600531341373605,
       83502903046723595145,
       85865685720817027635,
       102058362432628412085,
       115112277252671550885,
       121727143204121462085,
       152992588626212118795,
       159371990368472339865,
       217928172066442314345,
       247854828374918595585,
       308334499103432860245,
       512828177411295525195,
       521942121843356682585,
       539318266311713328495,
       557775999073839074355,
       576014835881803623345,
       579630640750521677955,
       588033879902482158765,
       655121977729681383585,
       767380274042505954615,
       806267116189828791135,
       961270521326370029115,
       961758723716331320835} : Finset ℕ)

def H4 : Prop :=
  ∀ b q j : ℕ, b.factorization 3 = 15 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card → 2 ≤ n.factorization 5 → n ∈ ({12111226364183591025,
       19305268554378327525,
       114523442909835964425,
       136611674901776972925,
       363569410866873723975,
       617152959547708905675,
       752770699350811879275,
       773583772319623994175,
       844405584670139343525} : Finset ℕ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1.H1 := by
  intro low qzero qone qmany b q j atLeast below b1 prime q3 coprime largest
  by_cases h : b.factorization 3 < 15
  · exact low b q j atLeast h b1 prime q3 coprime largest
  · have valuation : b.factorization 3 = 15 := by omega
    dsimp only
    intro bound odd abundant primitive three card
    intros
    have cases : (b*q^(j+2)).factorization 5 = 0 ∨ (b*q^(j+2)).factorization 5 = 1 ∨
        2 ≤ (b*q^(j+2)).factorization 5 := by omega
    rcases cases with h0 | h1 | h2
    · exact subsetCase2 _ (qzero b q j valuation b1 prime q3 coprime largest
        bound odd abundant primitive three card h0)
    · exact subsetCase3 _ (qone b q j valuation b1 prime q3 coprime largest
        bound odd abundant primitive three card h1)
    · exact subsetCase4 _ (qmany b q j valuation b1 prime q3 coprime largest
        bound odd abundant primitive three card h2)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1
