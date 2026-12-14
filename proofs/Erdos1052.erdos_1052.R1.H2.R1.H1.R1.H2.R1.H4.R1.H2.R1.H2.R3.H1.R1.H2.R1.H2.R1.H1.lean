import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R1.H2.R1.H2.R1
-- Credit: @Casper015
-- H1 := ∀ (P : Finset ℕ) (a b : ℕ), (∀ p∈P, p.Prime ∧ p≠2) →   11∉P → 13∉P → 223∈P → 20≤a → 6≤b → a%4=2 → b%4=2 →   (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) → 1783∈P ∨ 1933∈P


/- Given the two exclusions, the short list below 43999 extends by strong
induction to 250000. For a larger prime p, all prime factors of p+1 come
from the earlier list, 2, or 11. The balance equation rules out 3, 5, 7,
31 and 61 as factors of p+1 in this range. Enumerating the remaining
smooth numbers leaves 26 primes. Their product and the ancestor's upper
tail estimate give a strict upper bound below two. -/
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3 (balance_q upper_tail source_rules)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1 (shortlist)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1 (cover)

private def smallPrimes : List ℕ :=
  [3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 5323, 5503, 8191, 9811, 16381, 30271, 58321, 59167, 78487,
    82903, 117127, 131071, 159013, 215863, 234211, 240283]

private def multipliers : List ℕ :=
  [2, 11, 43, 127, 223, 241, 967, 5323, 5503, 8191, 9811, 16381, 30271, 58321, 59167, 78487, 82903,
    117127, 131071, 159013, 215863, 234211, 240283]

private def smoothValues : List ℕ :=
  [1, 2, 4, 8, 11, 16, 22, 32, 43, 44, 64, 86, 88, 121, 127, 128, 172, 176, 223, 241, 242, 254, 256,
    344, 352, 446, 473, 482, 484, 508, 512, 688, 704, 892, 946, 964, 967, 968, 1016, 1024, 1331, 1376,
    1397, 1408, 1784, 1849, 1892, 1928, 1934, 1936, 2032, 2048, 2453, 2651, 2662, 2752, 2794, 2816,
    3568, 3698, 3784, 3856, 3868, 3872, 4064, 4096, 4906, 5203, 5302, 5323, 5324, 5461, 5503, 5504,
    5588, 5632, 7136, 7396, 7568, 7712, 7736, 7744, 8128, 8191, 8192, 9589, 9811, 9812, 10363, 10406,
    10604, 10637, 10646, 10648, 10922, 11006, 11008, 11176, 11264, 14272, 14641, 14792, 15136, 15367,
    15424, 15472, 15488, 16129, 16256, 16381, 16382, 16384, 19178, 19622, 19624, 20339, 20726, 20812,
    21208, 21274, 21292, 21296, 21844, 22012, 22016, 22352, 22528, 26983, 28321, 28544, 29161, 29282,
    29584, 30271, 30272, 30607, 30734, 30848, 30944, 30976, 32258, 32512, 32762, 32764, 32768, 38356,
    39244, 39248, 40678, 41452, 41581, 41624, 42416, 42548, 42584, 42592, 43688, 44024, 44032, 44704,
    45056, 49729, 53743, 53966, 56642, 57088, 57233, 58081, 58321, 58322, 58553, 58564, 59167, 59168,
    60071, 60533, 60542, 60544, 61214, 61468, 61696, 61888, 61952, 64516, 65024, 65524, 65528, 65536,
    76712, 78487, 78488, 78496, 79507, 81356, 82903, 82904, 83162, 83248, 84832, 85096, 85168, 85184,
    87376, 88048, 88064, 89408, 90101, 90112, 99458, 105479, 107486, 107921, 107932, 113284, 113993,
    114176, 114466, 116162, 116642, 116644, 117007, 117106, 117127, 117128, 118334, 118336, 120142,
    121066, 121084, 121088, 122428, 122809, 122936, 123392, 123776, 123904, 129032, 130048, 131048,
    131056, 131071, 131072, 153424, 156974, 156976, 156992, 159013, 159014, 161051, 162712, 165806,
    165808, 166324, 166496, 169037, 169664, 170192, 170336, 170368, 174752, 176096, 176128, 177419,
    178816, 180191, 180202, 180224, 198916, 210958, 214972, 215641, 215842, 215863, 215864, 223729,
    226568, 227986, 228352, 228889, 228932, 232324, 233047, 233284, 233288, 234014, 234211, 234212,
    234254, 234256, 234823, 236629, 236668, 236672, 240283, 240284, 242132, 242168, 242176, 244856,
    245618, 245872, 246784, 247552, 247808]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem smoothCover {k : ℕ} (hk : 0 < k) (hl : k < 250001)
    (h : ∀ q, q.Prime → q ∣ k → q ∈ multipliers) : k ∈ smoothValues :=
  cover multipliers smoothValues 250001 (by decide) (by decide +kernel) k hk hl h


/-- A proper factor of v-1 for each surviving large composite, in smoothValues order. -/
private def divisibilityRows : List (ℕ × ℕ) := smoothValues.zip
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 3, 5, 2, 2, 5, 13,
    3, 2, 2, 2, 0, 2, 3, 2, 0, 2, 2, 13, 3, 41, 3, 3, 3, 41, 3, 7, 3, 7, 3, 41, 2, 0, 3, 2, 5, 2, 0, 13,
    3, 3, 3, 3, 7, 3, 3, 83, 29, 2, 3, 271, 2, 5, 2, 3, 3, 2, 5, 3, 17, 7, 3, 2, 3, 2, 0, 73, 3, 3, 3,
    3, 19, 3, 2, 5, 163, 5, 3, 7, 3, 7, 3, 2, 0, 3, 79, 3, 37, 2, 0, 2, 3, 5, 3, 3, 5, 2, 13, 7, 5, 3,
    37, 5, 3, 2, 3, 2, 3, 229, 3, 3, 3, 2, 3, 2, 0, 2, 11, 3, 3, 2, 19, 3, 2, 3, 79, 13, 2, 0, 433, 3,
    2, 2, 3, 311, 2, 0, 17, 23, 3, 5, 23, 3, 3, 3, 7]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem largeRow {v : ℕ} (hv : v ∈ smoothValues) (hlo : 43999 ≤ v-1)
    (hp : (v-1).Prime) : v-1 ∈ smallPrimes := by
  have keys : divisibilityRows.map Prod.fst = smoothValues := by decide +kernel
  rw [← keys, List.mem_map] at hv
  obtain ⟨⟨w,d⟩, hrow, rfl⟩ := hv
  have check : divisibilityRows.all (fun x => decide (x.1 - 1 < 43999) ||
      smallPrimes.contains (x.1 - 1) ||
      decide (1 < x.2 ∧ x.2 < x.1 - 1 ∧ x.2 ∣ x.1 - 1)) = true := by decide +kernel
  have h := List.all_eq_true.mp check _ hrow
  simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  rcases h with (low | yes) | ⟨hd, hlt, dvd⟩
  · omega
  · exact yes
  · rcases (Nat.dvd_prime hp).mp dvd with he | he <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem numericBound :
    (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6)*((∏ p ∈ smallPrimes.toFinset, (1+1/(p:ℚ))) *
      ((((250000:ℚ)+1)/(250000-1))^smallPrimes.length *
       ((((250000:ℚ)+1)/(250000-3))^5*((11:ℚ)^5/(11^5-5))))) < 2 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro P a b hP no11 no13 h223 ha hb ha4 hb4 E
  by_contra! hno
  obtain ⟨n1783, n1933⟩ := hno
  have rules := source_rules hP E ha4 hb4
  obtain ⟨_, _, uniq, _⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  have short := shortlist hP no11 no13 (by omega) hb ha4 hb4 h223 E
  have prefixBound : ∀ p ∈ P, p < 250000 → p ∈ smallPrimes := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hlt
      by_cases hs : p < 43999
      · have row : ∀ q ∈ ([3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] : List ℕ),
            q ≠ 1783 → q ≠ 1933 → q ∈ smallPrimes := by decide +kernel
        exact row p (short p hp hs) (fun eq => n1783 (eq ▸ hp)) (fun eq => n1933 (eq ▸ hp))
      have hprime := (hP p hp).1
      have allowed : ∀ q, q.Prime → q ∣ p+1 → q ∈ multipliers := by
        intro q hq hd
        by_cases h2 : q = 2
        · subst q; decide
        by_cases h11 : q = 11
        · subst q; decide
        obtain ⟨hqP, restr, _⟩ := rules p hp q hq h2 h11 hd
        have size := two_mul_le hq h2 hprime (hP p hp).2 hd
        have hmem := ih q (by omega) hqP (by omega)
        have no7 : q ≠ 7 := by
          rintro rfl
          have eq := uniq 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
          omega
        have row : ∀ r ∈ smallPrimes, r ≠ 3 → r ≠ 5 → r ≠ 7 → r ≠ 31 → r ≠ 61 →
            r ∈ multipliers := by decide +kernel
        exact row q hmem (fun h => hs (by have := restr.1 h; omega)) restr.2.2.1 no7
          (fun h => hs (by have := restr.2.1 h; omega)) restr.2.2.2
      have val := smoothCover (Nat.succ_pos p) (by omega) allowed
      simpa using largeRow (v := p+1) val (by omega) (by simpa using hprime)
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have nonnegW (p : ℕ) : 0 ≤ W p := by dsimp [W]; positivity
  have small : ∏ p ∈ P.filter (fun p => p ∈ smallPrimes), W p ≤ ∏ p ∈ smallPrimes.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ h => List.mem_toFinset.mpr (Finset.mem_filter.mp h).2)
      (fun p _ => by dsimp [W]; positivity)
      (fun p _ _ => le_add_of_nonneg_right (show (0 : ℚ) ≤ 1/(p:ℚ) by positivity))
  have tail := upper_tail (P:=P) (X:=smallPrimes) (N:=250000) (J:=5) (by decide) (by decide)
    hP (fun q hq h2 h11 p hp hd => (rules p hp q hq h2 h11 hd).1)
    (fun q hq h2 h11 => uniq q hq h2 (by simpa using h11)) prefixBound
  have hseed : (1+1/(2:ℚ)^a)*(1+1/(11:ℚ)^b) ≤
      (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6) := by
    have u : 1/(2:ℚ)^a ≤ 1/2^20 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
    have v : 1/(11:ℚ)^b ≤ 1/11^6 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hb)
    exact mul_le_mul (add_le_add_right u 1) (add_le_add_right v 1) (by positivity) (by norm_num)
  have balance := balance_q hP E
  change (1+1/(2:ℚ)^a)*(1+1/(11:ℚ)^b)*(∏ p ∈ P, W p) = 2 at balance
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ smallPrimes) W] at balance
  have bound := mul_le_mul hseed
    (mul_le_mul small tail (Finset.prod_nonneg fun p _ => nonnegW p)
      (Finset.prod_nonneg fun p _ => nonnegW p))
    (mul_nonneg (Finset.prod_nonneg fun p _ => nonnegW p)
      (Finset.prod_nonneg fun p _ => nonnegW p)) (by norm_num)
  rw [balance] at bound
  exact (not_lt_of_ge bound) numericBound
