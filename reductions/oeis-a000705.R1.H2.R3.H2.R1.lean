import OMAReductions.R_oeis_a000705_R1_H2_R3
import Mathlib

/-!
# Threshold collisions below the range of the finite calculation

The parent proves disjointness at exponents at least 1/6. We extend the
finite calculation to 1/20. For indices at least two, all 619 eligible
prime-index pairs are certified by their disjoint logarithmic windows.
Each window lies strictly between the index-one windows for two
consecutive integer bases. The retained transcendental cases below
1/20 split according to whether one index is one.
-/

-- Credit: @Ho2ru. Builds on the threshold reduction in upstream #171748.

open scoped BigOperators

namespace A000705

/-- A common integer scale for all logarithm bounds. -/
private def logScale : ℕ := 2 ^ 80

private def logTerm (u v j : ℕ) : ℕ :=
  logScale * 2 * (u - v) ^ (2 * j + 1) / ((u + v) ^ (2 * j + 1) * (2 * j + 1))

/-- The sum of 26 downward-rounded terms of the logarithm series. -/
private def pairLogLower (u v : ℕ) : ℕ := ∑ j ∈ Finset.range 26, logTerm u v j

/-- One unit for each rounding and one unit for the tail. -/
private def pairLogUpper (u v : ℕ) : ℕ := pairLogLower u v + 27

private theorem div_floor_interval (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧
      (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbReal : 0 < (b : ℝ) := by exact_mod_cast hb
  refine ⟨(le_div_iff₀ hbReal).mpr ?_, (div_le_iff₀ hbReal).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self a b
  · have h : a ≤ (a / b + 1) * b := by
      calc
        a = (a / b) * b + a % b := by simpa only [Nat.mul_comm] using (Nat.div_add_mod a b).symm
        _ ≤ (a / b) * b + b := Nat.add_le_add_left (Nat.mod_lt a hb).le _
        _ = (a / b + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    exact_mod_cast h

private theorem log_term_interval {u v : ℕ} (hv : 0 < v) (hvu : v ≤ u) (j : ℕ) :
    let x := ((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))
    let y := (logScale : ℝ) * 2 * (x ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
    (logTerm u v j : ℝ) ≤ y ∧ y ≤ (logTerm u v j : ℝ) + 1 := by
  let k := 2 * j + 1
  let num := logScale * 2 * (u - v) ^ k
  let den := (u + v) ^ k * k
  have hden : 0 < den := by dsimp [den, k]; positivity
  have hFloor := div_floor_interval num den hden
  have hquot : (num : ℝ) / (den : ℝ) =
      (logScale : ℝ) * 2 *
        ((((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))) ^ (2 * j + 1) /
          (2 * (j : ℝ) + 1)) := by
    simp only [num, den, k, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hvu,
      Nat.cast_one, Nat.cast_ofNat]
    rw [div_pow, div_div, ← mul_div_assoc]
  rw [hquot] at hFloor
  exact hFloor

/-- For `1 ≤ u/v ≤ 2`, bracket the logarithm multiplied by `logScale`. -/
theorem pair_log_interval {u v : ℕ} (hv : 0 < v) (hvu : v ≤ u) (huv : u ≤ 2 * v) :
    (pairLogLower u v : ℝ) ≤ (logScale : ℝ) * Real.log ((u : ℝ) / (v : ℝ)) ∧
    (logScale : ℝ) * Real.log ((u : ℝ) / (v : ℝ)) ≤ (pairLogUpper u v : ℝ) := by
  let x : ℝ := ((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))
  let total : ℝ := ∑ j ∈ Finset.range 26, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hvReal : 0 < (v : ℝ) := by exact_mod_cast hv
  have hsum : 0 < (u : ℝ) + (v : ℝ) := by positivity
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hvu)) hsum.le
  have hx3 : x ≤ 1 / 3 := by
    have hbound : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast huv
    apply (div_le_iff₀ hsum).2
    linarith
  have hx1 : x < 1 := by linarith
  have hxDen : 0 < 1 - x := by linarith
  have hratio : (1 + x) / (1 - x) = (u : ℝ) / (v : ℝ) := by
    apply (div_eq_div_iff hxDen.ne' hvReal.ne').2
    dsimp [x]
    field_simp [hsum.ne'] <;> ring
  have hscale : 0 ≤ (logScale : ℝ) * 2 := by positivity
  have hseriesLower : total ≤ 1 / 2 * Real.log ((u : ℝ) / (v : ℝ)) := by
    simpa only [total, hratio] using Real.sum_range_le_log_div hx0 hx1 26
  have hseriesUpper : 1 / 2 * Real.log ((u : ℝ) / (v : ℝ)) ≤
      total + x ^ (2 * 26 + 1) / (1 - x ^ 2) := by
    simpa only [total, hratio] using Real.log_div_le_sum_range_add hx0 hx1 26
  have hpartsLower : (pairLogLower u v : ℝ) ≤ (logScale : ℝ) * 2 * total := by
    dsimp only [total]
    rw [pairLogLower, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (log_term_interval hv hvu j).1
  have hpartsUpper : (logScale : ℝ) * 2 * total ≤ (pairLogLower u v : ℝ) + 26 := by
    dsimp only [total]
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range 26, ((logTerm u v j : ℝ) + 1) :=
        Finset.sum_le_sum fun j _ => (log_term_interval hv hvu j).2
      _ = _ := by
        rw [Finset.sum_add_distrib, pairLogLower, Nat.cast_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have htail : (logScale : ℝ) * 2 * (x ^ (2 * 26 + 1) / (1 - x ^ 2)) ≤ 1 := by
    have hsq : x ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx3 2
    have hpow : x ^ (2 * 26 + 1) ≤ (1 / 3 : ℝ) ^ (2 * 26 + 1) :=
      pow_le_pow_left₀ hx0 hx3 _
    calc
      _ ≤ (logScale : ℝ) * 2 * ((1 / 3 : ℝ) ^ (2 * 26 + 1) / (1 - (1 / 3 : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hscale
        exact div_le_div₀ (by positivity) hpow (by norm_num) (by linarith only [hsq])
      _ ≤ 1 := by norm_num [logScale]
  constructor
  · calc
      (pairLogLower u v : ℝ) ≤ (logScale : ℝ) * 2 * total := hpartsLower
      _ ≤ (logScale : ℝ) * 2 * (1 / 2 * Real.log ((u : ℝ) / (v : ℝ))) :=
        mul_le_mul_of_nonneg_left hseriesLower hscale
      _ = _ := by ring
  · calc
      (logScale : ℝ) * Real.log ((u : ℝ) / (v : ℝ)) =
          (logScale : ℝ) * 2 * (1 / 2 * Real.log ((u : ℝ) / (v : ℝ))) := by ring
      _ ≤ (logScale : ℝ) * 2 * (total + x ^ (2 * 26 + 1) / (1 - x ^ 2)) :=
        mul_le_mul_of_nonneg_left hseriesUpper hscale
      _ = (logScale : ℝ) * 2 * total + (logScale : ℝ) * 2 * (x ^ (2 * 26 + 1) / (1 - x ^ 2)) := by ring
      _ ≤ (pairLogLower u v : ℝ) + 26 + 1 := add_le_add hpartsUpper htail
      _ = (pairLogUpper u v : ℝ) := by simp only [pairLogUpper, Nat.cast_add, Nat.cast_ofNat]; ring

/-- Reduce a positive integer to the ratio of itself and the largest power of two at most that integer. -/
private def natLogLower (n : ℕ) : ℕ :=
  let e := Nat.log 2 n
  e * pairLogLower 2 1 + pairLogLower n (2 ^ e)

private def natLogUpper (n : ℕ) : ℕ :=
  let e := Nat.log 2 n
  e * pairLogUpper 2 1 + pairLogUpper n (2 ^ e)

theorem nat_log_interval {n : ℕ} (hn : 0 < n) :
    (natLogLower n : ℝ) ≤ (logScale : ℝ) * Real.log n ∧
    (logScale : ℝ) * Real.log n ≤ (natLogUpper n : ℝ) := by
  let e := Nat.log 2 n
  let v := 2 ^ e
  have hv : 0 < v := by dsimp [v]; positivity
  have hvn : v ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hnv : n ≤ 2 * v := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    exact le_of_lt (by simpa [v, e, pow_succ, Nat.mul_comm] using h)
  obtain ⟨hLower, hUpper⟩ := pair_log_interval hv hvn hnv
  have htwo := pair_log_interval (u := 2) (v := 1) (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at htwo
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hvReal : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hlog : Real.log n = (e : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (v : ℝ)) := by
    rw [Real.log_div hnReal hvReal]
    have hlogv : Real.log v = (e : ℝ) * Real.log 2 := by
      simp only [v, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hlogv]
    ring
  have he : 0 ≤ (e : ℝ) := by positivity
  constructor
  · calc
      (natLogLower n : ℝ) = (e : ℝ) * (pairLogLower 2 1 : ℝ) + (pairLogLower n v : ℝ) := by
        simp only [natLogLower, Nat.cast_add, Nat.cast_mul, e, v]
      _ ≤ (e : ℝ) * ((logScale : ℝ) * Real.log 2) +
          (logScale : ℝ) * Real.log ((n : ℝ) / (v : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left htwo.1 he) hLower
      _ = _ := by rw [hlog]; ring
  · calc
      (logScale : ℝ) * Real.log n = (e : ℝ) * ((logScale : ℝ) * Real.log 2) +
          (logScale : ℝ) * Real.log ((n : ℝ) / (v : ℝ)) := by rw [hlog]; ring
      _ ≤ (e : ℝ) * (pairLogUpper 2 1 : ℝ) + (pairLogUpper n v : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left htwo.2 he) hUpper
      _ = (natLogUpper n : ℝ) := by simp only [natLogUpper, Nat.cast_add, Nat.cast_mul, e, v]

theorem succ_div_log_interval {a : ℕ} (ha : 0 < a) :
    (pairLogLower (a + 1) a : ℝ) ≤ (logScale : ℝ) * Real.log (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ∧
    (logScale : ℝ) * Real.log (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ (pairLogUpper (a + 1) a : ℝ) :=
  pair_log_interval ha (by omega) (by omega)

end A000705


namespace A000705

theorem threshold_arithmetic {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    {ε : ℝ} (he : (1 / 20 : ℝ) ≤ ε)
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ)) :
    p * a ^ 20 ≤ (a + 1) ^ 20 := by
  have hA : 0 < (a : ℝ) := by exact_mod_cast ha
  have hP : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hRoot : (p : ℝ) ^ (1 / 20 : ℝ) ≤ ((a : ℝ) + 1) / a := by
    rw [← h]
    exact Real.rpow_le_rpow_of_exponent_le hP he
  have hPow : ((p : ℝ) ^ (1 / 20 : ℝ)) ^ (20 : ℕ) = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hQ : (p : ℝ) ≤ (((a : ℝ) + 1) / a) ^ (20 : ℕ) := by
    rw [← hPow]
    exact pow_le_pow_left₀ (by positivity) hRoot _
  rw [div_pow] at hQ
  exact_mod_cast (le_div_iff₀ (pow_pos hA 20)).mp hQ

theorem nonunit_threshold_bounds {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (h : p * a ^ 20 ≤ (a + 1) ^ 20) : a ≤ 28 ∧ p ≤ 3325 := by
  have hA : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hR : (p : ℝ) ≤ (((a : ℝ) + 1) / a) ^ (20 : ℕ) := by
    rw [div_pow, le_div_iff₀ (pow_pos hA 20)]
    exact_mod_cast h
  have hRatio : 0 ≤ ((a : ℝ) + 1) / a := by positivity
  constructor
  · by_contra! hLarge
    have h29 : (29 : ℝ) ≤ a := by exact_mod_cast (show 29 ≤ a by omega)
    have hMax : ((a : ℝ) + 1) / a ≤ (30 : ℝ) / 29 := by
      apply (div_le_iff₀ hA).mpr
      linarith
    have hSmall : ((30 : ℝ) / 29) ^ (20 : ℕ) < 2 := by norm_num
    exact (not_lt_of_ge hP) ((hR.trans (pow_le_pow_left₀ hRatio hMax _)).trans_lt hSmall)
  · have hTwo : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hMax : ((a : ℝ) + 1) / a ≤ (3 : ℝ) / 2 := by
      apply (div_le_iff₀ hA).mpr
      linarith
    have hSmall : ((3 : ℝ) / 2) ^ (20 : ℕ) < 3326 := by norm_num
    have hpReal : (p : ℝ) < 3326 :=
      (hR.trans (pow_le_pow_left₀ hRatio hMax _)).trans_lt hSmall
    have hpNat : p < 3326 := by exact_mod_cast hpReal
    omega

theorem no_same_level {p q a : ℕ} (hpq : p ≠ q) {ε : ℝ} (he : 0 < ε)
    (hp : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ))
    (hq : (q : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ)) : False := by
  have heq := hp.trans hq.symm
  rcases lt_or_gt_of_ne hpq with hpq | hqp
  · exact (ne_of_lt (Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hpq) he)) heq
  · exact (ne_of_lt (Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hqp) he)) heq.symm

theorem log_threshold {p a : ℕ} (hp : p.Prime) {ε : ℝ}
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ)) :
    Real.log (((a : ℝ) + 1) / (a : ℝ)) = ε * Real.log (p : ℝ) := by
  rw [← h, Real.log_rpow (by exact_mod_cast hp.pos)]

theorem bounds_at_threshold {ε lowBase highBase lowRatio highRatio base ratio : ℝ}
    (he : 0 ≤ ε) (hlb : lowBase ≤ base) (hub : base ≤ highBase)
    (hlr : lowRatio ≤ ratio) (hur : ratio ≤ highRatio) (heq : ratio = ε * base) :
    ε * lowBase ≤ highRatio ∧ lowRatio ≤ ε * highBase := by
  rw [heq] at hlr hur
  exact ⟨(mul_le_mul_of_nonneg_left hlb he).trans hur,
    hlr.trans (mul_le_mul_of_nonneg_left hub he)⟩

end A000705


namespace A000705


/-- Rows (prime, index, lower integer bracket) in increasing threshold order. -/
private def rows : List (ℕ × ℕ × ℕ) := [
  (3323, 2, 1047359), (3319, 2, 1045205), (3313, 2, 1041977), (3307, 2, 1038753), (3301, 2, 1035533),
  (3299, 2, 1034461), (313, 3, 1029950), (3271, 2, 1019497), (311, 3, 1014165), (3259, 2, 1013111),
  (3257, 2, 1012049), (3253, 2, 1009925), (3251, 2, 1008864), (3229, 2, 997221), (3221, 2, 993001),
  (3217, 2, 990893), (3209, 2, 986685), (3203, 2, 983533), (307, 3, 983021), (3191, 2, 977242),
  (3187, 2, 975149), (3181, 2, 972013), (3169, 2, 965753), (3167, 2, 964711), (3163, 2, 962629),
  (3137, 2, 949141), (3121, 2, 940880), (3119, 2, 939850), (3109, 2, 934704), (3089, 2, 924449),
  (3083, 2, 921381), (3079, 2, 919339), (37, 5, 916145), (83, 4, 914536), (3067, 2, 913222),
  (3061, 2, 910170), (3049, 2, 904079), (3041, 2, 900027), (3037, 2, 898004), (3023, 2, 890939),
  (3019, 2, 888925), (3011, 2, 884902), (2, 28, 883375), (3001, 2, 879884), (2999, 2, 878881),
  (293, 3, 878460), (2971, 2, 864900), (2969, 2, 863905), (2963, 2, 860923), (2957, 2, 857945),
  (2953, 2, 855962), (2939, 2, 849036), (2927, 2, 843118), (2917, 2, 838200), (2909, 2, 834274),
  (2903, 2, 831335), (2897, 2, 828399), (2887, 2, 823517), (2879, 2, 819620), (2861, 2, 810879),
  (2857, 2, 808942), (283, 3, 807951), (2851, 2, 806040), (2843, 2, 802177), (2837, 2, 799285),
  (2833, 2, 797360), (281, 3, 794262), (2819, 2, 790635), (79, 4, 784455), (2803, 2, 782979),
  (2801, 2, 782025), (2797, 2, 780116), (2791, 2, 777258), (2789, 2, 776306), (2777, 2, 770605),
  (277, 3, 767293), (2767, 2, 765867), (2753, 2, 759254), (2749, 2, 757369), (2741, 2, 753605),
  (2731, 2, 748911), (2729, 2, 747974), (2719, 2, 743295), (2713, 2, 740493), (2711, 2, 739560),
  (2707, 2, 737696), (2699, 2, 733972), (2693, 2, 731185), (2689, 2, 729330), (2687, 2, 728403),
  (271, 3, 727858), (2683, 2, 726550), (2677, 2, 723775), (2671, 2, 721004), (2663, 2, 717316),
  (2659, 2, 715475), (269, 3, 714983), (2657, 2, 714555), (2647, 2, 709964), (2633, 2, 703557),
  (2621, 2, 698084), (2617, 2, 696264), (2609, 2, 692629), (2593, 2, 685383), (2591, 2, 684480),
  (2579, 2, 679070), (263, 3, 677160), (2557, 2, 669197), (2551, 2, 666515), (2549, 2, 665622),
  (2543, 2, 662945), (2539, 2, 661164), (2531, 2, 657606), (2521, 2, 653171), (2503, 2, 645219),
  (257, 3, 640535), (2477, 2, 633803), (2473, 2, 632055), (2467, 2, 629435), (2459, 2, 625950),
  (2447, 2, 620737), (2441, 2, 618137), (2437, 2, 616407), (73, 4, 613775), (3, 17, 610860),
  (2423, 2, 610366), (2417, 2, 607784), (13, 7, 605844), (2411, 2, 605207), (251, 3, 605095),
  (2399, 2, 600067), (2393, 2, 597503), (2389, 2, 595797), (2383, 2, 593241), (2381, 2, 592390),
  (2377, 2, 590690), (2371, 2, 588143), (2357, 2, 582219), (2351, 2, 579688), (2347, 2, 578003),
  (2341, 2, 575479), (2339, 2, 574639), (2333, 2, 572121), (71, 4, 563032), (2311, 2, 562929),
  (19, 6, 562324), (2309, 2, 562096), (2297, 2, 557112), (2293, 2, 555454), (2287, 2, 552972),
  (2281, 2, 550494), (241, 3, 548632), (2273, 2, 547198), (2, 27, 546342), (2269, 2, 545553),
  (2267, 2, 544731), (2251, 2, 538175), (239, 3, 537726), (2243, 2, 534909), (2239, 2, 533280),
  (2237, 2, 532465), (2221, 2, 525971), (2213, 2, 522737), (2207, 2, 520316), (2203, 2, 518705),
  (2179, 2, 509082), (233, 3, 505774), (2161, 2, 501914), (2153, 2, 498742), (2143, 2, 494788),
  (2141, 2, 493999), (2137, 2, 492423), (2131, 2, 490061), (2129, 2, 489275), (229, 3, 485106),
  (2113, 2, 483006), (2111, 2, 482225), (2099, 2, 477548), (227, 3, 474960), (2089, 2, 473666),
  (2087, 2, 472891), (2083, 2, 471342), (2081, 2, 470569), (67, 4, 470225), (31, 5, 467557),
  (2069, 2, 465940), (2063, 2, 463632), (2053, 2, 459797), (223, 3, 455045), (2039, 2, 454450),
  (2029, 2, 450646), (2027, 2, 449887), (2017, 2, 446099), (2011, 2, 443833), (2003, 2, 440819),
  (1999, 2, 439315), (1997, 2, 438564), (1993, 2, 437063), (1987, 2, 434816), (1979, 2, 431828),
  (1973, 2, 429592), (1951, 2, 421436), (1949, 2, 420698), (1933, 2, 414811), (1931, 2, 414077),
  (1913, 2, 407501), (1907, 2, 405318), (1901, 2, 403140), (1889, 2, 398800), (211, 3, 398267),
  (1879, 2, 395198), (1877, 2, 394479), (1873, 2, 393043), (1871, 2, 392325), (1867, 2, 390893),
  (1861, 2, 388748), (1847, 2, 383762), (1831, 2, 378096), (1823, 2, 375276), (1811, 2, 371063),
  (5, 11, 369923), (1801, 2, 367567), (1789, 2, 363390), (7, 9, 362862), (29, 5, 362845),
  (1787, 2, 362696), (1783, 2, 361309), (1777, 2, 359233), (1759, 2, 353035), (61, 4, 351350),
  (1753, 2, 350979), (1747, 2, 348928), (1741, 2, 346882), (199, 3, 345863), (1733, 2, 344161),
  (17, 6, 341022), (1723, 2, 340773), (1721, 2, 340097), (2, 26, 337896), (197, 3, 337547),
  (1709, 2, 336053), (1699, 2, 332699), (1697, 2, 332030), (1693, 2, 330693), (1669, 2, 322719),
  (1667, 2, 322058), (193, 3, 321269), (1663, 2, 320738), (1657, 2, 318763), (59, 4, 316788),
  (191, 3, 313306), (1637, 2, 312214), (1627, 2, 308960), (1621, 2, 307015), (1619, 2, 306368),
  (1613, 2, 304429), (1609, 2, 303140), (1607, 2, 302496), (1601, 2, 300568), (1597, 2, 299285),
  (1583, 2, 294814), (1579, 2, 293542), (1571, 2, 291004), (1567, 2, 289738), (1559, 2, 287214),
  (1553, 2, 285327), (3, 16, 285187), (1549, 2, 284072), (1543, 2, 282193), (1531, 2, 278452),
  (1523, 2, 275969), (181, 3, 275231), (1511, 2, 272262), (1499, 2, 268576), (179, 3, 267960),
  (1493, 2, 266741), (1489, 2, 265521), (1487, 2, 264911), (1483, 2, 263694), (1481, 2, 263087),
  (1471, 2, 260057), (1459, 2, 256441), (1453, 2, 254641), (11, 7, 254541), (1451, 2, 254042),
  (1447, 2, 252846), (1439, 2, 250461), (1433, 2, 248678), (1429, 2, 247493), (1427, 2, 246901),
  (173, 3, 246828), (1423, 2, 245719), (1409, 2, 241601), (1399, 2, 238677), (1381, 2, 233451),
  (1373, 2, 231144), (1367, 2, 229420), (1361, 2, 227701), (53, 4, 227033), (167, 3, 226704),
  (1327, 2, 218063), (1321, 2, 216380), (1319, 2, 215821), (163, 3, 213840), (1307, 2, 212475),
  (1303, 2, 211364), (1301, 2, 210810), (1297, 2, 209703), (2, 25, 208977), (1291, 2, 208047),
  (1289, 2, 207497), (1283, 2, 205848), (1279, 2, 204753), (1277, 2, 204205), (1259, 2, 199309),
  (1249, 2, 196611), (157, 3, 195364), (1237, 2, 193393), (1231, 2, 191792), (1229, 2, 191259),
  (1223, 2, 189666), (1217, 2, 188078), (1213, 2, 187022), (1201, 2, 183871), (1193, 2, 181782),
  (1187, 2, 180222), (1181, 2, 178667), (151, 3, 177857), (1171, 2, 176089), (1163, 2, 174037),
  (149, 3, 172234), (1153, 2, 171487), (1151, 2, 170979), (1129, 2, 165430), (1123, 2, 163930),
  (1117, 2, 162435), (1109, 2, 160451), (1103, 2, 158970), (1097, 2, 157495), (1093, 2, 156514),
  (47, 4, 156318), (1091, 2, 156025), (1087, 2, 155048), (1069, 2, 150685), (23, 5, 150312),
  (1063, 2, 149242), (1061, 2, 148762), (1051, 2, 146374), (1049, 2, 145898), (139, 3, 145688),
  (1039, 2, 143528), (1033, 2, 142114), (1031, 2, 141644), (137, 3, 140688), (1021, 2, 139303),
  (1019, 2, 138837), (1013, 2, 137443), (1009, 2, 136516), (997, 2, 133752), (3, 15, 133139),
  (991, 2, 132379), (983, 2, 130558), (2, 24, 129244), (977, 2, 129198), (971, 2, 127845),
  (967, 2, 126946), (131, 3, 126298), (953, 2, 123820), (947, 2, 122490), (941, 2, 121167),
  (5, 10, 121140), (937, 2, 120288), (43, 4, 118581), (929, 2, 118537), (127, 3, 117205),
  (919, 2, 116364), (911, 2, 114638), (907, 2, 113779), (887, 2, 109523), (883, 2, 108680),
  (881, 2, 108260), (877, 2, 107421), (863, 2, 104506), (859, 2, 103679), (857, 2, 103267),
  (853, 2, 102444), (41, 4, 102273), (13, 6, 102072), (839, 2, 99587), (829, 2, 97566),
  (827, 2, 97164), (823, 2, 96362), (821, 2, 95962), (7, 8, 94050), (811, 2, 93973),
  (809, 2, 93577), (797, 2, 91216), (787, 2, 89269), (113, 3, 88456), (773, 2, 86571),
  (769, 2, 85807), (761, 2, 84286), (757, 2, 83530), (751, 2, 82402), (109, 3, 81099),
  (743, 2, 80907), (739, 2, 80164), (2, 23, 79932), (733, 2, 79054), (727, 2, 77951),
  (107, 3, 77560), (719, 2, 76490), (709, 2, 74681), (37, 4, 74349), (701, 2, 73246),
  (19, 5, 72701), (691, 2, 71469), (103, 3, 70757), (683, 2, 70060), (677, 2, 69011),
  (673, 2, 68316), (101, 3, 67492), (661, 2, 66247), (659, 2, 65904), (653, 2, 64882),
  (647, 2, 63866), (643, 2, 63192), (641, 2, 62857), (3, 14, 62154), (97, 3, 61230),
  (631, 2, 61190), (619, 2, 59214), (617, 2, 58887), (613, 2, 58236), (607, 2, 57265),
  (601, 2, 56301), (599, 2, 55981), (593, 2, 55026), (587, 2, 54077), (577, 2, 52512),
  (571, 2, 51582), (569, 2, 51273), (563, 2, 50352), (89, 3, 49762), (557, 2, 49439),
  (2, 22, 49434), (11, 6, 48159), (547, 2, 47931), (17, 5, 47632), (541, 2, 47036),
  (523, 2, 44392), (521, 2, 44102), (31, 4, 42913), (509, 2, 42380), (83, 3, 42059),
  (503, 2, 41529), (499, 2, 40966), (491, 2, 39850), (5, 9, 39663), (487, 2, 39297),
  (479, 2, 38200), (79, 3, 37340), (467, 2, 36578), (463, 2, 36044), (461, 2, 35778),
  (457, 2, 35249), (29, 4, 34883), (449, 2, 34201), (443, 2, 33423), (439, 2, 32909),
  (433, 2, 32144), (431, 2, 31891), (73, 3, 30869), (421, 2, 30636), (2, 21, 30573),
  (419, 2, 30388), (409, 2, 29158), (3, 13, 29014), (71, 3, 28870), (401, 2, 28190),
  (397, 2, 27711), (389, 2, 26763), (383, 2, 26061), (379, 2, 25598), (67, 3, 25106),
  (373, 2, 24909), (7, 7, 24367), (367, 2, 24228), (359, 2, 23332), (353, 2, 22669),
  (349, 2, 22232), (347, 2, 22015), (337, 2, 20941), (331, 2, 20308), (61, 3, 20026),
  (2, 20, 18907), (317, 2, 18862), (59, 3, 18481), (313, 2, 18457), (311, 2, 18255),
  (307, 2, 17856), (13, 5, 17177), (23, 4, 16979), (293, 2, 16486), (283, 2, 15536),
  (281, 2, 15349), (277, 2, 14977), (271, 2, 14427), (53, 3, 14272), (269, 2, 14245),
  (263, 2, 13706), (3, 12, 13543), (257, 2, 13176), (5, 8, 12983), (251, 2, 12655),
  (241, 2, 11805), (2, 19, 11693), (239, 2, 11638), (233, 2, 11143), (229, 2, 10818),
  (47, 3, 10685), (227, 2, 10657), (223, 2, 10338), (211, 2, 9405), (19, 4, 9379),
  (11, 5, 9102), (43, 3, 8624), (199, 2, 8509), (197, 2, 8364), (193, 2, 8075),
  (191, 2, 7933), (41, 3, 7689), (181, 2, 7236), (2, 18, 7231), (179, 2, 7100),
  (173, 2, 6698), (17, 4, 6639), (3, 11, 6321), (7, 6, 6310), (167, 2, 6306),
  (163, 2, 6050), (37, 3, 6004), (157, 2, 5674), (151, 2, 5308), (149, 2, 5189),
  (139, 2, 4607), (137, 2, 4495), (2, 17, 4472), (5, 7, 4248), (131, 2, 4163),
  (127, 2, 3948), (31, 3, 3920), (29, 3, 3338), (113, 2, 3234), (109, 2, 3040),
  (3, 10, 2950), (107, 2, 2946), (13, 4, 2885), (2, 16, 2765), (103, 2, 2760),
  (101, 2, 2669), (97, 2, 2491), (89, 2, 2150), (23, 3, 1909), (83, 2, 1908),
  (79, 2, 1753), (11, 4, 1717), (2, 15, 1710), (7, 5, 1632), (73, 2, 1532),
  (71, 2, 1461), (5, 6, 1389), (3, 9, 1376), (67, 2, 1323), (19, 3, 1205),
  (61, 2, 1127), (59, 2, 1064), (2, 14, 1057), (17, 3, 921), (53, 2, 886),
  (47, 2, 721), (2, 13, 654), (3, 8, 642), (43, 2, 620), (41, 2, 571),
  (13, 3, 483), (37, 2, 479), (5, 5, 454), (7, 4, 421), (2, 12, 404),
  (31, 2, 354), (11, 3, 322), (29, 2, 316), (3, 7, 299), (2, 11, 250),
  (23, 2, 212), (2, 10, 154), (19, 2, 153), (5, 4, 148), (3, 6, 139),
  (17, 2, 126), (7, 3, 108), (2, 9, 95), (13, 2, 80), (3, 5, 65),
  (11, 2, 60), (2, 8, 59), (5, 3, 48), (2, 7, 36), (3, 4, 30),
  (7, 2, 27), (2, 6, 22), (5, 2, 15), (3, 3, 14), (2, 5, 13),
  (2, 4, 8), (3, 2, 6), (2, 3, 5), (2, 2, 3)
]

private def noSmallFactor (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
    (List.range' 2 56).all (fun d => decide (p ≤ d ∨ p % d ≠ 0))

private theorem noSmallFactor_of_prime {p : ℕ} (hp : p.Prime) : noSmallFactor p = true := by
  unfold noSmallFactor
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true hp.two_le, List.all_eq_true.mpr ?_⟩
  intro d hd
  have hd2 := (List.mem_range'_1.mp hd).1
  apply decide_eq_true
  by_cases hpd : p ≤ d
  · exact Or.inl hpd
  · right
    intro hz
    have hdp := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega

private def checkedPrimes (a block : ℕ) : List ℕ :=
  (List.range' (64 * block) 64).filter (fun p =>
    decide (p ≤ (a + 1) ^ 20 / a ^ 20) && noSmallFactor p)

private def blockRows (a block : ℕ) : List ℕ :=
  (rows.filterMap (fun r =>
    if r.2.1 = a ∧ 64 * block ≤ r.1 ∧ r.1 < 64 * block + 64 then
      some r.1
    else
      none)).reverse

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_0 : blockRows 2 0 = checkedPrimes 2 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_1 : blockRows 2 1 = checkedPrimes 2 1 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_2 : blockRows 2 2 = checkedPrimes 2 2 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_3 : blockRows 2 3 = checkedPrimes 2 3 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_4 : blockRows 2 4 = checkedPrimes 2 4 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_5 : blockRows 2 5 = checkedPrimes 2 5 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_6 : blockRows 2 6 = checkedPrimes 2 6 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_7 : blockRows 2 7 = checkedPrimes 2 7 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_8 : blockRows 2 8 = checkedPrimes 2 8 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_9 : blockRows 2 9 = checkedPrimes 2 9 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_10 : blockRows 2 10 = checkedPrimes 2 10 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_11 : blockRows 2 11 = checkedPrimes 2 11 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_12 : blockRows 2 12 = checkedPrimes 2 12 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_13 : blockRows 2 13 = checkedPrimes 2 13 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_14 : blockRows 2 14 = checkedPrimes 2 14 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_15 : blockRows 2 15 = checkedPrimes 2 15 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_16 : blockRows 2 16 = checkedPrimes 2 16 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_17 : blockRows 2 17 = checkedPrimes 2 17 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_18 : blockRows 2 18 = checkedPrimes 2 18 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_19 : blockRows 2 19 = checkedPrimes 2 19 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_20 : blockRows 2 20 = checkedPrimes 2 20 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_21 : blockRows 2 21 = checkedPrimes 2 21 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_22 : blockRows 2 22 = checkedPrimes 2 22 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_23 : blockRows 2 23 = checkedPrimes 2 23 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_24 : blockRows 2 24 = checkedPrimes 2 24 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_25 : blockRows 2 25 = checkedPrimes 2 25 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_26 : blockRows 2 26 = checkedPrimes 2 26 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_27 : blockRows 2 27 = checkedPrimes 2 27 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_28 : blockRows 2 28 = checkedPrimes 2 28 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_29 : blockRows 2 29 = checkedPrimes 2 29 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_30 : blockRows 2 30 = checkedPrimes 2 30 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_31 : blockRows 2 31 = checkedPrimes 2 31 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_32 : blockRows 2 32 = checkedPrimes 2 32 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_33 : blockRows 2 33 = checkedPrimes 2 33 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_34 : blockRows 2 34 = checkedPrimes 2 34 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_35 : blockRows 2 35 = checkedPrimes 2 35 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_36 : blockRows 2 36 = checkedPrimes 2 36 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_37 : blockRows 2 37 = checkedPrimes 2 37 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_38 : blockRows 2 38 = checkedPrimes 2 38 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_39 : blockRows 2 39 = checkedPrimes 2 39 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_40 : blockRows 2 40 = checkedPrimes 2 40 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_41 : blockRows 2 41 = checkedPrimes 2 41 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_42 : blockRows 2 42 = checkedPrimes 2 42 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_43 : blockRows 2 43 = checkedPrimes 2 43 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_44 : blockRows 2 44 = checkedPrimes 2 44 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_45 : blockRows 2 45 = checkedPrimes 2 45 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_46 : blockRows 2 46 = checkedPrimes 2 46 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_47 : blockRows 2 47 = checkedPrimes 2 47 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_48 : blockRows 2 48 = checkedPrimes 2 48 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_49 : blockRows 2 49 = checkedPrimes 2 49 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_50 : blockRows 2 50 = checkedPrimes 2 50 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_2_51 : blockRows 2 51 = checkedPrimes 2 51 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_3_0 : blockRows 3 0 = checkedPrimes 3 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_3_1 : blockRows 3 1 = checkedPrimes 3 1 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_3_2 : blockRows 3 2 = checkedPrimes 3 2 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_3_3 : blockRows 3 3 = checkedPrimes 3 3 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_3_4 : blockRows 3 4 = checkedPrimes 3 4 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_4_0 : blockRows 4 0 = checkedPrimes 4 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_4_1 : blockRows 4 1 = checkedPrimes 4 1 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_5_0 : blockRows 5 0 = checkedPrimes 5 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_6_0 : blockRows 6 0 = checkedPrimes 6 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_7_0 : blockRows 7 0 = checkedPrimes 7 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_8_0 : blockRows 8 0 = checkedPrimes 8 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_9_0 : blockRows 9 0 = checkedPrimes 9 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_10_0 : blockRows 10 0 = checkedPrimes 10 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_11_0 : blockRows 11 0 = checkedPrimes 11 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_12_0 : blockRows 12 0 = checkedPrimes 12 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_13_0 : blockRows 13 0 = checkedPrimes 13 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_14_0 : blockRows 14 0 = checkedPrimes 14 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_15_0 : blockRows 15 0 = checkedPrimes 15 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_16_0 : blockRows 16 0 = checkedPrimes 16 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_17_0 : blockRows 17 0 = checkedPrimes 17 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_18_0 : blockRows 18 0 = checkedPrimes 18 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_19_0 : blockRows 19 0 = checkedPrimes 19 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_20_0 : blockRows 20 0 = checkedPrimes 20 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_21_0 : blockRows 21 0 = checkedPrimes 21 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_22_0 : blockRows 22 0 = checkedPrimes 22 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_23_0 : blockRows 23 0 = checkedPrimes 23 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_24_0 : blockRows 24 0 = checkedPrimes 24 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_25_0 : blockRows 25 0 = checkedPrimes 25 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_26_0 : blockRows 26 0 = checkedPrimes 26 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_27_0 : blockRows 27 0 = checkedPrimes 27 0 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem covered_28_0 : blockRows 28 0 = checkedPrimes 28 0 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem coveredBlock (a block : ℕ) (ha : 2 ≤ a) (ha' : a ≤ 28)
    (hBound : block ≤ ((a + 1) ^ 20 / a ^ 20) / 64) :
    blockRows a block = checkedPrimes a block := by
  interval_cases a
  · change block ≤ 51 at hBound
    interval_cases block
    · exact covered_2_0
    · exact covered_2_1
    · exact covered_2_2
    · exact covered_2_3
    · exact covered_2_4
    · exact covered_2_5
    · exact covered_2_6
    · exact covered_2_7
    · exact covered_2_8
    · exact covered_2_9
    · exact covered_2_10
    · exact covered_2_11
    · exact covered_2_12
    · exact covered_2_13
    · exact covered_2_14
    · exact covered_2_15
    · exact covered_2_16
    · exact covered_2_17
    · exact covered_2_18
    · exact covered_2_19
    · exact covered_2_20
    · exact covered_2_21
    · exact covered_2_22
    · exact covered_2_23
    · exact covered_2_24
    · exact covered_2_25
    · exact covered_2_26
    · exact covered_2_27
    · exact covered_2_28
    · exact covered_2_29
    · exact covered_2_30
    · exact covered_2_31
    · exact covered_2_32
    · exact covered_2_33
    · exact covered_2_34
    · exact covered_2_35
    · exact covered_2_36
    · exact covered_2_37
    · exact covered_2_38
    · exact covered_2_39
    · exact covered_2_40
    · exact covered_2_41
    · exact covered_2_42
    · exact covered_2_43
    · exact covered_2_44
    · exact covered_2_45
    · exact covered_2_46
    · exact covered_2_47
    · exact covered_2_48
    · exact covered_2_49
    · exact covered_2_50
    · exact covered_2_51
  · change block ≤ 4 at hBound
    interval_cases block
    · exact covered_3_0
    · exact covered_3_1
    · exact covered_3_2
    · exact covered_3_3
    · exact covered_3_4
  · change block ≤ 1 at hBound
    interval_cases block
    · exact covered_4_0
    · exact covered_4_1
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_5_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_6_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_7_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_8_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_9_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_10_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_11_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_12_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_13_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_14_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_15_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_16_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_17_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_18_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_19_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_20_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_21_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_22_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_23_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_24_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_25_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_26_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_27_0
  · change block ≤ 0 at hBound
    interval_cases block
    · exact covered_28_0

theorem eligible_mem_rows {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (ha' : a ≤ 28)
    (h : p * a ^ 20 ≤ (a + 1) ^ 20) : ∃ q, (p, a, q) ∈ rows := by
  have haPos : 0 < a := by omega
  have hquot : p ≤ (a + 1) ^ 20 / a ^ 20 :=
    (Nat.le_div_iff_mul_le (pow_pos haPos 20)).mpr h
  let block := p / 64
  have hb : block ≤ ((a + 1) ^ 20 / a ^ 20) / 64 := Nat.div_le_div_right hquot
  have hlo : 64 * block ≤ p := by
    simpa only [block, Nat.mul_comm] using Nat.div_mul_le_self p 64
  have hhi : p < 64 * block + 64 := by
    have hrem := Nat.mod_lt p (by decide : 0 < 64)
    have heq : p % 64 + 64 * block = p := Nat.mod_add_div p 64
    omega
  have hpBlock : p ∈ blockRows a block := by
    rw [coveredBlock a block ha ha' hb]
    refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hlo, hhi⟩, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hquot, noSmallFactor_of_prime hp⟩
  have hpFiltered : p ∈ rows.filterMap (fun r =>
      if r.2.1 = a ∧ 64 * block ≤ r.1 ∧ r.1 < 64 * block + 64 then
        some r.1
      else
        none) :=
    List.mem_reverse.mp hpBlock
  obtain ⟨⟨r, s, q⟩, hm, heq⟩ := List.mem_filterMap.mp hpFiltered
  change (if s = a ∧ 64 * block ≤ r ∧ r < 64 * block + 64 then some r else none) = some p at heq
  by_cases hloc : s = a ∧ 64 * block ≤ r ∧ r < 64 * block + 64
  · have hrp : r = p := by simpa only [if_pos hloc, Option.some.injEq] using heq
    exact ⟨q, by simpa only [hrp, hloc.1] using hm⟩
  · simp [hloc] at heq


/-- Lower integer endpoint of the threshold window at scale `logScale`. -/
private def thresholdLower (p a : ℕ) : ℕ :=
  logScale * pairLogLower (a + 1) a / natLogUpper p

/-- Strict upper integer endpoint of the threshold window at scale `logScale`. -/
private def thresholdUpper (p a : ℕ) : ℕ :=
  logScale * pairLogUpper (a + 1) a / natLogLower p + 1

theorem natLogLower_pos {p : ℕ} (hp : 2 ≤ p) : 0 < natLogLower p := by
  have hpow : (2 : ℕ) ^ 1 ≤ p := by simpa using hp
  have he : 1 ≤ Nat.log 2 p := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow
  have htwo : 0 < pairLogLower 2 1 := by decide +kernel
  unfold natLogLower
  exact Nat.add_pos_left (Nat.mul_pos (by omega : 0 < Nat.log 2 p) htwo) _

private theorem natLogLower_le_upper (p : ℕ) : natLogLower p ≤ natLogUpper p := by
  unfold natLogLower natLogUpper pairLogUpper
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) (Nat.le_add_right ..)

theorem natLogUpper_pos {p : ℕ} (hp : 2 ≤ p) : 0 < natLogUpper p :=
  (natLogLower_pos hp).trans_le (natLogLower_le_upper p)

private theorem thresholdLower_le_upper {p a : ℕ} (hp : 2 ≤ p) :
    thresholdLower p a ≤ thresholdUpper p a := by
  unfold thresholdUpper
  apply Nat.le_trans _ (Nat.le_add_right ..)
  apply (Nat.le_div_iff_mul_le (natLogLower_pos hp)).mpr
  calc
    thresholdLower p a * natLogLower p ≤ thresholdLower p a * natLogUpper p :=
      Nat.mul_le_mul_left _ (natLogLower_le_upper p)
    _ ≤ logScale * pairLogLower (a + 1) a := Nat.div_mul_le_self _ _
    _ ≤ logScale * pairLogUpper (a + 1) a := by
      unfold pairLogUpper
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

private def checkBracket (r : ℕ × ℕ × ℕ) : Bool :=
  let (p, a, q) := r
  decide (2 ≤ q ∧ thresholdUpper (q + 1) 1 < thresholdLower p a ∧
    thresholdUpper p a < thresholdLower q 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem all_brackets : rows.all checkBracket = true := by decide +kernel

theorem row_bracket {p a q : ℕ} (hrow : (p, a, q) ∈ rows) :
    2 ≤ q ∧ thresholdUpper (q + 1) 1 < thresholdLower p a ∧
      thresholdUpper p a < thresholdLower q 1 := by
  exact of_decide_eq_true ((List.all_eq_true.mp all_brackets) _ hrow)

private abbrev rowBefore (r s : ℕ × ℕ × ℕ) : Prop :=
  2 ≤ r.1 ∧ 2 ≤ s.1 ∧ thresholdUpper r.1 r.2.1 < thresholdLower s.1 s.2.1

private theorem rowBefore_trans {r s t : ℕ × ℕ × ℕ} (hrs : rowBefore r s)
    (hst : rowBefore s t) : rowBefore r t :=
  ⟨hrs.1, hst.2.1, (hrs.2.2.trans_le (thresholdLower_le_upper hrs.2.1)).trans hst.2.2⟩

private def checkOrdered : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | r :: rest =>
    (match rest.head? with
     | none => true
     | some s => decide (rowBefore r s)) && checkOrdered rest

private theorem pairwise_of_checkOrdered {l : List (ℕ × ℕ × ℕ)}
    (h : checkOrdered l = true) : l.Pairwise rowBefore := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons r rest ih =>
    rw [checkOrdered, Bool.and_eq_true] at h
    have htail := ih h.2
    apply List.Pairwise.cons _ htail
    intro s hs
    cases rest with
    | nil => simp at hs
    | cons next tail =>
      have hnext : rowBefore r next := of_decide_eq_true h.1
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hnext
      · exact rowBefore_trans hnext ((List.pairwise_cons.mp htail).1 _ hmem)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem all_ordered : checkOrdered rows = true := by decide +kernel

private theorem rowBefore_or_after {l : List (ℕ × ℕ × ℕ)} (hl : l.Pairwise rowBefore)
    {r s : ℕ × ℕ × ℕ} (hr : r ∈ l) (hs : s ∈ l) (hne : r ≠ s) :
    rowBefore r s ∨ rowBefore s r := by
  induction l with
  | nil => simp at hr
  | cons t tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hr with hr | hr
    · rcases List.mem_cons.mp hs with hs | hs
      · exact (hne (hr.trans hs.symm)).elim
      · exact Or.inl (hr.symm ▸ hhead s hs)
    · rcases List.mem_cons.mp hs with hs | hs
      · exact Or.inr (hs.symm ▸ hhead r hr)
      · exact ih htail hr hs

theorem row_separation {p a q p' a' q' : ℕ} (hr : (p, a, q) ∈ rows)
    (hs : (p', a', q') ∈ rows) (hne : (p, a, q) ≠ (p', a', q')) :
    thresholdUpper p a < thresholdLower p' a' ∨
      thresholdUpper p' a' < thresholdLower p a := by
  rcases rowBefore_or_after (pairwise_of_checkOrdered all_ordered) hr hs hne with h | h
  · exact Or.inl h.2.2
  · exact Or.inr h.2.2

end A000705


namespace A000705

/-- The exponent where the adjacent powers for the base p have equal score. -/
private noncomputable def threshold (p a : ℕ) : ℝ :=
  Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (p : ℝ)

theorem threshold_of_equation {p a : ℕ} (hp : p.Prime) {ε : ℝ}
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ)) :
    threshold p a = ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold threshold
  rw [log_threshold hp h]
  exact mul_div_cancel_right₀ ε (Real.log_pos hp1).ne'

theorem unit_threshold_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    threshold q 1 ≤ threshold p 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpqReal : (p : ℝ) ≤ q := by exact_mod_cast hpq
  simp only [threshold, Nat.cast_one, div_one]
  apply div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (Real.log_pos hp1)
  exact Real.log_le_log (by positivity) hpqReal

theorem threshold_in_window {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) :
    (thresholdLower p a : ℝ) ≤ (logScale : ℝ) * threshold p a ∧
      (logScale : ℝ) * threshold p a ≤ (thresholdUpper p a : ℝ) := by
  let ε := threshold p a
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  have hln : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hRatio : (1 : ℝ) ≤ ((a : ℝ) + 1) / a := (le_div_iff₀ ha0).mpr (by linarith)
  have he : 0 ≤ ε := div_nonneg (Real.log_nonneg hRatio) hln.le
  have hBase := nat_log_interval (show 0 < p by omega)
  have hRat := succ_div_log_interval ha
  simp only [Nat.cast_add, Nat.cast_one] at hRat
  have hEq : (logScale : ℝ) * Real.log (((a : ℝ) + 1) / a) =
      ε * ((logScale : ℝ) * Real.log (p : ℝ)) := by
    dsimp [ε, threshold]
    field_simp
  have ⟨hUpper, hLower⟩ := bounds_at_threshold he hBase.1 hBase.2 hRat.1 hRat.2 hEq
  have hScale : (0 : ℝ) ≤ logScale := Nat.cast_nonneg _
  have hpLow : 0 < natLogLower p := natLogLower_pos hp
  have hpLowR : (0 : ℝ) < natLogLower p := by exact_mod_cast hpLow
  have hpHighR : (0 : ℝ) < natLogUpper p :=
    hpLowR.trans_le (hBase.1.trans hBase.2)
  constructor
  · apply (le_of_mul_le_mul_right ?_ hpHighR)
    calc
      (thresholdLower p a : ℝ) * (natLogUpper p : ℝ) ≤
          (logScale : ℝ) * (pairLogLower (a + 1) a : ℝ) := by
        exact_mod_cast (Nat.div_mul_le_self (logScale * pairLogLower (a + 1) a) (natLogUpper p))
      _ ≤ (logScale : ℝ) * (ε * (natLogUpper p : ℝ)) :=
        mul_le_mul_of_nonneg_left hLower hScale
      _ = ((logScale : ℝ) * ε) * (natLogUpper p : ℝ) := by ring
  · apply (le_of_mul_le_mul_right ?_ hpLowR)
    calc
      ((logScale : ℝ) * ε) * (natLogLower p : ℝ) =
          (logScale : ℝ) * (ε * (natLogLower p : ℝ)) := by ring
      _ ≤ (logScale : ℝ) * (pairLogUpper (a + 1) a : ℝ) :=
        mul_le_mul_of_nonneg_left hUpper hScale
      _ ≤ (thresholdUpper p a : ℝ) * (natLogLower p : ℝ) := by
        let num := logScale * pairLogUpper (a + 1) a
        let den := natLogLower p
        have hNat : num ≤ (num / den + 1) * den := by
          calc
            num = (num / den) * den + num % den := by
              simpa only [Nat.mul_comm] using (Nat.div_add_mod num den).symm
            _ ≤ (num / den) * den + den := Nat.add_le_add_left (Nat.mod_lt _ hpLow).le _
            _ = (num / den + 1) * den := by rw [Nat.add_mul, Nat.one_mul]
        exact_mod_cast hNat

theorem strict_of_disjoint_windows {p q a b : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ha : 0 < a) (hb : 0 < b) (h : thresholdUpper p a < thresholdLower q b) :
    threshold p a < threshold q b := by
  have hS : (0 : ℝ) < logScale := by exact_mod_cast (show 0 < logScale by decide)
  have hpW := threshold_in_window hp ha
  have hqW := threshold_in_window hq hb
  have hr : (thresholdUpper p a : ℝ) < thresholdLower q b := by exact_mod_cast h
  exact lt_of_mul_lt_mul_left ((hpW.2.trans_lt hr).trans_le hqW.1) hS.le

end A000705


namespace A000705

private theorem no_unit_match {p a q r : ℕ} (hp : 2 ≤ p) (ha : 0 < a)
    (hr : 2 ≤ r) (hrow : (p, a, q) ∈ rows) :
    threshold p a ≠ threshold r 1 := by
  obtain ⟨hq, hlo, hhi⟩ := row_bracket hrow
  have hAbove := strict_of_disjoint_windows hp hq ha (by decide : 0 < (1 : ℕ)) hhi
  have hBelow := strict_of_disjoint_windows
    (by omega : 2 ≤ q + 1) hp (by decide : 0 < (1 : ℕ)) ha hlo
  intro heq
  rw [heq] at hAbove hBelow
  by_cases hrq : r ≤ q
  · exact (not_lt_of_ge (unit_threshold_antitone hr hrq)) hAbove
  · exact (not_lt_of_ge (unit_threshold_antitone (by omega : 2 ≤ q + 1)
      (by omega : q + 1 ≤ r))) hBelow

/-- Adjacent-power thresholds for distinct primes cannot coincide at ε ≥ 1/20. -/
theorem no_large_collision {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b) (he : (1 / 20 : ℝ) ≤ ε)
    (hpEq : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ))
    (hqEq : (q : ℝ) ^ ε = ((b : ℝ) + 1) / (b : ℝ)) : False := by
  have hTp := threshold_of_equation hp hpEq
  have hTq := threshold_of_equation hq hqEq
  by_cases ha1 : a = 1
  · subst a
    by_cases hb1 : b = 1
    · subst b
      exact no_same_level hpq (by linarith) hpEq hqEq
    · have hB : 2 ≤ b := by omega
      have hAr := threshold_arithmetic hq hb he hqEq
      obtain ⟨r, hr⟩ := eligible_mem_rows hq hB (nonunit_threshold_bounds hq hB hAr).1 hAr
      exact no_unit_match hq.two_le hb hp.two_le hr (hTq.trans hTp.symm)
  · have hA : 2 ≤ a := by omega
    have hAr := threshold_arithmetic hp ha he hpEq
    obtain ⟨r, hr⟩ := eligible_mem_rows hp hA (nonunit_threshold_bounds hp hA hAr).1 hAr
    by_cases hb1 : b = 1
    · subst b
      exact no_unit_match hp.two_le ha hq.two_le hr (hTp.trans hTq.symm)
    · have hB : 2 ≤ b := by omega
      have hBr := threshold_arithmetic hq hb he hqEq
      obtain ⟨s, hs⟩ := eligible_mem_rows hq hB (nonunit_threshold_bounds hq hB hBr).1 hBr
      have hne : (p, a, r) ≠ (q, b, s) := fun h => hpq (congrArg Prod.fst h)
      rcases row_separation hr hs hne with h | h
      · exact (ne_of_lt (strict_of_disjoint_windows hp.two_le hq.two_le ha hb h)) (hTp.trans hTq.symm)
      · exact (ne_of_lt (strict_of_disjoint_windows hq.two_le hp.two_le hb ha h)) (hTq.trans hTp.symm)

end A000705
namespace OMA.R_oeis_a000705_R1_H2_R3_H2_R1

/-- A collision below the certified range when exactly one index is 1. -/
def H1 : Prop :=
  ∀ p q b : ℕ, p.Prime → q.Prime → p ≠ q → 2 ≤ b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 20 → Transcendental ℤ ε →
      (p : ℝ) ^ ε = 2 → (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

/-- A collision below the certified range when both indices are at least 2. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 2 ≤ a → 2 ≤ b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 20 → Transcendental ℤ ε →
      (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
      (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a000705_R1_H2_R3.H2 := by
  intro hUnit hNonunit p q a b hp hq hpq ha hb ε he _ hTrans hpEq hqEq
  by_cases heLarge : (1 / 20 : ℝ) ≤ ε
  · exact A000705.no_large_collision hp hq hpq ha hb heLarge hpEq hqEq
  · have heSmall : ε < 1 / 20 := lt_of_not_ge heLarge
    by_cases haOne : a = 1
    · subst a
      by_cases hbOne : b = 1
      · subst b
        exact A000705.no_same_level hpq he hpEq hqEq
      · exact hUnit p q b hp hq hpq (by omega) ε he heSmall hTrans
          (by norm_num at hpEq; exact hpEq) hqEq
    · by_cases hbOne : b = 1
      · subst b
        exact hUnit q p a hq hp hpq.symm (by omega) ε he heSmall hTrans
          (by norm_num at hqEq; exact hqEq) hpEq
      · exact hNonunit p q a b hp hq hpq (by omega) (by omega) ε he heSmall hTrans hpEq hqEq

end OMA.R_oeis_a000705_R1_H2_R3_H2_R1
