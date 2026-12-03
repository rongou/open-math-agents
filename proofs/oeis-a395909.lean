import OMAStatements.S_oeis_a395909

/-! A395909. Statement credit: Sudharsan Rajendiran. Formal reduction, reflection and clipping argument by NOELOO6. The sparse-ruler construction and the extremal capacity argument are credited below. -/
/-!
The sparse-ruler construction and its Lean formalization are by Lluis Eriksson,
who strengthened the anonymous November 29, 2026 construction. Source version
v1.0.0, commit 52f50fbbce0503d5d1af4abc076ee1d17593d467, from
https://github.com/lluiseriksson/erdos-170-sparse-rulers .
-/
/-
MIT License

Copyright (c) 2026 Lluis Eriksson

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/



namespace SparseRulers.Weights

def M : ℕ := 120
def N : ℕ := 420
def idxA : ℕ := 150
def scale : ℕ := 10000
def c0 : ℕ := 5451
def extraCoeff : ℕ := M * c0
def sumW : ℕ := 870753
def kTot : ℕ := 1524873
def wMax : ℕ := 4552
def minLHS : ℕ := 1200296

def bIndicator (j : ℤ) : ℕ := if (idxA : ℤ) ≤ j ∧ j < (N : ℤ) then 1 else 0

def wChunks : List (List ℕ) := [
  [1997, 2008, 2020, 2031, 2042, 2054, 2065, 2076, 2087, 2098, 2109, 2120, 2131, 2142, 2153, 2163, 2174, 2185, 2195, 2206],
  [2216, 2226, 2236, 2247, 2257, 2267, 2277, 2287, 2296, 2306, 2316, 2325, 2335, 2344, 2353, 2362, 2371, 2380, 2389, 2398],
  [2406, 2415, 2423, 2432, 2440, 2448, 2456, 2464, 2471, 2479, 2486, 2494, 2501, 2508, 2515, 2522, 2528, 2535, 2541, 2548],
  [2554, 2560, 2565, 2571, 2577, 2582, 2587, 2592, 2597, 2602, 2606, 2611, 2615, 2619, 2623, 2627, 2630, 2634, 2637, 2641],
  [2644, 2647, 2649, 2652, 2655, 2658, 2662, 2665, 2669, 2673, 2676, 2680, 2685, 2689, 2693, 2698, 2703, 2708, 2713, 2718],
  [2724, 2729, 2735, 2741, 2747, 2753, 2760, 2767, 2773, 2780, 2788, 2795, 2803, 2810, 2818, 2827, 2835, 2843, 2852, 2861],
  [2870, 2879, 2889, 2898, 2907, 2917, 2927, 2936, 2946, 2956, 2966, 2976, 2986, 2997, 3007, 3017, 3028, 3039, 3049, 3060],
  [3071, 3082, 3093, 3104, 3116, 3127, 3138, 3150, 3161, 3173, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 66, 98, 131, 164, 198, 231],
  [265, 299, 332, 367, 401, 435, 470, 504, 539, 574, 609, 645, 680, 716, 752, 787, 824, 860, 896, 933],
  [969, 1006, 1043, 1080, 1117, 1155, 1192, 1230, 1268, 1306, 1332, 1358, 1385, 1411, 1437, 1463, 1489, 1514, 1540, 1566],
  [1591, 1617, 1642, 1667, 1692, 1717, 1742, 1767, 1792, 1817, 1841, 1866, 1890, 1915, 1939, 1963, 1987, 2011, 2035, 2059],
  [2083, 2107, 2131, 2154, 2178, 2201, 2225, 2248, 2271, 2295, 2318, 2341, 2364, 2387, 2410, 2433, 2456, 2478, 2501, 2524],
  [2546, 2569, 2592, 2614, 2637, 2659, 2681, 2704, 2726, 2748, 2771, 2793, 2815, 2837, 2859, 2882, 2904, 2926, 2948, 2970],
  [2992, 3014, 3036, 3058, 3080, 3101, 3123, 3145, 3167, 3188, 3210, 3232, 3253, 3275, 3296, 3318, 3339, 3361, 3382, 3403],
  [3425, 3446, 3467, 3488, 3509, 3530, 3551, 3572, 3592, 3613, 3634, 3654, 3675, 3695, 3716, 3736, 3756, 3777, 3797, 3817],
  [3837, 3857, 3876, 3896, 3916, 3935, 3955, 3974, 3994, 4013, 4032, 4051, 4070, 4089, 4108, 4127, 4146, 4164, 4183, 4202],
  [4220, 4238, 4256, 4274, 4293, 4310, 4328, 4346, 4364, 4381, 4399, 4416, 4433, 4451, 4468, 4485, 4502, 4519, 4535, 4552]
]
def pChunks : List (List ℕ) := [
  [0, 1997, 4005, 6025, 8056, 10098, 12152, 14217, 16293, 18380, 20478, 22587, 24707, 26838, 28980, 31133, 33296, 35470, 37655, 39850],
  [42056, 44272, 46498, 48734, 50981, 53238, 55505, 57782, 60069, 62365, 64671, 66987, 69312, 71647, 73991, 76344, 78706, 81077, 83457, 85846],
  [88244, 90650, 93065, 95488, 97920, 100360, 102808, 105264, 107728, 110199, 112678, 115164, 117658, 120159, 122667, 125182, 127704, 130232, 132767, 135308],
  [137856, 140410, 142970, 145535, 148106, 150683, 153265, 155852, 158444, 161041, 163643, 166249, 168860, 171475, 174094, 176717, 179344, 181974, 184608, 187245],
  [189886, 192530, 195177, 197826, 200478, 203133, 205791, 208453, 211118, 213787, 216460, 219136, 221816, 224501, 227190, 229883, 232581, 235284, 237992, 240705],
  [243423, 246147, 248876, 251611, 254352, 257099, 259852, 262612, 265379, 268152, 270932, 273720, 276515, 279318, 282128, 284946, 287773, 290608, 293451, 296303],
  [299164, 302034, 304913, 307802, 310700, 313607, 316524, 319451, 322387, 325333, 328289, 331255, 334231, 337217, 340214, 343221, 346238, 349266, 352305, 355354],
  [358414, 361485, 364567, 367660, 370764, 373880, 377007, 380145, 383295, 386456, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629],
  [389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629],
  [389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629],
  [389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629],
  [389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389662, 389728, 389826, 389957, 390121, 390319],
  [390550, 390815, 391114, 391446, 391813, 392214, 392649, 393119, 393623, 394162, 394736, 395345, 395990, 396670, 397386, 398138, 398925, 399749, 400609, 401505],
  [402438, 403407, 404413, 405456, 406536, 407653, 408808, 410000, 411230, 412498, 413804, 415136, 416494, 417879, 419290, 420727, 422190, 423679, 425193, 426733],
  [428299, 429890, 431507, 433149, 434816, 436508, 438225, 439967, 441734, 443526, 445343, 447184, 449050, 450940, 452855, 454794, 456757, 458744, 460755, 462790],
  [464849, 466932, 469039, 471170, 473324, 475502, 477703, 479928, 482176, 484447, 486742, 489060, 491401, 493765, 496152, 498562, 500995, 503451, 505929, 508430],
  [510954, 513500, 516069, 518661, 521275, 523912, 526571, 529252, 531956, 534682, 537430, 540201, 542994, 545809, 548646, 551505, 554387, 557291, 560217, 563165],
  [566135, 569127, 572141, 575177, 578235, 581315, 584416, 587539, 590684, 593851, 597039, 600249, 603481, 606734, 610009, 613305, 616623, 619962, 623323, 626705],
  [630108, 633533, 636979, 640446, 643934, 647443, 650973, 654524, 658096, 661688, 665301, 668935, 672589, 676264, 679959, 683675, 687411, 691167, 694944, 698741],
  [702558, 706395, 710252, 714128, 718024, 721940, 725875, 729830, 733804, 737798, 741811, 745843, 749894, 753964, 758053, 762161, 766288, 770434, 774598, 778781],
  [782983, 787203, 791441, 795697, 799971, 804264, 808574, 812902, 817248, 821612, 825993, 830392, 834808, 839241, 843692, 848160, 852645, 857147, 861666, 866201],
  [870753]
]

def get20 (cs : List (List ℕ)) (i : ℕ) : ℕ := (cs.getD (i / 20) []).getD (i % 20) 0
def w (i : ℕ) : ℕ := get20 wChunks i
def pref (k : ℕ) : ℕ := get20 pChunks k

def Sfast (e i : ℕ) : ℕ :=
  let hi1 := N - (i + e)
  let lo1 := min hi1 (idxA - (i + e))
  let lo2 := min N (idxA + i + e)
  (pref hi1 - pref lo1) + (pref N - pref lo2)

def S (e i : ℕ) : ℕ :=
  (Finset.range N).sum fun j =>
    w j * (bIndicator ((j : ℤ) + (i : ℤ) + (e : ℤ)) + bIndicator ((j : ℤ) - (i : ℤ) - (e : ℤ)))

def lhsFast (e i : ℕ) : ℕ := M * (w i + (if idxA ≤ i ∧ i < N then c0 else 0)) + Sfast e i
def lhs (e i : ℕ) : ℕ := M * (w i + c0 * bIndicator (i : ℤ)) + S e i

def check20 (P : ℕ → Bool) (base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => P (base + j) && check20 P base j

theorem check20_ok {P : ℕ → Bool} {base m : ℕ} (h : check20 P base m = true) :
    ∀ j < m, P (base + j) = true := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    simp only [check20, Bool.and_eq_true] at h
    by_cases hjm : j = m
    · subst hjm; exact h.1
    · exact ih h.2 j (by omega)

def checkBlocks (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | b + 1 => check20 P (20 * b) 20 && checkBlocks P b

theorem checkBlocks_ok {P : ℕ → Bool} {B : ℕ} (h : checkBlocks P B = true) :
    ∀ k < 20 * B, P k = true := by
  induction B with
  | zero => intro k hk; omega
  | succ B ih =>
    intro k hk
    simp only [checkBlocks, Bool.and_eq_true] at h
    by_cases hlt : k < 20 * B
    · exact ih h.2 k hlt
    · have hj : k - 20 * B < 20 := by omega
      have hk_eq : 20 * B + (k - 20 * B) = k := by omega
      rw [← hk_eq]
      exact check20_ok h.1 (k - 20 * B) hj

theorem pref_zero : pref 0 = 0 := by decide

theorem pref_succ : ∀ k < N, pref (k + 1) = pref k + w k := by
  have h : checkBlocks (fun k => decide (pref (k + 1) = pref k + w k)) 21 = true := by decide
  intro k hk
  exact of_decide_eq_true (checkBlocks_ok h k (by unfold N at hk; omega))

theorem pref_eq_sum : ∀ k ≤ N, pref k = (Finset.range k).sum w := by
  intro k
  induction k with
  | zero => intro _; simp [pref_zero]
  | succ k ih =>
    intro hk
    rw [pref_succ k (by omega), Finset.sum_range_succ, ih (by omega)]

theorem sum_w_eq : (Finset.range N).sum w = sumW := by
  rw [← pref_eq_sum N le_rfl]; decide

theorem w_le_max : ∀ i < N, w i ≤ wMax := by
  have h : checkBlocks (fun i => decide (w i ≤ wMax)) 21 = true := by decide
  intro i hi
  exact of_decide_eq_true (checkBlocks_ok h i (by unfold N at hi; omega))

theorem lp_fast_bound : ∀ i < N, ∀ e < 2, minLHS ≤ lhsFast e i := by
  have h : checkBlocks (fun i => decide (minLHS ≤ lhsFast 0 i) && decide (minLHS ≤ lhsFast 1 i)) 21 = true := by decide
  intro i hi e he
  have h1 := checkBlocks_ok h i (by unfold N at hi; omega)
  simp only [Bool.and_eq_true] at h1
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  · exact of_decide_eq_true h1.1
  · exact of_decide_eq_true h1.2

theorem sum_Ico_eq_pref_sub {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    ((Finset.range b).filter (fun j => a ≤ j)).sum w = pref b - pref a := by
  have hpart : (Finset.range b).sum w = (Finset.range a).sum w + ((Finset.range b).filter (fun j => a ≤ j)).sum w := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range b) (fun j => j < a) w).symm
    have hf1 : (Finset.range b).filter (fun j => j < a) = Finset.range a := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hf2 : (Finset.range b).filter (fun j => ¬ j < a) = (Finset.range b).filter (fun j => a ≤ j) := by
      ext j; simp only [Finset.mem_filter, not_lt]
    rw [hf1, hf2] at h1; exact h1
  rw [pref_eq_sum b hb, pref_eq_sum a (hab.trans hb)]
  omega

theorem S_eq_Sfast (e i : ℕ) : S e i = Sfast e i := by
  unfold S Sfast
  have hsplit : (Finset.range N).sum (fun j => w j * (bIndicator ((j : ℤ) + (i : ℤ) + (e : ℤ)) + bIndicator ((j : ℤ) - (i : ℤ) - (e : ℤ)))) =
      (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) + (i : ℤ) + (e : ℤ))) +
      (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) - (i : ℤ) - (e : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have h1 : (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) + (i : ℤ) + (e : ℤ))) =
      pref (N - (i + e)) - pref (min (N - (i + e)) (idxA - (i + e))) := by
    have hf : (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) + (i : ℤ) + (e : ℤ))) =
        ((Finset.range (N - (i + e))).filter (fun j => min (N - (i + e)) (idxA - (i + e)) ≤ j)).sum w := by
      rw [Finset.sum_filter]
      have hsub : N - (i + e) ≤ N := Nat.sub_le N (i + e)
      rw [← Finset.sum_subset (Finset.range_mono hsub)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        unfold bIndicator
        split_ifs <;> omega
      · intro j hj hnot
        have hj' := Finset.mem_range.mp hj
        have hnot' : ¬ j < N - (i + e) := by simpa [Finset.mem_range] using hnot
        unfold bIndicator
        split_ifs <;> omega
    rw [hf, sum_Ico_eq_pref_sub (Nat.min_le_left _ _) (Nat.sub_le _ _)]
  have h2 : (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) - (i : ℤ) - (e : ℤ))) =
      pref N - pref (min N (idxA + i + e)) := by
    have hf : (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) - (i : ℤ) - (e : ℤ))) =
        ((Finset.range N).filter (fun j => min N (idxA + i + e) ≤ j)).sum w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      unfold bIndicator
      split_ifs <;> omega
    rw [hf, sum_Ico_eq_pref_sub (Nat.min_le_left _ _) le_rfl]
  exact congrArg₂ (· + ·) h1 h2

theorem lp_bound : ∀ i < N, ∀ e < 2, minLHS ≤ lhs e i := by
  intro i hi e he
  have h1 := lp_fast_bound i hi e he
  unfold lhs lhsFast at *
  rw [S_eq_Sfast]
  have hbi : c0 * bIndicator (i : ℤ) = if idxA ≤ i ∧ i < N then c0 else 0 := by
    unfold bIndicator
    by_cases hcond : idxA ≤ i ∧ i < N
    · simp [hcond]
    · simp [hcond]
  rw [hbi]
  exact h1

theorem exact_margin_73_25 :
    25 * (M * scale + (N - idxA) * scale + kTot) ^ 2 < 73 * (2 * N * M * scale ^ 2) := by
  norm_num [M, N, idxA, scale, kTot]

end SparseRulers.Weights



/-!
# Pure Finite-Sum Concentration (Chebyshev + Markov + Averaging) on `Fin k → Fin T`

Avoids heavy `MeasureTheory` imports by working directly with exact finite sums
over the uniform sample space `Ω := Fin k → Fin T` (`|Ω| = T ^ k`).
-/

noncomputable section

open scoped BigOperators

namespace SparseRulers.FiniteProb

section PiSums

variable {k T : ℕ}

/-- Splitting a sum over `Fin k → Fin T` at one coordinate `t : Fin k`. -/
lemma sum_pi_single_coord (t : Fin k) (f : Fin T → ℝ) :
    (∑ ω : Fin k → Fin T, f (ω t)) = (T ^ (k - 1) : ℝ) * (∑ x : Fin T, f x) := by
  classical
  have hk : 1 ≤ k := by have := t.isLt; omega
  -- Bijection (Fin k → Fin T) ≃ Fin T × ({i : Fin k // i ≠ t} → Fin T)
  let e : (Fin k → Fin T) ≃ Fin T × ({i : Fin k // i ≠ t} → Fin T) :=
    { toFun := fun ω => (ω t, fun i => ω i.1)
      invFun := fun p i => if h : i = t then p.1 else p.2 ⟨i, h⟩
      left_inv := fun ω => by funext i; by_cases h : i = t <;> simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i i; simp [i.2] }
  rw [Fintype.sum_equiv e (fun ω => f (ω t)) (fun p => f p.1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique, Nat.cast_pow]

/-- Splitting a sum over `Fin k → Fin T` at two distinct coordinates `t1 ≠ t2`. -/
lemma sum_pi_two_coords {t1 t2 : Fin k} (hne : t1 ≠ t2) (f1 f2 : Fin T → ℝ) :
    (∑ ω : Fin k → Fin T, f1 (ω t1) * f2 (ω t2)) =
      (T ^ (k - 2) : ℝ) * (∑ x : Fin T, f1 x) * (∑ y : Fin T, f2 y) := by
  classical
  have hk2 : 2 ≤ k := by
    have h1 := t1.2; have h2 := t2.2
    have : t1.1 ≠ t2.1 := fun h => hne (Fin.ext h)
    omega
  let e : (Fin k → Fin T) ≃ (Fin T × Fin T) × ({i : Fin k // i ≠ t1 ∧ i ≠ t2} → Fin T) :=
    { toFun := fun ω => ((ω t1, ω t2), fun i => ω i.1)
      invFun := fun p i =>
        if h1 : i = t1 then p.1.1
        else if h2 : i = t2 then p.1.2
        else p.2 ⟨i, h1, h2⟩
      left_inv := fun ω => by
        funext i
        by_cases h1 : i = t1
        · simp [h1]
        · by_cases h2 : i = t2 <;> simp [h1, h2, hne.symm]
      right_inv := fun p => by
        ext
        · simp
        · simp [hne.symm]
        · rename_i i; simp [i.2.1, i.2.2] }
  rw [Fintype.sum_equiv e (fun ω => f1 (ω t1) * f2 (ω t2)) (fun p => f1 p.1.1 * f2 p.1.2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hprod : ∑ x : Fin T, ∑ y : Fin T, f1 x * f2 y = (∑ x : Fin T, f1 x) * (∑ y : Fin T, f2 y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hprod]
  have hcard : Fintype.card ({i : Fin k // i ≠ t1 ∧ i ≠ t2} → Fin T) = T ^ (k - 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    have hsub : (Finset.univ.filter (fun i : Fin k => i ≠ t1 ∧ i ≠ t2)) = Finset.univ \ {t1, t2} := by
      ext i; simp
    rw [Fintype.card_subtype, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hne]
  rw [hcard, Nat.cast_pow]
  ring

/-- Binomial variance bound: for `A ⊆ Fin T`, `Z(ω) = #{t | ω t ∈ A}` has variance `≤ μ = k |A| / T`. -/
lemma sum_sq_sub_mean_le (k T : ℕ) (hT : 1 ≤ T) (A : Finset (Fin T)) :
    let μ : ℝ := (k : ℝ) * (A.card : ℝ) / (T : ℝ)
    let Z : (Fin k → Fin T) → ℝ := fun ω => ∑ t : Fin k, if ω t ∈ A then (1 : ℝ) else 0
    (∑ ω : Fin k → Fin T, (Z ω - μ) ^ 2) ≤ ((T ^ k : ℕ) : ℝ) * μ := by
  classical
  intro μ Z
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  let pA : ℝ := (A.card : ℝ) / (T : ℝ)
  let g : Fin T → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - pA
  have hg_sum : ∑ x : Fin T, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, pA]
    field_simp [hT_pos.ne']
    ring
  have hg_sq_sum : ∑ x : Fin T, (g x) ^ 2 ≤ (A.card : ℝ) := by
    have h1 : ∑ x : Fin T, (g x) ^ 2 = (A.card : ℝ) * (1 - pA) := by
      have hexp : ∀ x : Fin T, (g x) ^ 2 = (if x ∈ A then (1 : ℝ) else 0) - 2 * pA * (if x ∈ A then 1 else 0) + pA ^ 2 := by
        intro x
        by_cases hx : x ∈ A
        · simp [g, hx]; ring
        · simp [g, hx]
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_fin, pA]
      field_simp [hT_pos.ne']
      ring
    rw [h1]
    have hpA_nn : 0 ≤ pA := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  have hZ_sub : ∀ ω : Fin k → Fin T, Z ω - μ = ∑ t : Fin k, g (ω t) := by
    intro ω
    simp only [Z, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, μ, pA]
    ring
  simp_rw [hZ_sub, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ t1 : Fin k,
      (∑ ω : Fin k → Fin T, ∑ t2 : Fin k, g (ω t1) * g (ω t2)) ≤ (T ^ (k - 1) : ℝ) * (A.card : ℝ) := by
    intro t1
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single t1]
    · have h1 := sum_pi_single_coord t1 (fun x => g x * g x)
      rw [h1]
      have hsq : ∑ x : Fin T, g x * g x ≤ (A.card : ℝ) := by simpa [sq] using hg_sq_sum
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    · intro t2 _ hne
      rw [sum_pi_two_coords hne.symm g g, hg_sum, mul_zero]
    · intro h; exact absurd (Finset.mem_univ t1) h
  calc ∑ t1 : Fin k, ∑ ω : Fin k → Fin T, ∑ t2 : Fin k, g (ω t1) * g (ω t2)
      ≤ ∑ _t1 : Fin k, ((T ^ (k - 1) : ℝ) * (A.card : ℝ)) := Finset.sum_le_sum fun t1 _ => hterm t1
    _ = (k : ℝ) * ((T ^ (k - 1) : ℝ) * (A.card : ℝ)) := by simp
    _ = ((T ^ k : ℕ) : ℝ) * μ := by
        cases k with
        | zero => simp [μ]
        | succ k' =>
          simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_mul, Nat.cast_pow, μ]
          field_simp [hT_pos.ne']

/-- Exact sum of ordered collisions `Z_b(ω) * (Z_b(ω) - 1)` over `Ω = Fin k → Fin T`. -/
lemma sum_collisions_eq (k T : ℕ) (hT : 1 ≤ T) (Ab : Finset (Fin T)) :
    let Zb : (Fin k → Fin T) → ℕ := fun ω => (Finset.univ.filter (fun t : Fin k => ω t ∈ Ab)).card
    (∑ ω : Fin k → Fin T, ((Zb ω * (Zb ω - 1) : ℕ) : ℝ)) =
      ((T ^ k : ℕ) : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((Ab.card : ℝ) / (T : ℝ)) ^ 2 := by
  classical
  intro Zb
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  -- Rewrite Zb(ω) * (Zb(ω) - 1) as ∑ t1, ∑ t2 ≠ t1, 1_{ω t1 ∈ Ab} * 1_{ω t2 ∈ Ab}
  let ind : Fin T → ℝ := fun x => if x ∈ Ab then 1 else 0
  have hind_sum : ∑ x : Fin T, ind x = (Ab.card : ℝ) := by
    simp [ind]
  have hpair : ∀ ω : Fin k → Fin T,
      ((Zb ω * (Zb ω - 1) : ℕ) : ℝ) =
        ∑ t1 : Fin k, ∑ t2 ∈ Finset.univ.erase t1, ind (ω t1) * ind (ω t2) := by
    intro ω
    let S := Finset.univ.filter (fun t : Fin k => ω t ∈ Ab)
    have h1 : ∑ t1 : Fin k, ∑ t2 ∈ Finset.univ.erase t1, ind (ω t1) * ind (ω t2) =
        ((S.offDiag).card : ℝ) := by
      have hcard_off : (S.offDiag).card = ∑ t1 ∈ S, (S.erase t1).card := by
        rw [Finset.offDiag_card]
        have hsum : ∑ t1 ∈ S, (S.erase t1).card = ∑ _t1 ∈ S, (S.card - 1) :=
          Finset.sum_congr rfl fun t1 ht1 => Finset.card_erase_of_mem ht1
        rw [hsum, Finset.sum_const, smul_eq_mul, mul_tsub, mul_one]
      rw [hcard_off, Nat.cast_sum]
      have hrewrite : ∀ t1 : Fin k,
          ∑ t2 ∈ Finset.univ.erase t1, ind (ω t1) * ind (ω t2) =
            if t1 ∈ S then ((S.erase t1).card : ℝ) else 0 := by
        intro t1
        by_cases h1 : t1 ∈ S
        · have h1' : ω t1 ∈ Ab := (Finset.mem_filter.mp h1).2
          simp only [if_pos h1, ind, if_pos h1', one_mul]
          have hfilt : (Finset.univ.erase t1).filter (fun t2 => ω t2 ∈ Ab) = S.erase t1 := by
            ext t2; simp [S, and_comm]
          rw [Finset.sum_boole, hfilt]
        · have h1' : ω t1 ∉ Ab := fun hm => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ t1, hm⟩)
          simp [if_neg h1, ind, h1']
      simp_rw [hrewrite, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Finset.offDiag_card]
    have hle : Zb ω ≤ Zb ω * Zb ω := Nat.le_mul_self _
    have hmul_sub : Zb ω * (Zb ω - 1) = Zb ω * Zb ω - Zb ω := Nat.mul_sub_one _ _
    rw [hmul_sub]
  simp_rw [hpair]
  rw [Finset.sum_comm]
  have hinner : ∀ t1 : Fin k,
      (∑ ω : Fin k → Fin T, ∑ t2 ∈ Finset.univ.erase t1, ind (ω t1) * ind (ω t2)) =
        ((k - 1 : ℕ) : ℝ) * ((T ^ (k - 2) : ℝ) * (Ab.card : ℝ) * (Ab.card : ℝ)) := by
    intro t1
    rw [Finset.sum_comm]
    have hconst : ∀ t2 ∈ Finset.univ.erase t1,
        (∑ ω : Fin k → Fin T, ind (ω t1) * ind (ω t2)) =
          (T ^ (k - 2) : ℝ) * (Ab.card : ℝ) * (Ab.card : ℝ) := by
      intro t2 ht2
      have hne : t1 ≠ t2 := (Finset.ne_of_mem_erase ht2).symm
      rw [sum_pi_two_coords hne ind ind, hind_sum]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t1),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases k with _ | _ | k'
  · simp
  · simp
  · have hsub2 : k' + 1 + 1 - 2 = k' := by omega
    have hsub1 : k' + 1 + 1 - 1 = k' + 1 := by omega
    rw [hsub2, hsub1]
    simp only [Nat.cast_pow]
    have hpow : (T : ℝ) ^ (k' + 1 + 1) = (T : ℝ) ^ k' * (T : ℝ) ^ 2 := by rw [pow_succ, pow_succ]; ring
    rw [hpow]
    field_simp [hT_pos.ne']

/-- Finite averaging / pigeonhole: if the average of `f` over a nonempty finite type is `≤ c`,
then some `ω` achieves `f ω ≤ c`. -/
lemma exists_le_of_sum_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (h : (∑ ω : α, f ω) ≤ (Fintype.card α : ℝ) * c) : ∃ ω : α, f ω ≤ c := by
  by_contra hall
  push Not at hall
  have hlt : (∑ _ω : α, c) < ∑ ω : α, f ω :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ => hall ω)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  linarith

end PiSums

end SparseRulers.FiniteProb

end



/-!
# Lemma 2: Simultaneous Covers by Hyperplanes over F_q

Given a prime `q`, finite sets `B`, `Y`, and a finite nonempty index set `D` with
edge-disjoint matchings `M d ⊆ B × Y` of size `q + 1`, we construct a finite-dimensional
`ZMod q`-vector space `V` of dimension `2 * h` together with subspaces `P b` (dim `h`)
and `R y` (dim `h - 1`) such that:
1. `P b ⊔ P b' = ⊤` for all `b ≠ b'`, and
2. `∀ d : D, ∀ v : V, ∃ p ∈ M d, v ∈ P p.1 ⊔ R p.2`.
-/

noncomputable section

open scoped BigOperators
open Module

namespace SparseRulers.HyperplaneCover

section Helpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Every nonzero element `w : E` admits an `F`-linear functional `f : E →ₗ[F] F` with `f w = 1`. -/
lemma exists_functional_eq_one [FiniteDimensional F E] {w : E} (hw : w ≠ 0) :
    ∃ f : E →ₗ[F] F, f w = 1 := by
  have hspan : (Submodule.span F ({w} : Set E)).subtype (⟨w, Submodule.subset_span rfl⟩) = w := rfl
  let g : Submodule.span F ({w} : Set E) →ₗ[F] F :=
    (LinearEquiv.toSpanNonzeroSingleton F E w hw).symm.toLinearMap
  have hg : g ⟨w, Submodule.subset_span rfl⟩ = 1 := by
    apply (LinearEquiv.toSpanNonzeroSingleton F E w hw).injective
    simp [g]
  obtain ⟨f, hf⟩ := LinearMap.exists_extend g
  refine ⟨f, ?_⟩
  have := LinearMap.congr_fun hf ⟨w, Submodule.subset_span rfl⟩
  simpa [hg] using this

end Helpers

private abbrev HCU (B E : Type) := E × (B → E)
private abbrev HCX (D B E : Type) := D → HCU B E
private abbrev HCW (D B E : Type) := HCX D B E × HCX D B E

/-- Main Simultaneous Hyperplane Cover Lemma (Lemma 2). -/
theorem simultaneous_hyperplane_cover
    (q : ℕ) [Fact q.Prime]
    {B Y D : Type} [Fintype B] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] [Nonempty D]
    (M : D → Finset (B × Y))
    (hcard : ∀ d, (M d).card = q + 1)
    (hleft : ∀ d b b' y, (b, y) ∈ M d → (b', y) ∈ M d → b = b')
    (hright : ∀ d b y y', (b, y) ∈ M d → (b, y') ∈ M d → y = y')
    (hdisj : ∀ d d' p, p ∈ M d → p ∈ M d' → d = d') :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod q) V) (_ : FiniteDimensional (ZMod q) V)
      (h : ℕ) (P : B → Submodule (ZMod q) V) (R : Y → Submodule (ZMod q) V),
      1 ≤ h ∧
      finrank (ZMod q) V = 2 * h ∧
      (∀ b, finrank (ZMod q) (P b) = h) ∧
      (∀ y, finrank (ZMod q) (R y) = h - 1) ∧
      (∀ b b', b ≠ b' → P b ⊔ P b' = ⊤) ∧
      (∀ d, ∀ v : V, ∃ p ∈ M d, v ∈ P p.1 ⊔ R p.2) := by
  classical
  let F := ZMod q
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  have hq_ge2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  -- Choose extension degree r ≥ 2 large enough so |E| > |B| + q + 2
  let r : ℕ := max 2 (Fintype.card B + q + 3)
  have hr_pos : 0 < r := by omega
  have hr_ge2 : 2 ≤ r := le_max_left _ _
  let E := GaloisField q r
  letI : Fintype E := Fintype.ofFinite E
  have hE_card : Fintype.card E = q ^ r := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q r hr_pos.ne'
  have hqr_gt : Fintype.card B + q + 2 < q ^ r := by
    have hpow : r < q ^ r := Nat.lt_pow_self (by omega : 1 < q)
    omega
  -- Pick θ ∈ E \ range(algebraMap F E)
  have hθ_ex : ∃ θ : E, θ ∉ Set.range (algebraMap F E) := by
    by_contra h
    push Not at h
    have hsurj : Function.Surjective (algebraMap F E) := fun x => h x
    have hle : Fintype.card E ≤ Fintype.card F := Fintype.card_le_of_surjective _ hsurj
    rw [hE_card, ZMod.card] at hle
    have hlt : q < q ^ r := by
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  obtain ⟨θ, hθ⟩ := hθ_ex
  -- The q + 1 plane-line representatives in E × E
  let linePair : Option F → E × E
    | none => (1, 0)
    | some t => (θ + algebraMap F E t, 1)
  have hline_fst_ne : ∀ o : Option F, (linePair o).1 ≠ 0 := by
    intro o
    cases o with
    | none => simp [linePair]
    | some t =>
      simp only [linePair]
      intro h0
      apply hθ
      refine ⟨-t, ?_⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left h0).symm
  let lineSlope (o : Option F) : E := (linePair o).2 / (linePair o).1
  have hlineSlope_inj : Function.Injective lineSlope := by
    intro o1 o2 hEq
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some t2 =>
        simp only [lineSlope, linePair, zero_div] at hEq
        have h1 : (1 : E) / (θ + algebraMap F E t2) ≠ 0 :=
          div_ne_zero one_ne_zero (hline_fst_ne (some t2))
        exact absurd hEq.symm h1
    | some t1 =>
      cases o2 with
      | none =>
        simp only [lineSlope, linePair, zero_div] at hEq
        have h1 : (1 : E) / (θ + algebraMap F E t1) ≠ 0 :=
          div_ne_zero one_ne_zero (hline_fst_ne (some t1))
        exact absurd hEq h1
      | some t2 =>
        simp only [lineSlope, linePair, one_div] at hEq
        have hinv := inv_injective hEq
        have hadd : algebraMap F E t1 = algebraMap F E t2 := add_left_cancel hinv
        exact congrArg some ((algebraMap F E).injective hadd)
  -- The set of line slopes in E has size q + 1
  let lineSlopes : Finset E := Finset.univ.image lineSlope
  have hlineSlopes_card : lineSlopes.card = q + 1 := by
    rw [Finset.card_image_of_injective _ hlineSlope_inj, Finset.card_univ, Fintype.card_option, ZMod.card]
  -- Pick one reserved slope lamRes ∉ lineSlopes
  have hres_ex : ∃ lamRes : E, lamRes ∉ lineSlopes := by
    have hlt : lineSlopes.card < (Finset.univ : Finset E).card := by
      rw [hlineSlopes_card, Finset.card_univ, hE_card]
      omega
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨x, hx⟩
  obtain ⟨lamRes, hlamRes⟩ := hres_ex
  -- For each d : D, assign a bijection e_d : {p // p ∈ M d} ≃ Option F
  have he_ex : ∀ d : D, Nonempty ({p // p ∈ M d} ≃ Option F) := by
    intro d
    apply Fintype.card_eq.mp
    rw [Fintype.card_coe, hcard d, Fintype.card_option, ZMod.card]
  let e : ∀ d : D, {p // p ∈ M d} ≃ Option F := fun d => Classical.choice (he_ex d)
  -- For each d : D, build an injective slope map lam d : B → E agreeing with lineSlope on matched b's and avoiding lamRes
  let matchedB (d : D) : Finset B := (M d).image Prod.fst
  have hlam_ex : ∀ d : D, ∃ lam : B → E,
      Function.Injective lam ∧
      (∀ b, lam b ≠ lamRes) ∧
      (∀ (b : B) (y : Y) (h : (b, y) ∈ M d), lam b = lineSlope (e d ⟨(b, y), h⟩)) := by
    intro d
    -- Available unused slopes outside lineSlopes ∪ {lamRes}
    let avail : Finset E := Finset.univ \ (insert lamRes lineSlopes)
    let unmatched : Finset B := Finset.univ \ matchedB d
    have hunm_le : unmatched.card ≤ avail.card := by
      have h1 : unmatched.card ≤ Fintype.card B := Finset.card_le_univ unmatched
      have h2 : (insert lamRes lineSlopes).card = q + 2 := by
        rw [Finset.card_insert_of_notMem hlamRes, hlineSlopes_card]
      have h3 : avail.card = q ^ r - (q + 2) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hE_card, h2]
      omega
    obtain ⟨g, hg_inj⟩ := Function.Embedding.nonempty_of_card_le (α := {b // b ∈ unmatched}) (β := {x // x ∈ avail})
      (by simpa [Fintype.card_coe] using hunm_le)
    -- Define lam d b
    let lam : B → E := fun b =>
      if h : ∃ y, (b, y) ∈ M d then
        lineSlope (e d ⟨(b, h.choose), h.choose_spec⟩)
      else
        (g ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [matchedB, Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right]
          exact h⟩⟩).1
    have hlam_matched : ∀ (b : B) (y : Y) (h : (b, y) ∈ M d), lam b = lineSlope (e d ⟨(b, y), h⟩) := by
      intro b y h
      have hex : ∃ y', (b, y') ∈ M d := ⟨y, h⟩
      simp only [lam, dif_pos hex]
      have hy : hex.choose = y := hright d b hex.choose y hex.choose_spec h
      congr 1; ext; simp [hy]
    have hlam_unm : ∀ b, ¬ (∃ y, (b, y) ∈ M d) → lam b ∈ avail := by
      intro b hb
      simp only [lam, dif_neg hb]
      exact (g _).2
    refine ⟨lam, ?_, ?_, hlam_matched⟩
    · intro b1 b2 hEq
      by_cases h1 : ∃ y, (b1, y) ∈ M d <;> by_cases h2 : ∃ y, (b2, y) ∈ M d
      · obtain ⟨y1, hy1⟩ := h1; obtain ⟨y2, hy2⟩ := h2
        rw [hlam_matched b1 y1 hy1, hlam_matched b2 y2 hy2] at hEq
        have heq_p := (e d).injective (hlineSlope_inj hEq)
        exact congrArg (fun x => x.1.1) heq_p
      · obtain ⟨y1, hy1⟩ := h1
        rw [hlam_matched b1 y1 hy1] at hEq
        have hmem := hlam_unm b2 h2
        rw [← hEq] at hmem
        simp only [avail, Finset.mem_sdiff, Finset.mem_insert, lineSlopes, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        exact False.elim (hmem (Or.inr ⟨_, rfl⟩))
      · obtain ⟨y2, hy2⟩ := h2
        rw [hlam_matched b2 y2 hy2] at hEq
        have hmem := hlam_unm b1 h1
        rw [hEq] at hmem
        simp only [avail, Finset.mem_sdiff, Finset.mem_insert, lineSlopes, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        exact False.elim (hmem (Or.inr ⟨_, rfl⟩))
      · simp only [lam, dif_neg h1, dif_neg h2] at hEq
        have hsub : g ⟨b1, _⟩ = g ⟨b2, _⟩ := Subtype.ext hEq
        exact congrArg Subtype.val (hg_inj hsub)
    · intro b
      by_cases hb : ∃ y, (b, y) ∈ M d
      · obtain ⟨y, hy⟩ := hb
        rw [hlam_matched b y hy]
        intro hEq
        apply hlamRes
        rw [← hEq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · have hmem := hlam_unm b hb
        simp only [avail, Finset.mem_sdiff, Finset.mem_insert] at hmem
        intro hEq
        exact hmem.2 (Or.inl hEq)
  let lam : D → B → E := fun d => (hlam_ex d).choose
  have hlam_inj : ∀ d, Function.Injective (lam d) := fun d => (hlam_ex d).choose_spec.1
  have hlam_ne_res : ∀ d b, lam d b ≠ lamRes := fun d => (hlam_ex d).choose_spec.2.1
  have hlam_match : ∀ d b y (h : (b, y) ∈ M d), lam d b = lineSlope (e d ⟨(b, y), h⟩) :=
    fun d => (hlam_ex d).choose_spec.2.2

  -- Vector spaces HCU, HCX, HCW, V = Dual F HCW (using reducible abbrevs so simp sees Prod/Pi)
  haveI : FiniteDimensional F E := inferInstance
  haveI : FiniteDimensional F (HCU B E) := inferInstance
  haveI : FiniteDimensional F (HCX D B E) := inferInstance
  haveI : FiniteDimensional F (HCW D B E) := inferInstance
  let V := Module.Dual F (HCW D B E)
  haveI : FiniteDimensional F V := inferInstance
  let h : ℕ := finrank F (HCX D B E)
  have hh_pos : 1 ≤ h := by
    have hE_rank : 1 ≤ finrank F E := Module.finrank_pos
    have hU_rank : 1 ≤ finrank F (HCU B E) := by
      rw [Module.finrank_prod]; omega
    have hX_rank : finrank F (HCX D B E) = Fintype.card D * finrank F (HCU B E) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hD_pos : 1 ≤ Fintype.card D := Fintype.card_pos
    change 1 ≤ finrank F (HCX D B E)
    rw [hX_rank]
    exact Nat.mul_pos hD_pos hU_rank
  have hW_rank : finrank F (HCW D B E) = 2 * h := by
    change finrank F (HCX D B E × HCX D B E) = 2 * finrank F (HCX D B E)
    rw [Module.finrank_prod]; omega
  have hV_rank : finrank F V = 2 * h := by
    rw [Subspace.dual_finrank_eq, hW_rank]

  -- Subspaces D_b ⊆ HCW D B E of dimension h
  let gB (b : B) : HCX D B E →ₗ[F] HCW D B E :=
    { toFun := fun x => (x, fun d => (lam d b * (x d).1, fun i => lam d b * (x d).2 i))
      map_add' := fun x y => by
        refine Prod.ext rfl (funext fun d => Prod.ext ?_ (funext fun i => ?_))
        · change lam d b * ((x d).1 + (y d).1) = lam d b * (x d).1 + lam d b * (y d).1; ring
        · change lam d b * ((x d).2 i + (y d).2 i) = lam d b * (x d).2 i + lam d b * (y d).2 i; ring
      map_smul' := fun c x => by
        refine Prod.ext rfl (funext fun d => Prod.ext ?_ (funext fun i => ?_))
        · change lam d b * (c • (x d).1) = c • (lam d b * (x d).1)
          simp only [Algebra.smul_def]; ring
        · change lam d b * (c • (x d).2 i) = c • (lam d b * (x d).2 i)
          simp only [Algebra.smul_def]; ring }
  have hgB_inj : ∀ b, Function.Injective (gB b) := fun b x y hEq => congrArg Prod.fst hEq
  let Db (b : B) : Submodule F (HCW D B E) := LinearMap.range (gB b)
  have hDb_rank : ∀ b, finrank F (Db b) = h := fun b =>
    LinearMap.finrank_range_of_inj (hgB_inj b)
  have hDb_disj : ∀ b b', b ≠ b' → Db b ⊓ Db b' = ⊥ := by
    intro b b' hne
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, z⟩ ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
    have hx12 : x1 = x2 := (congrArg Prod.fst hx1).trans (congrArg Prod.fst hx2).symm
    subst hx12
    have hz := (congrArg Prod.snd hx1).trans (congrArg Prod.snd hx2).symm
    have hx0 : x1 = 0 := by
      funext d
      have hzd := congrFun hz d
      have hlam_ne : lam d b ≠ lam d b' := fun heq => hne (hlam_inj d heq)
      have hsub_ne : lam d b - lam d b' ≠ 0 := sub_ne_zero.mpr hlam_ne
      ext
      · have h1 : lam d b * (x1 d).1 = lam d b' * (x1 d).1 := congrArg Prod.fst hzd
        have : (lam d b - lam d b') * (x1 d).1 = 0 := by rw [sub_mul, h1, sub_self]
        exact (mul_eq_zero.mp this).resolve_left hsub_ne
      · rename_i i
        have h2 : lam d b * (x1 d).2 i = lam d b' * (x1 d).2 i := congrFun (congrArg Prod.snd hzd) i
        have : (lam d b - lam d b') * (x1 d).2 i = 0 := by rw [sub_mul, h2, sub_self]
        exact (mul_eq_zero.mp this).resolve_left hsub_ne
    subst hx0
    rw [← hx1]
    refine Prod.ext rfl (funext fun d => Prod.ext ?_ (funext fun i => ?_)) <;> simp [gB]

  -- Block maps T_y d and vectors e_y d for each y : Y
  let blockData (y : Y) (d : D) : (HCU B E →ₗ[F] HCU B E) × HCU B E :=
    if hy : ∃ b, (b, y) ∈ M d then
      let b := hy.choose
      let hby : (b, y) ∈ M d := hy.choose_spec
      let w : E := (linePair (e d ⟨(b, y), hby⟩)).1
      have hw : w ≠ 0 := hline_fst_ne _
      let f : E →ₗ[F] F := (exists_functional_eq_one hw).choose
      let T : HCU B E →ₗ[F] HCU B E :=
        { toFun := fun u =>
            ( lam d b * u.1 + ∑ i : B, (u.2 i - u.1),
              fun i => lam d i * u.2 i +
                if i = b then (u.1 - algebraMap F E (f u.1) * w)
                else (lam d b - lam d i) * u.1 )
          map_add' := fun u1 u2 => by
            refine Prod.ext ?_ (funext fun i => ?_)
            · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
              have hsum : ∑ i : B, (u1.2 i + u2.2 i - (u1.1 + u2.1)) =
                  (∑ i : B, (u1.2 i - u1.1)) + ∑ i : B, (u2.2 i - u2.1) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hsum]; ring
            · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
              split_ifs <;> ring
          map_smul' := fun c u => by
            refine Prod.ext ?_ (funext fun i => ?_)
            · change lam d b * (c • u.1) + ∑ i : B, (c • u.2 i - c • u.1) =
                c • (lam d b * u.1 + ∑ i : B, (u.2 i - u.1))
              simp only [Algebra.smul_def, mul_add]
              congr 1
              · ring
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
            · change lam d i * (c • u.2 i) +
                  (if i = b then (c • u.1 - algebraMap F E (f (c • u.1)) * w)
                   else (lam d b - lam d i) * (c • u.1)) =
                c • (lam d i * u.2 i +
                  if i = b then (u.1 - algebraMap F E (f u.1) * w)
                  else (lam d b - lam d i) * u.1)
              simp only [LinearMap.map_smul, smul_eq_mul, map_mul]
              simp only [Algebra.smul_def]
              split_ifs <;> ring }
      (T, (0, Pi.single b w))
    else
      let T : HCU B E →ₗ[F] HCU B E :=
        { toFun := fun u => (lamRes * u.1, fun i => lamRes * u.2 i)
          map_add' := fun u1 u2 => by
            refine Prod.ext ?_ (funext fun i => ?_)
            · change lamRes * (u1.1 + u2.1) = lamRes * u1.1 + lamRes * u2.1; ring
            · change lamRes * (u1.2 i + u2.2 i) = lamRes * u1.2 i + lamRes * u2.2 i; ring
          map_smul' := fun c u => by
            refine Prod.ext ?_ (funext fun i => ?_)
            · change lamRes * (c • u.1) = c • (lamRes * u.1)
              simp only [Algebra.smul_def]; ring
            · change lamRes * (c • u.2 i) = c • (lamRes * u.2 i)
              simp only [Algebra.smul_def]; ring }
      (T, (1, 0))

  have hed_ne : ∀ y d, (blockData y d).2 ≠ 0 := by
    intro y d
    simp only [blockData]
    split_ifs with hy
    · intro h0
      have h2 := congrFun (congrArg Prod.snd h0) hy.choose
      simp only [Prod.snd_zero, Pi.zero_apply, Pi.single_eq_same] at h2
      exact hline_fst_ne _ h2
    · intro h0
      have h1 := congrArg Prod.fst h0
      simp only [Prod.fst_zero, one_ne_zero] at h1

  let gY (y : Y) : (HCX D B E × F) →ₗ[F] HCW D B E :=
    { toFun := fun xc => (xc.1, fun d => (blockData y d).1 (xc.1 d) + xc.2 • (blockData y d).2)
      map_add' := fun a b =>
        Prod.ext rfl (funext fun d => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul]
          abel)
      map_smul' := fun c a =>
        Prod.ext rfl (funext fun d => by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
            map_smul, smul_add, smul_eq_mul, mul_smul]) }
  have hgY_inj : ∀ y, Function.Injective (gY y) := by
    intro y ⟨x1, c1⟩ ⟨x2, c2⟩ hEq
    have hx : x1 = x2 := congrArg Prod.fst hEq
    subst hx
    have hz := congrArg Prod.snd hEq
    obtain ⟨d0⟩ := ‹Nonempty D›
    have hzd := congrFun hz d0
    dsimp only [gY, LinearMap.coe_mk, AddHom.coe_mk] at hzd
    have hsmul : c1 • (blockData y d0).2 = c2 • (blockData y d0).2 := add_left_cancel hzd
    have hsub : (c1 - c2) • (blockData y d0).2 = 0 := by rw [sub_smul, hsmul, sub_self]
    have hc : c1 - c2 = 0 := (smul_eq_zero.mp hsub).resolve_right (hed_ne y d0)
    exact Prod.ext rfl (sub_eq_zero.mp hc)
  let D'y (y : Y) : Submodule F (HCW D B E) := LinearMap.range (gY y)
  have hD'y_rank : ∀ y, finrank F (D'y y) = h + 1 := by
    intro y
    rw [LinearMap.finrank_range_of_inj (hgY_inj y), Module.finrank_prod, Module.finrank_self]

  -- Dual annihilators P b and R y
  let P (b : B) : Submodule F V := (Db b).dualAnnihilator
  let R (y : Y) : Submodule F V := (D'y y).dualAnnihilator

  have hP_rank : ∀ b, finrank F (P b) = h := by
    intro b
    change finrank F (Db b).dualAnnihilator = h
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (Db b)
    rw [hDb_rank b, hW_rank] at hsum
    omega
  have hR_rank : ∀ y, finrank F (R y) = h - 1 := by
    intro y
    change finrank F (D'y y).dualAnnihilator = h - 1
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (D'y y)
    rw [hD'y_rank y, hW_rank] at hsum
    omega
  have hP_sup : ∀ b b', b ≠ b' → P b ⊔ P b' = ⊤ := by
    intro b b' hne
    change (Db b).dualAnnihilator ⊔ (Db b').dualAnnihilator = ⊤
    rw [← Subspace.dualAnnihilator_inf_eq, hDb_disj b b' hne, Submodule.dualAnnihilator_bot]

  -- Key intersection characterization: for (b, y) ∈ M d, Db b ⊓ D'y y ⊆ F • constVec d w z
  let constVec (d : D) (w z : E) : HCW D B E :=
    (Pi.single d (w, fun _ => w), Pi.single d (z, fun _ => z))
  have hconst_add : ∀ d w1 z1 w2 z2,
      constVec d (w1 + w2) (z1 + z2) = constVec d w1 z1 + constVec d w2 z2 := by
    intro d w1 z1 w2 z2
    refine Prod.ext (funext fun d' => ?_) (funext fun d' => ?_)
    · by_cases hd' : d' = d
      · subst d'; simp only [constVec, Prod.fst_add, Pi.add_apply, Pi.single_eq_same]; rfl
      · simp [constVec, hd']
    · by_cases hd' : d' = d
      · subst d'; simp only [constVec, Prod.snd_add, Pi.add_apply, Pi.single_eq_same]; rfl
      · simp [constVec, hd']
  have hconst_smul : ∀ d (c : F) w z,
      constVec d (algebraMap F E c * w) (algebraMap F E c * z) = c • constVec d w z := by
    intro d c w z
    refine Prod.ext (funext fun d' => ?_) (funext fun d' => ?_)
    · by_cases hd' : d' = d
      · subst d'
        simp only [constVec, Prod.smul_fst, Pi.smul_apply, Pi.single_eq_same]
        refine Prod.ext (by simp [Algebra.smul_def]) (funext fun _ => by simp [Algebra.smul_def])
      · simp [constVec, hd']
    · by_cases hd' : d' = d
      · subst d'
        simp only [constVec, Prod.smul_snd, Pi.smul_apply, Pi.single_eq_same]
        refine Prod.ext (by simp [Algebra.smul_def]) (funext fun _ => by simp [Algebra.smul_def])
      · simp [constVec, hd']

  have hinter : ∀ d b y (hby : (b, y) ∈ M d),
      ∀ v ∈ Db b ⊓ D'y y,
        ∃ α : F, v = α • constVec d (linePair (e d ⟨(b, y), hby⟩)).1 (linePair (e d ⟨(b, y), hby⟩)).2 := by
    intro d b y hby ⟨x, z⟩ ⟨⟨x1, hx1⟩, ⟨⟨x2, c⟩, hx2⟩⟩
    have hx12 : x1 = x2 := (congrArg Prod.fst hx1).trans (congrArg Prod.fst hx2).symm
    subst hx12
    have hx_eq : x1 = x := congrArg Prod.fst hx1
    subst x1
    have hz1 : z = fun d' => (lam d' b * (x d').1, fun i => lam d' b * (x d').2 i) :=
      (congrArg Prod.snd hx1).symm
    have hz2 : z = fun d' => (blockData y d').1 (x d') + c • (blockData y d').2 :=
      (congrArg Prod.snd hx2).symm
    have hEq_all : ∀ d' : D,
        (blockData y d').1 (x d') + c • (blockData y d').2 =
          (lam d' b * (x d').1, fun i => lam d' b * (x d').2 i) :=
      fun d' => congrFun (hz2.symm.trans hz1) d'
    -- First analyze block d itself
    have hyd : ∃ b0, (b0, y) ∈ M d := ⟨b, hby⟩
    have hb_eq : hyd.choose = b := hleft d hyd.choose b y hyd.choose_spec hby
    let w : E := (linePair (e d ⟨(b, y), hby⟩)).1
    let z0 : E := (linePair (e d ⟨(b, y), hby⟩)).2
    have hw : w ≠ 0 := hline_fst_ne _
    have hlam_d : lam d b = z0 / w := hlam_match d b y hby
    have hlam_mul_w : lam d b * w = z0 := by rw [hlam_d, div_mul_cancel₀ _ hw]
    -- Extract coordinate equations at block d
    have hd_eq := hEq_all d
    simp only [blockData, dif_pos hyd] at hd_eq
    -- Let f be the chosen functional for hyd
    have hbd_eq : hyd.choose = b := hb_eq
    have hpair_eq : linePair (e d ⟨(hyd.choose, y), hyd.choose_spec⟩) = (w, z0) := by
      congr 1; congr 1; ext <;> simp [hbd_eq]
    have hw_eq : (linePair (e d ⟨(hyd.choose, y), hyd.choose_spec⟩)).1 = w := congrArg Prod.fst hpair_eq
    let f : E →ₗ[F] F := (exists_functional_eq_one (hline_fst_ne (e d ⟨(hyd.choose, y), hyd.choose_spec⟩))).choose
    have hfw : f w = 1 := by
      rw [← hw_eq]
      exact (exists_functional_eq_one (hline_fst_ne (e d ⟨(hyd.choose, y), hyd.choose_spec⟩))).choose_spec
    -- Coordinate b at block d gives: x_* - f(x_*) * w + c * w = 0
    have hcoord_b : (x d).1 - algebraMap F E (f (x d).1) * w + algebraMap F E c * w = 0 := by
      have h2 := congrFun (congrArg Prod.snd hd_eq) b
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply] at h2
      have hif : (if b = hyd.choose then (x d).1 - algebraMap F E (f (x d).1) * (linePair (e d ⟨(hyd.choose, y), hyd.choose_spec⟩)).1
          else (lam d hyd.choose - lam d b) * (x d).1) = (x d).1 - algebraMap F E (f (x d).1) * w := by
        rw [if_pos hbd_eq.symm, hw_eq]
      have hsing : Pi.single (M := fun _ : B => E) hyd.choose (linePair (e d ⟨(hyd.choose, y), hyd.choose_spec⟩)).1 b = w := by
        rw [hw_eq, hbd_eq, Pi.single_eq_same]
      rw [hif, hsing, Algebra.smul_def] at h2
      linear_combination h2
    -- Apply f to hcoord_b to get c = 0
    have hc0 : c = 0 := by
      have hf_eq := congrArg f hcoord_b
      rw [map_zero, map_add, map_sub] at hf_eq
      have hsm1 : f (algebraMap F E (f (x d).1) * w) = f (x d).1 := by
        rw [← Algebra.smul_def, map_smul, hfw, smul_eq_mul, mul_one]
      have hsm2 : f (algebraMap F E c * w) = c := by
        rw [← Algebra.smul_def, map_smul, hfw, smul_eq_mul, mul_one]
      rw [hsm1, hsm2, sub_self, zero_add] at hf_eq
      exact hf_eq
    subst hc0
    -- So (x d).1 = α • w where α = f (x d).1
    let α : F := f (x d).1
    have hxd1 : (x d).1 = algebraMap F E α * w := by
      simp only [map_zero, zero_mul, add_zero] at hcoord_b
      exact sub_eq_zero.mp hcoord_b
    -- For i ≠ b, coordinate i at block d gives (x d).2 i = (x d).1
    have hxd2_ne : ∀ i, i ≠ b → (x d).2 i = (x d).1 := by
      intro i hi
      have h2 := congrFun (congrArg Prod.snd hd_eq) i
      simp only [LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero] at h2
      have hne_ch : i ≠ hyd.choose := by rw [hbd_eq]; exact hi
      rw [if_neg hne_ch, hbd_eq] at h2
      have hdiff : (lam d b - lam d i) * ((x d).1 - (x d).2 i) = 0 := by linear_combination h2
      have hne_lam : lam d b - lam d i ≠ 0 := sub_ne_zero.mpr (fun heq => hi (hlam_inj d heq).symm)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne_lam)).symm
    -- Central coordinate at block d gives (x d).2 b = (x d).1
    have hxd2_b : (x d).2 b = (x d).1 := by
      have h1 := congrArg Prod.fst hd_eq
      simp only [LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero] at h1
      rw [hbd_eq] at h1
      have hsum0 : ∑ i : B, ((x d).2 i - (x d).1) = 0 := by linear_combination h1
      have hsingle : ∑ i : B, ((x d).2 i - (x d).1) = (x d).2 b - (x d).1 := by
        rw [Finset.sum_eq_single b]
        · intro i _ hi; rw [hxd2_ne i hi, sub_self]
        · intro hb'; exact absurd (Finset.mem_univ b) hb'
      rw [hsingle] at hsum0
      exact sub_eq_zero.mp hsum0
    have hxd2 : ∀ i, (x d).2 i = algebraMap F E α * w := by
      intro i
      by_cases hi : i = b
      · rw [hi, hxd2_b, hxd1]
      · rw [hxd2_ne i hi, hxd1]
    -- Now show x d' = 0 for all d' ≠ d
    have hxd'_zero : ∀ d', d' ≠ d → x d' = 0 := by
      intro d' hd'
      have hd'_eq := hEq_all d'
      simp only [zero_smul, add_zero] at hd'_eq
      simp only [blockData] at hd'_eq
      split_ifs at hd'_eq with hy'
      · -- y is matched to b' ≠ b at d'
        let b' := hy'.choose
        have hb'y : (b', y) ∈ M d' := hy'.choose_spec
        have hbb' : b' ≠ b := by
          intro heq
          rw [heq] at hb'y
          exact hd' (hdisj d' d (b, y) hb'y hby)
        -- Coordinate b gives (lam d' b' - lam d' b) * (x d').1 = 0 => (x d').1 = 0
        have hx1_0 : (x d').1 = 0 := by
          have h2 := congrFun (congrArg Prod.snd hd'_eq) b
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h2
          rw [if_neg hbb'.symm] at h2
          have hprod : (lam d' b' - lam d' b) * (x d').1 = 0 := by linear_combination h2
          have hne_lam : lam d' b' - lam d' b ≠ 0 := sub_ne_zero.mpr (fun heq => hbb' (hlam_inj d' heq))
          exact (mul_eq_zero.mp hprod).resolve_left hne_lam
        -- Other coordinates i ≠ b give (lam d' i - lam d' b) * (x d').2 i = 0 => (x d').2 i = 0
        have hx2_ne : ∀ i, i ≠ b → (x d').2 i = 0 := by
          intro i hi
          have h2 := congrFun (congrArg Prod.snd hd'_eq) i
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h2
          rw [hx1_0, map_zero, map_zero, zero_mul, sub_zero, mul_zero, ite_self, add_zero] at h2
          have hprod : (lam d' i - lam d' b) * (x d').2 i = 0 := by linear_combination h2
          have hne_lam : lam d' i - lam d' b ≠ 0 := sub_ne_zero.mpr (fun heq => hi (hlam_inj d' heq))
          exact (mul_eq_zero.mp hprod).resolve_left hne_lam
        -- Central coordinate gives (x d').2 b = 0
        have hx2_b : (x d').2 b = 0 := by
          have h1 := congrArg Prod.fst hd'_eq
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h1
          rw [hx1_0, mul_zero, zero_add] at h1
          have hsum0 : ∑ i : B, ((x d').2 i - 0) = 0 := by simpa using h1
          have hsingle : ∑ i : B, ((x d').2 i - 0) = (x d').2 b := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro i _ hi; simp [hx2_ne i hi]
            · intro hb'; exact absurd (Finset.mem_univ b) hb'
          rw [hsingle] at hsum0
          exact hsum0
        ext
        · exact hx1_0
        · rename_i i
          by_cases hi : i = b
          · rw [hi, hx2_b]; rfl
          · rw [hx2_ne i hi]; rfl
      · -- Unmatched block: lamRes ≠ lam d' b forces x d' = 0 directly
        have hne_lam : lamRes - lam d' b ≠ 0 := sub_ne_zero.mpr (hlam_ne_res d' b).symm
        ext
        · have h1 := congrArg Prod.fst hd'_eq
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h1
          have : (lamRes - lam d' b) * (x d').1 = 0 := by linear_combination h1
          exact (mul_eq_zero.mp this).resolve_left hne_lam
        · rename_i i
          have h2 := congrFun (congrArg Prod.snd hd'_eq) i
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h2
          have : (lamRes - lam d' b) * (x d').2 i = 0 := by linear_combination h2
          exact (mul_eq_zero.mp this).resolve_left hne_lam
    -- Assemble (x, z) = α • constVec d w z0
    refine ⟨α, ?_⟩
    rw [hz1, ← hconst_smul]
    refine Prod.ext (funext fun d' => ?_) (funext fun d' => ?_)
    · by_cases hd' : d' = d
      · subst d'
        simp only [constVec, Pi.single_eq_same]
        exact Prod.ext hxd1 (funext hxd2)
      · simp [constVec, hd', hxd'_zero d' hd']
    · by_cases hd' : d' = d
      · subst d'
        simp only [constVec, Pi.single_eq_same]
        refine Prod.ext ?_ (funext fun i => ?_)
        · dsimp only; rw [hxd1]
          calc lam d b * (algebraMap F E α * w) = algebraMap F E α * (lam d b * w) := by ring
            _ = algebraMap F E α * z0 := by rw [hlam_mul_w]
        · dsimp only; rw [hxd2 i]
          calc lam d b * (algebraMap F E α * w) = algebraMap F E α * (lam d b * w) := by ring
            _ = algebraMap F E α * z0 := by rw [hlam_mul_w]
      · simp only [constVec, Pi.single_eq_of_ne hd', hxd'_zero d' hd']
        refine Prod.ext (by simp) (funext fun _ => by simp)

  -- Finally prove the covering property for every d : D and ϕ : V
  have hcover : ∀ d : D, ∀ ϕ : V, ∃ p ∈ M d, ϕ ∈ P p.1 ⊔ R p.2 := by
    intro d ϕ
    -- Consider the F-linear map L : F × F →ₗ[F] HCW D B E sending (u, v) ↦ constVec d (u + θ * v) v
    let planeMap : (F × F) →ₗ[F] HCW D B E :=
      { toFun := fun uv => constVec d (algebraMap F E uv.1 + θ * algebraMap F E uv.2) (algebraMap F E uv.2)
        map_add' := fun a b => by
          rw [← hconst_add]
          congr 1
          · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
          · simp only [Prod.snd_add, map_add]
        map_smul' := fun c a => by
          rw [RingHom.id_apply, ← hconst_smul]
          congr 1
          · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]; ring
          · simp only [Prod.smul_snd, smul_eq_mul, map_mul] }
    -- ϕ ∘ planeMap : F × F →ₗ[F] F has nontrivial kernel since finrank(F × F) = 2 > 1 = finrank F
    let ψ : (F × F) →ₗ[F] F := ϕ.comp planeMap
    have hker_ne : LinearMap.ker ψ ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective ψ := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_prod, Module.finrank_self] at hle
      omega
    obtain ⟨uv, huv_ker, huv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hψ0 : ϕ (planeMap uv) = 0 := huv_ker
    -- Express planeMap uv as a nonzero scalar multiple of constVec d (linePair o).1 (linePair o).2
    have ho_ex : ∃ o : Option F, ϕ (constVec d (linePair o).1 (linePair o).2) = 0 := by
      by_cases hv0 : uv.2 = 0
      · have hu0 : uv.1 ≠ 0 := fun hu => huv_ne (Prod.ext hu hv0)
        refine ⟨none, ?_⟩
        have hpm : planeMap uv = uv.1 • constVec d (linePair none).1 (linePair none).2 := by
          rw [← hconst_smul]
          simp [planeMap, linePair, hv0]
        rw [hpm, map_smul, smul_eq_mul] at hψ0
        exact (mul_eq_zero.mp hψ0).resolve_left hu0
      · refine ⟨some (uv.1 * uv.2⁻¹), ?_⟩
        have hpm : planeMap uv = uv.2 • constVec d (linePair (some (uv.1 * uv.2⁻¹))).1 (linePair (some (uv.1 * uv.2⁻¹))).2 := by
          rw [← hconst_smul]
          dsimp only [planeMap, LinearMap.coe_mk, AddHom.coe_mk, linePair]
          rw [map_mul, map_inv₀, mul_one]
          congr 1
          have hinv : algebraMap F E uv.2 ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hv0
          calc algebraMap F E uv.1 + θ * algebraMap F E uv.2
              = algebraMap F E uv.2 * θ + algebraMap F E uv.1 * (algebraMap F E uv.2 * (algebraMap F E uv.2)⁻¹) := by
                  rw [mul_inv_cancel₀ hinv, mul_one]; ring
            _ = algebraMap F E uv.2 * (θ + algebraMap F E uv.1 * (algebraMap F E uv.2)⁻¹) := by ring
        rw [hpm, map_smul, smul_eq_mul] at hψ0
        exact (mul_eq_zero.mp hψ0).resolve_left hv0
    obtain ⟨o, ho0⟩ := ho_ex
    let p := (e d).symm o
    refine ⟨p.1, p.2, ?_⟩
    change ϕ ∈ (Db p.1.1).dualAnnihilator ⊔ (D'y p.1.2).dualAnnihilator
    rw [← Subspace.dualAnnihilator_inf_eq, Submodule.mem_dualAnnihilator]
    intro v hv
    obtain ⟨α, rfl⟩ := hinter d p.1.1 p.1.2 p.2 v hv
    have hep : e d ⟨(p.1.1, p.1.2), p.2⟩ = o := (e d).apply_symm_apply o
    rw [hep, map_smul, ho0, smul_zero]

  exact ⟨V, inferInstance, inferInstance, inferInstance, h, P, R, hh_pos, hV_rank, hP_rank, hR_rank, hP_sup, hcover⟩

end SparseRulers.HyperplaneCover

end



/-!
# Section 3: Carry-Synchronized Difference Bases, Coordinate Folding, and Patching

This module formalizes:
1. Ruzsa's cyclic difference basis in `ZMod (u * (u - 1))` of size `≤ u + 4 * √u + 4`.
2. The 3-translation averaging lemma producing ≥ `b / 24` carry-free consecutive residues.
3. Lemma 3: arbitrarily large periods `v` and `P ⊆ [v]` with `|P| ≤ (1 + η) √v` admitting
   common carries for all but at most `η * v` residues `r < v`.
4. Folding any finite product of cyclic coordinates (`h ≥ 2`) into an integer interval `[n']`.
5. Patching exceptional bands with a single Erdős–Gál common block to obtain a complete
   restricted sparse ruler `A ⊆ {0, ..., N}` satisfying inequality (6).
-/

noncomputable section

open scoped BigOperators

namespace SparseRulers.CarryFolding

/-- A finite subset `A ⊆ {0, ..., N}` is a complete restricted sparse ruler of span `N`
if every distance `1 ≤ d ≤ N` is represented as `a' - a` with `a, a' ∈ A`. -/
def IsCompleteRestrictedRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a ≤ N) ∧ ∀ d : ℕ, 1 ≤ d → d ≤ N → ∃ a ∈ A, a + d ∈ A

/-- Target `(d, g) ∈ [n] × G` is measured by `S ⊆ [n] × G` if it is an ordered difference
`(x.1 - y.1, x.2 - y.2)` in `ℤ × G` of two marks `x, y ∈ S`. -/
def IsMeasured {G : Type*} [AddCommGroup G] (S : Finset (ℕ × G)) (d : ℕ) (g : G) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, y.1 + d = x.1 ∧ x.2 - y.2 = g

/-- Step 1: Axis difference basis in `ZMod h` of size `≤ 2 * (Nat.sqrt h + 1)`. -/
lemma exists_axis_diff_basis (h : ℕ) (hh : 1 ≤ h) :
    ∃ A : Finset (ZMod h), A.card ≤ 2 * (Nat.sqrt h + 1) ∧
      ∀ z : ZMod h, ∃ x ∈ A, ∃ y ∈ A, x - y = z := by
  classical
  let s := Nat.sqrt h + 1
  have hs_pos : 0 < s := Nat.succ_pos _
  have hs2 : h < s * s := Nat.lt_succ_sqrt h
  let A1 : Finset (ZMod h) := (Finset.range s).image (fun r : ℕ => - (r : ZMod h))
  let A2 : Finset (ZMod h) := (Finset.range s).image (fun q : ℕ => ((q * s : ℕ) : ZMod h))
  refine ⟨A1 ∪ A2, ?_, ?_⟩
  · calc (A1 ∪ A2).card ≤ A1.card + A2.card := Finset.card_union_le _ _
      _ ≤ s + s := Nat.add_le_add
          (Finset.card_image_le.trans (by rw [Finset.card_range]))
          (Finset.card_image_le.trans (by rw [Finset.card_range]))
      _ = 2 * s := by omega
  · intro z
    haveI : NeZero h := ⟨by omega⟩
    let n := z.val
    have hn : n < h := ZMod.val_lt z
    let q := n / s
    let r := n % s
    have hr : r < s := Nat.mod_lt n hs_pos
    have hq : q < s := by
      have : q * s ≤ n := Nat.div_mul_le_self n s
      nlinarith
    refine ⟨((q * s : ℕ) : ZMod h), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hq)),
            -(r : ZMod h), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr)), ?_⟩
    rw [sub_neg_eq_add, ← Nat.cast_add, Nat.div_add_mod' n s]
    exact ZMod.natCast_zmod_val z

/-- Step 2: Ruzsa's cyclic difference basis in `ZMod (u * (u - 1))` for any prime `u ≥ 3`. -/
lemma exists_ruzsa_cyclic_basis (u : ℕ) (hu : u.Prime) (hu3 : 3 ≤ u) :
    ∃ S : Finset (ZMod (u * (u - 1))),
      S.card ≤ u + 4 * (Nat.sqrt u + 1) ∧
      ∀ z : ZMod (u * (u - 1)), ∃ x ∈ S, ∃ y ∈ S, x - y = z := by
  classical
  haveI : Fact u.Prime := ⟨hu⟩
  have hu1_pos : 1 ≤ u - 1 := by omega
  have hcop : Nat.Coprime (u - 1) u := by
    have : Nat.Coprime u (u - 1) := by
      have h1 : u - 1 + 1 = u := Nat.sub_add_cancel (by omega)
      rw [← h1]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    exact this.symm
  have hmul_comm : (u - 1) * u = u * (u - 1) := Nat.mul_comm _ _
  let e0 : ZMod ((u - 1) * u) ≃+* ZMod (u - 1) × ZMod u := ZMod.chineseRemainder hcop
  let e : ZMod (u * (u - 1)) ≃+* ZMod (u - 1) × ZMod u :=
    (ZMod.ringEquivCongr hmul_comm.symm).trans e0
  -- Primitive root g in (ZMod u)ˣ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod u)ˣ)
  have hord : orderOf g = u - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  -- Ruzsa set: {(i, g^i) : 0 ≤ i < u - 1}
  let S_main : Finset (ZMod (u * (u - 1))) :=
    (Finset.range (u - 1)).image (fun i : ℕ => e.symm ((i : ZMod (u - 1)), ((g ^ i : (ZMod u)ˣ) : ZMod u)))
  -- Axis completions
  obtain ⟨Ax1, hAx1_card, hAx1_cov⟩ := exists_axis_diff_basis (u - 1) hu1_pos
  obtain ⟨Ax2, hAx2_card, hAx2_cov⟩ := exists_axis_diff_basis u (by omega)
  let S1 : Finset (ZMod (u * (u - 1))) := Ax1.image (fun a => e.symm (a, 0))
  let S2 : Finset (ZMod (u * (u - 1))) := Ax2.image (fun t => e.symm (0, t))
  refine ⟨S_main ∪ (S1 ∪ S2), ?_, ?_⟩
  · have hsqrt : Nat.sqrt (u - 1) ≤ Nat.sqrt u := Nat.sqrt_le_sqrt (Nat.sub_le u 1)
    calc (S_main ∪ (S1 ∪ S2)).card
        ≤ S_main.card + (S1.card + S2.card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ (u - 1) + (Ax1.card + Ax2.card) :=
          Nat.add_le_add (Finset.card_image_le.trans (by rw [Finset.card_range]))
            (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      _ ≤ u + 4 * (Nat.sqrt u + 1) := by omega
  · intro z
    rcases hze0 : e z with ⟨a, t⟩
    have hze : z = e.symm (a, t) := by
      rw [← hze0, RingEquiv.symm_apply_apply]
    by_cases ha : a = 0
    · -- On vertical axis {0} × ZMod u
      obtain ⟨t1, ht1, t2, ht2, hdiff⟩ := hAx2_cov t
      refine ⟨e.symm (0, t1), Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht1)),
              e.symm (0, t2), Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht2)), ?_⟩
      rw [← map_sub, hze, ha]
      congr 1; ext <;> simp [hdiff]
    · by_cases ht : t = 0
      · -- On horizontal axis ZMod (u - 1) × {0}
        obtain ⟨a1, ha1, a2, ha2, hdiff⟩ := hAx1_cov a
        refine ⟨e.symm (a1, 0), Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha1)),
                e.symm (a2, 0), Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha2)), ?_⟩
        rw [← map_sub, hze, ht]
        congr 1; ext <;> simp [hdiff]
      · -- Both a ≠ 0 and t ≠ 0: solve g^j (g^a - 1) = t
        haveI : NeZero (u - 1) := ⟨by omega⟩
        let av := a.val
        have hav_lt : av < u - 1 := ZMod.val_lt a
        have hav_pos : 0 < av := by
          by_contra h0
          have hav0 : a.val = 0 := by omega
          apply ha
          rw [← ZMod.natCast_zmod_val a, hav0, Nat.cast_zero]
        have hga_ne1 : (g ^ av : (ZMod u)ˣ) ≠ 1 := by
          intro h1
          have hdvd : orderOf g ∣ av := orderOf_dvd_of_pow_eq_one h1
          rw [hord] at hdvd
          have hle : u - 1 ≤ av := Nat.le_of_dvd hav_pos hdvd
          omega
        have hsub_ne0 : ((g ^ av : (ZMod u)ˣ) : ZMod u) - 1 ≠ 0 := by
          intro h0
          apply hga_ne1
          ext
          exact sub_eq_zero.mp h0
        let rhs : ZMod u := t / (((g ^ av : (ZMod u)ˣ) : ZMod u) - 1)
        have hrhs_ne0 : rhs ≠ 0 := div_ne_zero ht hsub_ne0
        let rhsU : (ZMod u)ˣ := Units.mk0 rhs hrhs_ne0
        obtain ⟨k, hk⟩ := hg rhsU
        -- Convert integer power g^k to natural power g^j with 0 ≤ j < u - 1
        let j : ℕ := (k % (u - 1 : ℤ)).toNat
        have hj_lt : j < u - 1 := by
          have hpos : (0 : ℤ) < (u - 1 : ℤ) := by omega
          have hm1 : 0 ≤ k % (u - 1 : ℤ) := Int.emod_nonneg k hpos.ne'
          have hm2 : k % (u - 1 : ℤ) < (u - 1 : ℤ) := Int.emod_lt_of_pos k hpos
          omega
        have hgj : g ^ j = rhsU := by
          rw [← hk]
          have hpos : (0 : ℤ) < (u - 1 : ℤ) := by omega
          have hmod : (j : ℤ) = k % (u - 1 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
          have hcast_ord : (orderOf g : ℤ) = (u - 1 : ℤ) := by rw [hord]; omega
          rw [← zpow_natCast, hmod, ← hcast_ord, zpow_mod_orderOf]
        -- Put i = (j + av) % (u - 1)
        let i : ℕ := (j + av) % (u - 1)
        have hi_lt : i < u - 1 := Nat.mod_lt _ (by omega)
        refine ⟨e.symm ((i : ZMod (u - 1)), ((g ^ i : (ZMod u)ˣ) : ZMod u)),
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, rfl⟩),
                e.symm ((j : ZMod (u - 1)), ((g ^ j : (ZMod u)ˣ) : ZMod u)),
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩), ?_⟩
        rw [← map_sub, hze]
        congr 1
        ext
        · dsimp only [Prod.fst_sub]
          have hi_mod : (i : ZMod (u - 1)) = ((j + av : ℕ) : ZMod (u - 1)) := by
            simp [i, ZMod.natCast_mod]
          rw [hi_mod, Nat.cast_add, add_sub_cancel_left, ZMod.natCast_zmod_val]
        · dsimp only [Prod.snd_sub]
          have hgi : g ^ i = g ^ (j + av) := by
            have : i = (j + av) % orderOf g := by rw [hord]
            rw [this, pow_mod_orderOf]
          rw [hgi, pow_add, Units.val_mul, hgj]
          have hval : (rhsU : ZMod u) = rhs := rfl
          rw [hval]
          have : rhs * ((g ^ av : (ZMod u)ˣ) : ZMod u) - rhs = rhs * (((g ^ av : (ZMod u)ˣ) : ZMod u) - 1) := by ring
          rw [this]
          exact div_mul_cancel₀ t hsub_ne0

/-- Step 3: Three-translation averaging gives `b ≤ 24 * G.card` carry-free consecutive residues in `[0, b)`. -/
lemma exists_good_translate (b : ℕ) (hb : 24 ≤ b)
    (S : Finset ℕ) (hS_sub : ∀ x ∈ S, x < b)
    (hS_cov : ∀ r : ℕ, r < b → ∃ x ∈ S, ∃ y ∈ S, (x + b - y) % b = r) :
    ∃ (T : Finset ℕ) (G : Finset ℕ),
      T.card = S.card ∧
      (∀ x ∈ T, x < b) ∧
      (∀ r < b, ∃ x ∈ T, ∃ y ∈ T, (x + b - y) % b = r) ∧
      (∀ r ∈ G, r < b) ∧
      b ≤ 24 * G.card ∧
      (∀ r ∈ G, (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = r) ∧
                (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = (r : ℤ) + 1)) := by
  classical
  let k0 := b / 4
  have hk0_pos : 2 ≤ k0 := by omega
  have h3k0 : 3 * k0 ≤ b := by omega
  -- Helper: translated set T_t = {(x + t) % b | x ∈ S}
  let shift (t x : ℕ) : ℕ := (x + t) % b
  have hshift_inj : ∀ t, Set.InjOn (shift t) (S : Set ℕ) := by
    intro t x hx y hy hEq
    have hx' := hS_sub x hx
    have hy' := hS_sub y hy
    have h1 : ((x + t : ℕ) : ZMod b) = ((y + t : ℕ) : ZMod b) := by
      have := congrArg (fun n : ℕ => (n : ZMod b)) hEq
      simpa [shift, ZMod.natCast_mod] using this
    rw [Nat.cast_add, Nat.cast_add] at h1
    have h2 : (x : ZMod b) = (y : ZMod b) := add_right_cancel h1
    haveI : NeZero b := ⟨by omega⟩
    have := congrArg ZMod.val h2
    rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at this
  -- Key property of shift: if (x + b - y) % b = r < k0 and shift t y < b - k0,
  -- then (shift t x : ℤ) - shift t y = r (no wrap!)
  have hnowrap : ∀ (t x y r : ℕ), x < b → y < b → r < k0 →
      (x + b - y) % b = r → shift t y < b - k0 →
      (shift t x : ℤ) - (shift t y : ℤ) = (r : ℤ) := by
    intro t x y r hx hy hr hmod hsy
    have hsy_lt : shift t y + r < b := by omega
    have hcong : ((shift t x : ℕ) : ZMod b) = ((shift t y + r : ℕ) : ZMod b) := by
      have hxy : ((x + b - y : ℕ) : ZMod b) = (r : ZMod b) := by
        rw [← hmod, ZMod.natCast_mod]
      have hxy' : (x : ZMod b) - (y : ZMod b) = (r : ZMod b) := by
        have hle : y ≤ x + b := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero] at hxy
        exact hxy
      simp only [shift, ZMod.natCast_mod, Nat.cast_add]
      linear_combination hxy'
    haveI : NeZero b := ⟨by omega⟩
    have hval := congrArg ZMod.val hcong
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hsy_lt] at hval
    dsimp only [shift] at *
    omega
  -- Among t ∈ {0, k0, 2*k0}, at most one puts shift t y ≥ b - k0!
  have hatmost1 : ∀ (y : ℕ), y < b →
      ∀ t1 t2 : Fin 3, shift (t1.1 * k0) y ≥ b - k0 → shift (t2.1 * k0) y ≥ b - k0 → t1 = t2 := by
    intro y hy t1 t2 h1 h2
    by_contra hne
    -- Circular distance between (t1*k0) and (t2*k0) mod b is at least k0 and at most b - k0
    have hcase : (t1.1 = 0 ∧ t2.1 = 1) ∨ (t1.1 = 0 ∧ t2.1 = 2) ∨ (t1.1 = 1 ∧ t2.1 = 2) ∨
                 (t2.1 = 0 ∧ t1.1 = 1) ∨ (t2.1 = 0 ∧ t1.1 = 2) ∨ (t2.1 = 1 ∧ t1.1 = 2) := by
      have := t1.2; have := t2.2; have : t1.1 ≠ t2.1 := fun h => hne (Fin.ext h); omega
    have hpair : ∀ (a c : ℕ), a < c → c ≤ 2 → shift (a * k0) y ≥ b - k0 → shift (c * k0) y ≥ b - k0 → False := by
      intro a c hac hc ha_ge hc_ge
      -- shift (a*k0) y ∈ [b - k0, b), adding (c - a)*k0 ∈ {k0, 2*k0} wraps into [0, 2*k0) < b - k0!
      have hd1 : k0 ≤ (c - a) * k0 := by
        have : 1 ≤ c - a := by omega
        nlinarith
      have hd2 : (c - a) * k0 ≤ 2 * k0 := by
        have : c - a ≤ 2 := by omega
        nlinarith
      have hsum : shift (c * k0) y = (shift (a * k0) y + (c - a) * k0) % b := by
        simp only [shift]
        rw [Nat.mod_add_mod]
        congr 1
        have : c * k0 = a * k0 + (c - a) * k0 := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hac)]
        omega
      have hge_b : b ≤ shift (a * k0) y + (c - a) * k0 := by omega
      have hlt_2b : shift (a * k0) y + (c - a) * k0 < 2 * b := by
        have hlt_a : shift (a * k0) y < b := Nat.mod_lt (y + a * k0) (by omega)
        omega
      have hmod_eq : (shift (a * k0) y + (c - a) * k0) % b = shift (a * k0) y + (c - a) * k0 - b := by
        have h1 := Nat.mod_eq_sub_mod hge_b
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hsum, hmod_eq] at hc_ge
      have hlt_a : shift (a * k0) y < b := Nat.mod_lt (y + a * k0) (by omega)
      omega
    rcases hcase with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact hpair 0 1 (by omega) (by omega) (h1' ▸ h1) (h2' ▸ h2)
    · exact hpair 0 2 (by omega) (by omega) (h1' ▸ h1) (h2' ▸ h2)
    · exact hpair 1 2 (by omega) (by omega) (h1' ▸ h1) (h2' ▸ h2)
    · exact hpair 0 1 (by omega) (by omega) (h1' ▸ h2) (h2' ▸ h1)
    · exact hpair 0 2 (by omega) (by omega) (h1' ▸ h2) (h2' ▸ h1)
    · exact hpair 1 2 (by omega) (by omega) (h1' ▸ h2) (h2' ▸ h1)
  -- For each r < k0 - 1 (note r + 1 < k0!), at least one t ∈ Fin 3 works for BOTH r and r + 1!
  let goodFor (t : Fin 3) : Finset ℕ :=
    (Finset.range (k0 - 1)).filter fun r =>
      let T := S.image (shift (t.1 * k0))
      (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = r) ∧ (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = (r : ℤ) + 1)
  have hcover_r : ∀ r ∈ Finset.range (k0 - 1), ∃ t : Fin 3, r ∈ goodFor t := by
    intro r hr
    have hr_lt : r < k0 - 1 := Finset.mem_range.mp hr
    obtain ⟨x0, hx0, y0, hy0, hmod0⟩ := hS_cov r (by omega)
    obtain ⟨x1, hx1, y1, hy1, hmod1⟩ := hS_cov (r + 1) (by omega)
    -- At most 1 of Fin 3 is bad for y0, at most 1 is bad for y1, so at least 1 is good for both!
    let bad0 := (Finset.univ : Finset (Fin 3)).filter (fun t => shift (t.1 * k0) y0 ≥ b - k0)
    let bad1 := (Finset.univ : Finset (Fin 3)).filter (fun t => shift (t.1 * k0) y1 ≥ b - k0)
    have hbad0 : bad0.card ≤ 1 := Finset.card_le_one.mpr fun t1 ht1 t2 ht2 =>
      hatmost1 y0 (hS_sub y0 hy0) t1 t2 (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht2).2
    have hbad1 : bad1.card ≤ 1 := Finset.card_le_one.mpr fun t1 ht1 t2 ht2 =>
      hatmost1 y1 (hS_sub y1 hy1) t1 t2 (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht2).2
    have hlt : (bad0 ∪ bad1).card < (Finset.univ : Finset (Fin 3)).card := by
      have hu := Finset.card_union_le bad0 bad1
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t, _, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have ht0 : shift (t.1 * k0) y0 < b - k0 := by
      by_contra hge; push Not at hge
      exact ht_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hge⟩))
    have ht1 : shift (t.1 * k0) y1 < b - k0 := by
      by_contra hge; push Not at hge
      exact ht_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hge⟩))
    refine ⟨t, Finset.mem_filter.mpr ⟨hr, ?_, ?_⟩⟩
    · exact ⟨shift (t.1 * k0) x0, Finset.mem_image_of_mem _ hx0,
             shift (t.1 * k0) y0, Finset.mem_image_of_mem _ hy0,
             hnowrap _ x0 y0 r (hS_sub x0 hx0) (hS_sub y0 hy0) (by omega) hmod0 ht0⟩
    · have h1 := hnowrap (t.1 * k0) x1 y1 (r + 1) (hS_sub x1 hx1) (hS_sub y1 hy1) (by omega) hmod1 ht1
      exact ⟨shift (t.1 * k0) x1, Finset.mem_image_of_mem _ hx1,
             shift (t.1 * k0) y1, Finset.mem_image_of_mem _ hy1, by simpa using h1⟩
  -- Pigeonhole over t ∈ Fin 3
  have hsum_ge : k0 - 1 ≤ ∑ t : Fin 3, (goodFor t).card := by
    have hsub : Finset.range (k0 - 1) ⊆ Finset.univ.biUnion goodFor := by
      intro r hr
      obtain ⟨t, ht⟩ := hcover_r r hr
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ht⟩
    calc k0 - 1 = (Finset.range (k0 - 1)).card := (Finset.card_range _).symm
      _ ≤ (Finset.univ.biUnion goodFor).card := Finset.card_le_card hsub
      _ ≤ ∑ t : Fin 3, (goodFor t).card := Finset.card_biUnion_le
  have hex_t : ∃ t : Fin 3, b ≤ 24 * (goodFor t).card := by
    by_contra hall
    push Not at hall
    have hlt : 24 * ∑ t : Fin 3, (goodFor t).card < 3 * b := by
      have h1 : ∑ t : Fin 3, 24 * (goodFor t).card < ∑ _t : Fin 3, b :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hall t)
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      exact h1
    omega
  obtain ⟨t, ht_card⟩ := hex_t
  let T := S.image (shift (t.1 * k0))
  refine ⟨T, goodFor t, Finset.card_image_of_injOn (hshift_inj _), ?_, ?_, ?_, ht_card, ?_⟩
  · intro x hx
    obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mod_lt _ (by omega)
  · intro r hr
    obtain ⟨x0, hx0, y0, hy0, hmod⟩ := hS_cov r hr
    refine ⟨shift (t.1 * k0) x0, Finset.mem_image_of_mem _ hx0,
            shift (t.1 * k0) y0, Finset.mem_image_of_mem _ hy0, ?_⟩
    haveI : NeZero b := ⟨by omega⟩
    have hcong : (((shift (t.1 * k0) x0 + b - shift (t.1 * k0) y0) % b : ℕ) : ZMod b) = (r : ZMod b) := by
      rw [ZMod.natCast_mod]
      have hle : shift (t.1 * k0) y0 ≤ shift (t.1 * k0) x0 + b := by
        have hlt_y0 : shift (t.1 * k0) y0 < b := Nat.mod_lt (y0 + t.1 * k0) (by omega)
        omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
      simp only [shift, ZMod.natCast_mod, Nat.cast_add]
      have hxy : ((x0 + b - y0 : ℕ) : ZMod b) = (r : ZMod b) := by
        rw [← hmod, ZMod.natCast_mod]
      have hle0 : y0 ≤ x0 + b := by have := hS_sub y0 hy0; omega
      rw [Nat.cast_sub hle0, Nat.cast_add, ZMod.natCast_self, add_zero] at hxy
      linear_combination hxy
    have hval := congrArg ZMod.val hcong
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hr] at hval
  · intro r hr
    have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    omega
  · intro r hr
    exact (Finset.mem_filter.mp hr).2

end SparseRulers.CarryFolding

end



/-!
# Lemma 3 (Carry-Synchronized Basis), Coordinate Folding, and Exceptional-Distance Patching

Builds on `SparseRulers.CarryFolding` to prove:
1. `lemma3_carry_basis`: arbitrarily large period `v` and `P ⊆ [v]` with `|P| ≤ (1 + η) √v`
   and carry-synchronized coverage outside at most `η v` residues.
2. `fold_cyclic_coord`: folding a single cyclic factor `ZMod h` (`h ≥ 2`).
3. `fold_fin_cyclic`: folding any finite product `∀ i : Fin m, ZMod (hs i)` (`∀ i, 2 ≤ hs i`).
4. `patch_exceptional_distances`: Erdős–Gál common-block patching to a complete restricted
   sparse ruler of arbitrarily large span `N > L` obeying inequality (6).
-/

noncomputable section

open scoped BigOperators
open SparseRulers.CarryFolding

namespace SparseRulers.FoldingAndPatching

/-- Base-`b` word evaluation: `evalWord b a d = ∑ i : Fin a, d i * b ^ i.1`. -/
def evalWord (b a : ℕ) (d : Fin a → ℕ) : ℕ :=
  ∑ i : Fin a, d i * b ^ i.1

lemma evalWord_lt (b a : ℕ) (hb : 1 ≤ b) (d : Fin a → ℕ) (hd : ∀ i, d i < b) :
    evalWord b a d < b ^ a := by
  induction a with
  | zero => simp [evalWord]
  | succ a ih =>
    unfold evalWord
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin a, d i.castSucc * b ^ i.1 < b ^ a :=
      ih (fun i => d i.castSucc) (fun i => hd i.castSucc)
    have hlast : d (Fin.last a) ≤ b - 1 := Nat.le_sub_one_of_lt (hd (Fin.last a))
    have hpow : b ^ (a + 1) = (b - 1) * b ^ a + b ^ a := by
      calc b ^ (a + 1) = b * b ^ a := by rw [pow_succ, mul_comm]
        _ = ((b - 1) + 1) * b ^ a := by rw [Nat.sub_add_cancel hb]
        _ = (b - 1) * b ^ a + b ^ a := by ring
    have hmul : d (Fin.last a) * b ^ a ≤ (b - 1) * b ^ a := Nat.mul_le_mul_right _ hlast
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

lemma evalWord_inj (b a : ℕ) (hb : 1 ≤ b) :
    Set.InjOn (evalWord b a) {d : Fin a → ℕ | ∀ i, d i < b} := by
  induction a with
  | zero =>
    intro d1 _ d2 _ _
    funext i; exact Fin.elim0 i
  | succ a ih =>
    intro d1 hd1 d2 hd2 hEq
    unfold evalWord at hEq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hEq
    simp only [Fin.val_castSucc, Fin.val_last] at hEq
    have h1 : ∑ i : Fin a, d1 i.castSucc * b ^ i.1 < b ^ a :=
      evalWord_lt b a hb (fun i => d1 i.castSucc) (fun i => hd1 i.castSucc)
    have h2 : ∑ i : Fin a, d2 i.castSucc * b ^ i.1 < b ^ a :=
      evalWord_lt b a hb (fun i => d2 i.castSucc) (fun i => hd2 i.castSucc)
    have hba_pos : 0 < b ^ a := pow_pos (by omega) a
    have hq : d1 (Fin.last a) = d2 (Fin.last a) := by
      have hdiv := congrArg (· / b ^ a) hEq
      rw [Nat.add_mul_div_right _ _ hba_pos, Nat.add_mul_div_right _ _ hba_pos,
          Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add, zero_add] at hdiv
      exact hdiv
    have hrem : ∑ i : Fin a, d1 i.castSucc * b ^ i.1 = ∑ i : Fin a, d2 i.castSucc * b ^ i.1 := by
      rw [hq] at hEq; omega
    have hprev := ih (fun i => hd1 i.castSucc) (fun i => hd2 i.castSucc) hrem
    funext i
    refine Fin.lastCases hq (fun j => congrFun hprev j) i

/-- Base-`b` digit decomposition of `r < b^a`. -/
def digitsOf (b a r : ℕ) : Fin a → ℕ := fun i => (r / b ^ i.1) % b

lemma digitsOf_lt (b a r : ℕ) (hb : 0 < b) (i : Fin a) : digitsOf b a r i < b :=
  Nat.mod_lt _ hb

lemma evalWord_digitsOf (b a r : ℕ) (hb : 1 ≤ b) (hr : r < b ^ a) :
    evalWord b a (digitsOf b a r) = r := by
  induction a generalizing r with
  | zero =>
    simp only [pow_zero] at hr
    simp [evalWord]; omega
  | succ a ih =>
    unfold evalWord
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, digitsOf]
    have hba_pos : 0 < b ^ a := pow_pos (by omega) a
    have hmod_lt : r % b ^ a < b ^ a := Nat.mod_lt r hba_pos
    have hq_lt : r / b ^ a < b := by
      rw [Nat.div_lt_iff_lt_mul hba_pos, mul_comm, ← pow_succ]
      exact hr
    have hlast : (r / b ^ a) % b = r / b ^ a := Nat.mod_eq_of_lt hq_lt
    have hlow : ∑ i : Fin a, (r / b ^ i.1) % b * b ^ i.1 = r % b ^ a := by
      have hcongr : ∑ i : Fin a, (r / b ^ i.1) % b * b ^ i.1 =
          ∑ i : Fin a, ((r % b ^ a) / b ^ i.1) % b * b ^ i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have hba : b ^ a = b ^ i.1 * b ^ (a - i.1) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt i.2)]
        have h1 : r = (r / b ^ a) * b ^ a + r % b ^ a := (Nat.div_add_mod' r (b ^ a)).symm
        have hdiv : r / b ^ i.1 = (r / b ^ a) * b ^ (a - i.1) + (r % b ^ a) / b ^ i.1 := by
          have h1' : r = b ^ i.1 * ((r / b ^ a) * b ^ (a - i.1)) + r % b ^ a := by
            calc r = (r / b ^ a) * (b ^ i.1 * b ^ (a - i.1)) + r % b ^ a := by rw [← hba]; exact h1
              _ = b ^ i.1 * ((r / b ^ a) * b ^ (a - i.1)) + r % b ^ a := by ring
          conv_lhs => rw [h1']
          rw [Nat.mul_add_div (pow_pos (by omega) i.1)]
        rw [hdiv]
        have hbdvd : b ∣ b ^ (a - i.1) := dvd_pow_self b (by have := i.2; omega)
        obtain ⟨c, hc⟩ := hbdvd
        rw [hc, ← mul_assoc, mul_comm _ b, mul_assoc, Nat.mul_add_mod]
      rw [hcongr]
      exact ih (r % b ^ a) hmod_lt
    rw [hlow, hlast, Nat.mod_add_div' r (b ^ a)]

/-- Single-digit carry step: given digit `d < b` and incoming carry `c ∈ {0, 1}`,
returns `(c_next, x, y)` with `x, y ∈ T` and `(x : ℤ) - y = d + c - b * c_next`,
choosing `c_next = 0` whenever `d ∈ G` (independent of `c`!). -/
lemma digit_carry_step (b : ℕ) (hb : 8 ≤ b) (T G : Finset ℕ)
    (hT_sub : ∀ x ∈ T, x < b)
    (hT_cov : ∀ r < b, ∃ x ∈ T, ∃ y ∈ T, (x + b - y) % b = r)
    (hG_good : ∀ r ∈ G, (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = r) ∧
                        (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = (r : ℤ) + 1)) :
    ∃ step : ℕ → Bool → Bool,
      (∀ d ∈ G, ∀ c : Bool, step d c = false) ∧
      (∀ d < b, ∀ c : Bool,
        ∃ x ∈ T, ∃ y ∈ T,
          (x : ℤ) - y = (d : ℤ) + (if c then 1 else 0) - (if step d c then (b : ℤ) else 0)) := by
  classical
  -- For any d < b and c : Bool:
  -- If d ∈ G, pick c_next = false (works for both c = false and c = true!).
  -- Otherwise, let s = d + (if c then 1 else 0) ≤ b.
  -- If s = b: pick any x ∈ T, y = x gives x - y = 0 = b - b * 1, so c_next = true!
  -- If s < b: pick x, y ∈ T with (x + b - y) % b = s.
  --   Since x, y < b, either x - y = s (so c_next = false) or x - y = s - b (so c_next = true)!
  have hT_ne : T.Nonempty := by
    obtain ⟨x, hx, _⟩ := hT_cov 0 (by omega)
    exact ⟨x, hx⟩
  have hex : ∀ d < b, ∀ c : Bool,
      ∃ cn : Bool, (d ∈ G → cn = false) ∧
        ∃ x ∈ T, ∃ y ∈ T,
          (x : ℤ) - y = (d : ℤ) + (if c then 1 else 0) - (if cn then (b : ℤ) else 0) := by
    intro d hd c
    by_cases hdg : d ∈ G
    · refine ⟨false, fun _ => rfl, ?_⟩
      cases c with
      | false =>
        obtain ⟨x, hx, y, hy, hEq⟩ := (hG_good d hdg).1
        exact ⟨x, hx, y, hy, by simpa using hEq⟩
      | true =>
        obtain ⟨x, hx, y, hy, hEq⟩ := (hG_good d hdg).2
        exact ⟨x, hx, y, hy, by simpa using hEq⟩
    · let s : ℕ := d + if c then 1 else 0
      by_cases hsb : s = b
      · obtain ⟨x, hx⟩ := hT_ne
        refine ⟨true, fun h => absurd h hdg, x, hx, x, hx, ?_⟩
        have : (s : ℤ) = (b : ℤ) := by exact_mod_cast hsb
        simp only [s] at this
        cases c <;> simp at this ⊢ <;> omega
      · have hslt : s < b := by cases c <;> simp [s] at hsb ⊢ <;> omega
        obtain ⟨x, hx, y, hy, hmod⟩ := hT_cov s hslt
        have hxb := hT_sub x hx
        have hyb := hT_sub y hy
        by_cases hxy : y ≤ x
        · -- x - y ∈ [0, b), so x - y = (x + b - y) % b = s!
          have h1 : x + b - y = b + (x - y) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
          refine ⟨false, fun h => absurd h hdg, x, hx, y, hy, ?_⟩
          cases c <;> simp [s] at hmod ⊢ <;> omega
        · -- x < y, so x + b - y ∈ (0, b), hence x + b - y = s, i.e., x - y = s - b!
          rw [Nat.mod_eq_of_lt (by omega)] at hmod
          refine ⟨true, fun h => absurd h hdg, x, hx, y, hy, ?_⟩
          cases c <;> simp [s] at hmod ⊢ <;> omega
  refine ⟨fun d c => if hd : d < b then (hex d hd c).choose else false, ?_, ?_⟩
  · intro d hdg c
    by_cases hd : d < b
    · simp only [dif_pos hd]
      exact (hex d hd c).choose_spec.1 hdg
    · simp [dif_neg hd]
  · intro d hd c
    simp only [dif_pos hd]
    exact (hex d hd c).choose_spec.2

/-- Recursive carry propagation along a base-`b` digit vector. -/
private def runCarry (step : ℕ → Bool → Bool) : ∀ m : ℕ, (Fin m → ℕ) → Bool → Bool
  | 0, _, c => c
  | m + 1, d, c => runCarry step m (fun i => d i.succ) (step (d 0) c)

/-- Base-`b` word carry propagation of length `a`:
telescoping yields `evalWord x - evalWord y = r + e - c_out * b^a`,
and any single good digit forces `c_out` to agree for `e = false` and `e = true`. -/
lemma word_carry_prop (b a : ℕ) (hb : 8 ≤ b) (T G : Finset ℕ)
    (_hT_sub : ∀ x ∈ T, x < b)
    (step : ℕ → Bool → Bool)
    (hstep_G : ∀ d ∈ G, ∀ c : Bool, step d c = false)
    (hstep_ok : ∀ d < b, ∀ c : Bool,
      ∃ x ∈ T, ∃ y ∈ T,
        (x : ℤ) - y = (d : ℤ) + (if c then 1 else 0) - (if step d c then (b : ℤ) else 0)) :
    let P : Finset ℕ := (Fintype.piFinset (fun _ : Fin a => T)).image (evalWord b a)
    ∃ cOut : ℕ → Bool → Bool,
      (∀ r < b ^ a, ∀ e : Bool,
        ∃ x ∈ P, ∃ y ∈ P,
          (x : ℤ) - y = (r : ℤ) + (if e then 1 else 0) - (if cOut r e then (b ^ a : ℤ) else 0)) ∧
      (∀ r < b ^ a, (∃ i : Fin a, digitsOf b a r i ∈ G) → cOut r false = cOut r true) := by
  classical
  have hrun_sync : ∀ (m : ℕ) (d : Fin m → ℕ), (∃ i : Fin m, d i ∈ G) →
      ∀ c1 c2 : Bool, runCarry step m d c1 = runCarry step m d c2 := by
    intro m
    induction m with
    | zero => intro _ ⟨i, _⟩; exact Fin.elim0 i
    | succ m ih =>
      intro d ⟨i, hi⟩ c1 c2
      refine Fin.cases ?_ ?_ i hi
      · intro h0
        simp only [runCarry, hstep_G (d 0) h0 c1, hstep_G (d 0) h0 c2]
      · intro j hj
        simp only [runCarry]
        exact ih (fun k => d k.succ) ⟨j, hj⟩ _ _
  have hrun_rep : ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, d i < b) → ∀ e : Bool,
      ∃ x ∈ Fintype.piFinset (fun _ : Fin m => T),
      ∃ y ∈ Fintype.piFinset (fun _ : Fin m => T),
        (evalWord b m x : ℤ) - (evalWord b m y : ℤ) =
          (evalWord b m d : ℤ) + (if e then 1 else 0) - (if runCarry step m d e then (b ^ m : ℤ) else 0) := by
    intro m
    induction m with
    | zero =>
      intro d _ e
      have hmem0 : (Fin.elim0 : Fin 0 → ℕ) ∈ Fintype.piFinset (fun _ : Fin 0 => T) := by
        rw [Fintype.mem_piFinset]; intro i; exact Fin.elim0 i
      refine ⟨Fin.elim0, hmem0, Fin.elim0, hmem0, ?_⟩
      cases e <;> simp [evalWord, runCarry]
    | succ m ih =>
      intro d hd e
      obtain ⟨x0, hx0, y0, hy0, h0⟩ := hstep_ok (d 0) (hd 0) e
      obtain ⟨xt, hxt, yt, hyt, ht⟩ := ih (fun i => d i.succ) (fun i => hd i.succ) (step (d 0) e)
      let x : Fin (m + 1) → ℕ := Fin.cons x0 xt
      let y : Fin (m + 1) → ℕ := Fin.cons y0 yt
      have hx_mem : x ∈ Fintype.piFinset (fun _ : Fin (m + 1) => T) := by
        rw [Fintype.mem_piFinset]
        intro i
        refine Fin.cases hx0 (fun j => (Fintype.mem_piFinset.mp hxt) j) i
      have hy_mem : y ∈ Fintype.piFinset (fun _ : Fin (m + 1) => T) := by
        rw [Fintype.mem_piFinset]
        intro i
        refine Fin.cases hy0 (fun j => (Fintype.mem_piFinset.mp hyt) j) i
      refine ⟨x, hx_mem, y, hy_mem, ?_⟩
      have heval_cons : ∀ f : Fin (m + 1) → ℕ,
          (evalWord b (m + 1) f : ℤ) = (f 0 : ℤ) + (b : ℤ) * (evalWord b m (fun i => f i.succ) : ℤ) := by
        intro f
        unfold evalWord
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      have hxc : (evalWord b (m + 1) x : ℤ) = (x0 : ℤ) + (b : ℤ) * (evalWord b m xt : ℤ) := by
        simpa [x] using heval_cons x
      have hyc : (evalWord b (m + 1) y : ℤ) = (y0 : ℤ) + (b : ℤ) * (evalWord b m yt : ℤ) := by
        simpa [y] using heval_cons y
      have hdc : (evalWord b (m + 1) d : ℤ) = (d 0 : ℤ) + (b : ℤ) * (evalWord b m (fun i => d i.succ) : ℤ) :=
        heval_cons d
      rw [hxc, hyc, hdc]
      have hrc_unfold : runCarry step (m + 1) d e = runCarry step m (fun i => d i.succ) (step (d 0) e) := rfl
      rw [hrc_unfold]
      have hsub : ((x0 : ℤ) + (b : ℤ) * (evalWord b m xt : ℤ)) - ((y0 : ℤ) + (b : ℤ) * (evalWord b m yt : ℤ))
          = ((x0 : ℤ) - (y0 : ℤ)) + (b : ℤ) * ((evalWord b m xt : ℤ) - (evalWord b m yt : ℤ)) := by ring
      rw [hsub, h0, ht]
      set c1 := step (d 0) e
      set c2 := runCarry step m (fun i => d i.succ) c1
      cases c1 <;> cases c2 <;> simp <;> ring
  refine ⟨fun r e => runCarry step a (digitsOf b a r) e, ?_, ?_⟩
  · intro r hr e
    obtain ⟨x, hx, y, hy, hEq⟩ := hrun_rep a (digitsOf b a r) (digitsOf_lt b a r (by omega)) e
    rw [evalWord_digitsOf b a r (by omega) hr] at hEq
    exact ⟨evalWord b a x, Finset.mem_image_of_mem _ hx,
           evalWord b a y, Finset.mem_image_of_mem _ hy, hEq⟩
  · intro r _ hgood
    exact hrun_sync a (digitsOf b a r) hgood false true

/-- **Lemma 3 (Carry-synchronized cyclic difference basis):**
For every `η > 0` and every `V0 : ℕ`, there exist a period `v > V0` and a set `P ⊆ [v]`
with `|P| ≤ (1 + η) √v`, together with a carry map `c : ℕ → Bool → Bool` and a good set
`Good ⊆ [v]` of size `≥ (1 - η) v`, such that every `r < v` and bit `e` have `x, y ∈ P`
with `x - y = r + e - c(r, e) v`, and `c(r, false) = c(r, true)` for all `r ∈ Good`. -/
theorem lemma3_carry_basis (η : ℝ) (hη : 0 < η) (V0 : ℕ) :
    ∃ (v : ℕ) (P : Finset ℕ) (Good : Finset ℕ) (c : ℕ → Bool → Bool),
      V0 < v ∧
      (∀ x ∈ P, x < v) ∧
      (P.card : ℝ) ≤ (1 + η) * Real.sqrt v ∧
      (∀ r ∈ Good, r < v) ∧
      ((v - Good.card : ℕ) : ℝ) ≤ η * v ∧
      (∀ r < v, ∀ e : Bool, ∃ x ∈ P, ∃ y ∈ P,
        (x : ℤ) - y = (r : ℤ) + (if e then 1 else 0) - (if c r e then (v : ℤ) else 0)) ∧
      (∀ r ∈ Good, c r false = c r true) := by
  classical
  -- Step 1: Choose a ≥ 1 such that (23/24)^a ≤ η
  have hlt1 : (23 / 24 : ℝ) < 1 := by norm_num
  have hpos23 : (0 : ℝ) ≤ 23 / 24 := by norm_num
  obtain ⟨a0, ha0⟩ := exists_pow_lt_of_lt_one hη hlt1
  let a := max 1 a0
  have ha_pos : 1 ≤ a := le_max_left _ _
  have ha_bound : (23 / 24 : ℝ) ^ a ≤ η := by
    calc (23 / 24 : ℝ) ^ a ≤ (23 / 24 : ℝ) ^ a0 := pow_le_pow_of_le_one hpos23 (le_of_lt hlt1) (le_max_right _ _)
      _ ≤ η := le_of_lt ha0
  -- Step 2: Choose a prime u sufficiently large so that:
  --   (i) u ≥ 100 and b = u * (u - 1) > V0 (hence v = b^a > V0)
  --   (ii) ((u + 4 * √u + 4) / √(u*(u-1)))^a ≤ 1 + η
  -- Notice: for u ≥ 100, b = u(u-1) ≥ (u - 1)^2, so √b ≥ u - 1, and
  --   (u + 4*√u + 4) / (u - 1) = 1 + (4*√u + 5) / (u - 1) ≤ 1 + 10 / √u!
  -- Choose δ > 0 with (1 + δ)^a ≤ 1 + η, then pick u ≥ max 100 (V0 + 2) with 10 / √u ≤ δ!
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) ^ a ≤ 1 + η := by
    have hbern : ∀ (x : ℝ), 0 ≤ x → ∀ (m : ℕ), (m : ℝ) * x ≤ 1 / 2 → (1 + x) ^ m ≤ 1 + 2 * (m : ℝ) * x := by
      intro x hx m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hmx
        have hmx' : (m : ℝ) * x ≤ 1 / 2 := by
          have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          nlinarith
        have hih := ih hmx'
        rw [pow_succ]
        have h1 : (1 + x) ^ m * (1 + x) ≤ (1 + 2 * (m : ℝ) * x) * (1 + x) := by gcongr
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (sq_nonneg x)]
    let δ0 : ℝ := min (1 / (2 * (a : ℝ))) (η / (2 * (a : ℝ)))
    have ha_r_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have hδ0_pos : 0 < δ0 := lt_min (by positivity) (by positivity)
    have h1 : (a : ℝ) * δ0 ≤ 1 / 2 := by
      have hle : δ0 ≤ 1 / (2 * (a : ℝ)) := min_le_left _ _
      have := mul_le_mul_of_nonneg_left hle ha_r_pos.le
      calc (a : ℝ) * δ0 ≤ (a : ℝ) * (1 / (2 * (a : ℝ))) := this
        _ = 1 / 2 := by field_simp [ha_r_pos.ne']
    have h2 : 2 * (a : ℝ) * δ0 ≤ η := by
      have hle : δ0 ≤ η / (2 * (a : ℝ)) := min_le_right _ _
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (a : ℝ))
      calc 2 * (a : ℝ) * δ0 ≤ 2 * (a : ℝ) * (η / (2 * (a : ℝ))) := this
        _ = η := by field_simp [ha_r_pos.ne']
    exact ⟨δ0, hδ0_pos, le_trans (hbern δ0 hδ0_pos.le a h1) (by linarith)⟩
  obtain ⟨δ, hδ_pos, hδ_pow⟩ := hδ_ex
  -- Pick prime u ≥ max (max 100 (V0 + 2)) (⌈(10 / δ)^2⌉ + 4)
  let U0 : ℕ := max (max 100 (V0 + 2)) (Nat.ceil ((10 / δ) ^ 2) + 4)
  obtain ⟨u, hu_ge, hu_prime⟩ := Nat.exists_infinite_primes U0
  have hu100 : 100 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_ge
  have huV0 : V0 + 2 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu_ge
  have hu_delta : Nat.ceil ((10 / δ) ^ 2) + 4 ≤ u := le_trans (le_max_right _ _) hu_ge
  let b := u * (u - 1)
  have hu_sub1 : 99 ≤ u - 1 := by omega
  have hb_eq : b = u * (u - 1) := rfl
  have hb_ge24 : 24 ≤ b := by rw [hb_eq]; nlinarith
  have hb_ge : 8 ≤ b := by omega
  have hb_gt_V0 : V0 < b := by rw [hb_eq]; nlinarith
  let v := b ^ a
  have hv_gt_V0 : V0 < v := by
    calc V0 < b := hb_gt_V0
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ a := Nat.pow_le_pow_right (by omega) ha_pos
  -- Step 3: Build Ruzsa basis in ZMod b, lift to Finset ℕ ⊆ [0, b), apply 3-translation lemma
  obtain ⟨S_zm, hS_card, hS_cov⟩ := exists_ruzsa_cyclic_basis u hu_prime (by omega)
  let S : Finset ℕ := S_zm.image ZMod.val
  have hS_sub : ∀ x ∈ S, x < b := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    haveI : NeZero b := ⟨by omega⟩
    exact ZMod.val_lt z
  have hS_cov' : ∀ r < b, ∃ x ∈ S, ∃ y ∈ S, (x + b - y) % b = r := by
    intro r hr
    obtain ⟨z1, hz1, z2, hz2, hdiff⟩ := hS_cov (r : ZMod b)
    haveI : NeZero b := ⟨by omega⟩
    refine ⟨z1.val, Finset.mem_image_of_mem _ hz1, z2.val, Finset.mem_image_of_mem _ hz2, ?_⟩
    have hcong : (((z1.val + b - z2.val) % b : ℕ) : ZMod b) = (r : ZMod b) := by
      have hle : z2.val ≤ z1.val + b := by have := ZMod.val_lt z2; omega
      rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hdiff]
    have hval := congrArg ZMod.val hcong
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hr] at hval
  obtain ⟨T, G, hT_card, hT_sub, hT_cov, hG_sub, hG_card, hG_good⟩ :=
    exists_good_translate b hb_ge24 S hS_sub hS_cov'
  obtain ⟨step, hstep_G, hstep_ok⟩ := digit_carry_step b hb_ge T G hT_sub hT_cov hG_good
  let P : Finset ℕ := (Fintype.piFinset (fun _ : Fin a => T)).image (evalWord b a)
  obtain ⟨cOut, hcOut_rep, hcOut_sync⟩ := word_carry_prop b a hb_ge T G hT_sub step hstep_G hstep_ok
  -- Define Good = {r ∈ range v | ∃ i : Fin a, digitsOf b a r i ∈ G}
  let Good : Finset ℕ := (Finset.range v).filter (fun r => ∃ i : Fin a, digitsOf b a r i ∈ G)
  refine ⟨v, P, Good, cOut, hv_gt_V0, ?_, ?_, ?_, ?_, hcOut_rep, ?_⟩
  · -- ∀ x ∈ P, x < v
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    exact evalWord_lt b a (by omega) d (fun i => hT_sub _ (Fintype.mem_piFinset.mp hd i))
  · -- (P.card : ℝ) ≤ (1 + η) * Real.sqrt v
    have hP_le : P.card ≤ T.card ^ a := by
      calc P.card ≤ (Fintype.piFinset (fun _ : Fin a => T)).card := Finset.card_image_le
        _ = ∏ _i : Fin a, T.card := Fintype.card_piFinset _
        _ = T.card ^ a := by simp
    have hT_le : T.card ≤ u + 4 * (Nat.sqrt u + 1) := by
      calc T.card = S.card := hT_card
        _ ≤ S_zm.card := Finset.card_image_le
        _ ≤ u + 4 * (Nat.sqrt u + 1) := hS_card
    -- Show (T.card : ℝ) / Real.sqrt b ≤ 1 + δ
    have hsqrt_b_pos : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.mpr (by positivity)
    have hratio : (T.card : ℝ) / Real.sqrt b ≤ 1 + δ := by
      have hu_r : (100 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu100
      have h1 : (T.card : ℝ) ≤ (u : ℝ) + 4 * Real.sqrt u + 4 := by
        have hs : (Nat.sqrt u : ℝ) ≤ Real.sqrt u := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt u))]
          apply Real.sqrt_le_sqrt
          rw [sq]
          exact_mod_cast Nat.sqrt_le u
        have hT' : (T.card : ℝ) ≤ (u : ℝ) + 4 * ((Nat.sqrt u : ℝ) + 1) := by exact_mod_cast hT_le
        linarith
      have h2 : (u : ℝ) - 1 ≤ Real.sqrt b := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (u : ℝ) - 1)]
        apply Real.sqrt_le_sqrt
        have hb_real : (b : ℝ) = (u : ℝ) * ((u : ℝ) - 1) := by
          have : b = u * (u - 1) := rfl
          rw [this, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
        rw [hb_real]
        nlinarith
      have h3 : (4 * Real.sqrt u + 5) / ((u : ℝ) - 1) ≤ δ := by
        have hsu_pos : (0 : ℝ) < Real.sqrt u := Real.sqrt_pos.mpr (by positivity)
        have hu_sq : (10 / δ) ^ 2 ≤ (u : ℝ) - 4 := by
          have hceil : (10 / δ) ^ 2 ≤ (Nat.ceil ((10 / δ) ^ 2) : ℝ) := Nat.le_ceil _
          have hu' : (Nat.ceil ((10 / δ) ^ 2) : ℝ) + 4 ≤ (u : ℝ) := by exact_mod_cast hu_delta
          linarith
        have h10_le : 10 / δ ≤ Real.sqrt u := by
          have : (10 / δ) ^ 2 ≤ (u : ℝ) := by linarith
          calc 10 / δ = Real.sqrt ((10 / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt u := Real.sqrt_le_sqrt this
        have h45 : 4 * Real.sqrt u + 5 ≤ 10 * ((u : ℝ) - 1) / Real.sqrt u := by
          rw [le_div_iff₀ hsu_pos]
          have hsq : Real.sqrt u * Real.sqrt u = (u : ℝ) := Real.mul_self_sqrt (by positivity)
          have hsu10 : (10 : ℝ) ≤ Real.sqrt u := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
            exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hu100)
          nlinarith
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < (u : ℝ) - 1)]
        have hδ_mul : 10 ≤ δ * Real.sqrt u := (div_le_iff₀ hδ_pos).mp h10_le |> fun h => by linarith
        have h10u : 10 * ((u : ℝ) - 1) / Real.sqrt u ≤ δ * ((u : ℝ) - 1) := by
          rw [div_le_iff₀ hsu_pos]
          nlinarith
        linarith
      rw [div_le_iff₀ hsqrt_b_pos]
      have hstep1 : (u : ℝ) + 4 * Real.sqrt u + 4 = ((u : ℝ) - 1) + (4 * Real.sqrt u + 5) := by ring
      have hstep2 : 4 * Real.sqrt u + 5 ≤ δ * ((u : ℝ) - 1) :=
        (div_le_iff₀ (by linarith : (0 : ℝ) < (u : ℝ) - 1)).mp h3
      calc (T.card : ℝ) ≤ ((u : ℝ) - 1) + (4 * Real.sqrt u + 5) := by linarith
        _ ≤ (1 + δ) * ((u : ℝ) - 1) := by linarith
        _ ≤ (1 + δ) * Real.sqrt b := by nlinarith
    have hsqrt_v : Real.sqrt v = (Real.sqrt b) ^ a := by
      have hv_real : (v : ℝ) = (b : ℝ) ^ a := by exact_mod_cast rfl
      rw [hv_real]
      have hsqrt_pow : ∀ k : ℕ, Real.sqrt ((b : ℝ) ^ k) = (Real.sqrt (b : ℝ)) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
      exact hsqrt_pow a
    calc (P.card : ℝ) ≤ (T.card : ℝ) ^ a := by exact_mod_cast hP_le
      _ = ((T.card : ℝ) / Real.sqrt b) ^ a * (Real.sqrt b) ^ a := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero a hsqrt_b_pos.ne')]
      _ ≤ (1 + δ) ^ a * Real.sqrt v := by
          rw [hsqrt_v]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio a) (by positivity)
      _ ≤ (1 + η) * Real.sqrt v := by
          exact mul_le_mul_of_nonneg_right hδ_pow (Real.sqrt_nonneg _)
  · -- ∀ r ∈ Good, r < v
    intro r hr
    exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  · -- ((v - Good.card : ℕ) : ℝ) ≤ η * v
    -- Bad = (Finset.range v) \ Good injects into (Fin a → Finset.range b \ G) via digitsOf!
    let Bad := (Finset.range v).filter (fun r => ¬ ∃ i : Fin a, digitsOf b a r i ∈ G)
    have hcard_add : Good.card + Bad.card = v := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range v)
        (p := fun r => ∃ i : Fin a, digitsOf b a r i ∈ G)
      simpa [Good, Bad, Finset.card_range] using h
    have hsub_eq : v - Good.card = Bad.card := by omega
    rw [hsub_eq]
    let BadDigits := Fintype.piFinset (fun _ : Fin a => Finset.range b \ G)
    have hBad_le : Bad.card ≤ BadDigits.card := by
      have hsub : Bad ⊆ BadDigits.image (evalWord b a) := by
        intro r hr
        have hr_lt : r < b ^ a := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hr_ng : ∀ i : Fin a, digitsOf b a r i ∉ G := by
          simpa using (Finset.mem_filter.mp hr).2
        refine Finset.mem_image.mpr ⟨digitsOf b a r, ?_, evalWord_digitsOf b a r (by omega) hr_lt⟩
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (digitsOf_lt b a r (by omega) i), hr_ng i⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hBadDigits_card : BadDigits.card = (b - G.card) ^ a := by
      have hG_sub_rng : G ⊆ Finset.range b := fun r hr => Finset.mem_range.mpr (hG_sub r hr)
      have hsdiff : (Finset.range b \ G).card = b - G.card := by
        rw [Finset.card_sdiff_of_subset hG_sub_rng, Finset.card_range]
      simp [BadDigits, Fintype.card_piFinset, hsdiff]
    have hfrac : ((b - G.card : ℕ) : ℝ) / (b : ℝ) ≤ 23 / 24 := by
      have hG_le_b : G.card ≤ b := by
        have hsub : G ⊆ Finset.range b := fun r hr => Finset.mem_range.mpr (hG_sub r hr)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (b : ℝ))]
      have hG_r : (b : ℝ) ≤ 24 * (G.card : ℝ) := by exact_mod_cast hG_card
      rw [Nat.cast_sub hG_le_b]
      linarith
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have hv_real : (v : ℝ) = (b : ℝ) ^ a := by exact_mod_cast rfl
    calc (Bad.card : ℝ) ≤ ((b - G.card : ℕ) : ℝ) ^ a := by
          have h1 : Bad.card ≤ (b - G.card) ^ a := hBad_le.trans (le_of_eq hBadDigits_card)
          exact_mod_cast h1
      _ = (((b - G.card : ℕ) : ℝ) / (b : ℝ)) ^ a * (b : ℝ) ^ a := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero a hb_pos.ne')]
      _ ≤ (23 / 24 : ℝ) ^ a * (v : ℝ) := by
          rw [hv_real]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfrac a) (by positivity)
      _ ≤ η * v := mul_le_mul_of_nonneg_right ha_bound (by positivity)
  · -- ∀ r ∈ Good, cOut r false = cOut r true
    intro r hr
    have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr_g := (Finset.mem_filter.mp hr).2
    exact hcOut_sync r hr_lt hr_g

end SparseRulers.FoldingAndPatching

end



/-!
# Coordinate Folding and Erdős–Gál Exceptional-Band Patching

Completes Section 3:
1. `fold_cyclic_coord`: removes one cyclic factor `ZMod h` (`h ≥ 2`).
2. `fold_list_cyclic`: removes any finite list of cyclic factors `hs` (`∀ h ∈ hs, 2 ≤ h`).
3. `patch_exceptional_distances`: completes an almost-complete unlabeled set `S' ⊆ [n']`
   into a complete restricted sparse ruler `A ⊆ {0, ..., N}` of span `N > L` satisfying (6).
-/

noncomputable section

open scoped BigOperators
open SparseRulers.CarryFolding SparseRulers.FoldingAndPatching

namespace SparseRulers.Patching

/-- Single cyclic coordinate folding: removes one `ZMod h` (`h ≥ 2`) from `G' × ZMod h`. -/
theorem fold_cyclic_coord
    {G' : Type*} [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (n h : ℕ) [NeZero h] (hn : 2 ≤ n) (hh : 2 ≤ h)
    (S : Finset (ℕ × (G' × ZMod h))) (hS_lt : ∀ x ∈ S, x.1 < n)
    (Eold : Finset (ℕ × (G' × ZMod h)))
    (hE_cov : ∀ d < n, ∀ g : G', ∀ s : ZMod h, (d, (g, s)) ∉ Eold → IsMeasured S d (g, s))
    (η : ℝ) (hη : 0 < η) :
    ∃ (n' : ℕ) (S' : Finset (ℕ × G')) (Enew : Finset (ℕ × G')),
      2 * n ≤ n' ∧
      (∀ x ∈ S', x.1 < n') ∧
      (∀ d < n', ∀ g : G', (d, g) ∉ Enew → IsMeasured S' d g) ∧
      ((S'.card : ℝ) / Real.sqrt ((n' : ℝ) * (Fintype.card G' : ℝ)) ≤
        (1 + η) * ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ)))) ∧
      ((Enew.card : ℝ) / ((n' : ℝ) * (Fintype.card G' : ℝ)) ≤
        (Eold.card : ℝ) / ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ)) + η + 1 / (n : ℝ)) := by
  classical
  obtain ⟨v, P, Good, c, hv_pos, hP_lt, hP_card, hGood_lt, hBad_card, hP_rep, hGood_sync⟩ :=
    lemma3_carry_basis η hη 0
  let n' := n * v * h
  have hn'_ge : 2 * n ≤ n' := by
    have : 2 ≤ v * h := by nlinarith
    calc 2 * n = n * 2 := by ring
      _ ≤ n * (v * h) := Nat.mul_le_mul_left n this
      _ = n * v * h := by ring
  let liftFn : (ℕ × (G' × ZMod h)) × ℕ → ℕ × G' :=
    fun p => (h * (v * p.1.1 + p.2) + p.1.2.2.val, p.1.2.1)
  let S' : Finset (ℕ × G') := (S ×ˢ P).image liftFn
  have hS'_lt : ∀ x ∈ S', x.1 < n' := by
    intro x hx
    obtain ⟨⟨⟨i, ⟨g, t⟩⟩, u⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi, hu⟩ := Finset.mem_product.mp hmem
    have hi_lt : i < n := hS_lt _ hi
    have hu_lt : u < v := hP_lt _ hu
    have ht_lt : t.val < h := ZMod.val_lt t
    have hv_lt : v * i + u < v * n := by
      have h1 : i + 1 ≤ n := hi_lt
      calc v * i + u < v * i + v := Nat.add_lt_add_left hu_lt _
        _ = v * (i + 1) := by ring
        _ ≤ v * n := Nat.mul_le_mul_left v h1
    change h * (v * i + u) + t.val < n * v * h
    have hmul : h * (v * i + u) + t.val < h * (v * n) := by
      have h1 : v * i + u + 1 ≤ v * n := hv_lt
      calc h * (v * i + u) + t.val < h * (v * i + u) + h := Nat.add_lt_add_left ht_lt _
        _ = h * (v * i + u + 1) := by ring
        _ ≤ h * (v * n) := Nat.mul_le_mul_left h h1
    have hcomm : h * (v * n) = n * v * h := by ring
    omega
  -- Define Enew as the union of three explicit exceptional subsets of (Finset.range n') ×ˢ Finset.univ:
  --   E1: terminal band j = n - 1
  --   E2: bad r ∉ Good
  --   E3: j < n - 1, r ∈ Good, and requested old target (j + c(r, false), (g, s)) ∈ Eold
  let allTargets : Finset (ℕ × G') := Finset.range n' ×ˢ Finset.univ
  let E1 : Finset (ℕ × G') := allTargets.filter (fun p => p.1 / (h * v) = n - 1)
  let E2 : Finset (ℕ × G') := allTargets.filter (fun p => (p.1 / h) % v ∉ Good)
  let E3 : Finset (ℕ × G') := allTargets.filter (fun p =>
    let j := p.1 / (h * v)
    let r := (p.1 / h) % v
    let s : ZMod h := ((p.1 % h : ℕ) : ZMod h)
    j < n - 1 ∧ r ∈ Good ∧ (j + (if c r false then 1 else 0), (p.2, s)) ∈ Eold)
  let Enew : Finset (ℕ × G') := E1 ∪ (E2 ∪ E3)
  refine ⟨n', S', Enew, hn'_ge, hS'_lt, ?_, ?_, ?_⟩
  · -- Coverage outside Enew
    intro d' hd' g hnotE
    have hmem_all : (d', g) ∈ allTargets :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd', Finset.mem_univ g⟩
    let s_nat := d' % h
    let q_h := d' / h
    let r := q_h % v
    let j := d' / (h * v)
    have hs_lt : s_nat < h := Nat.mod_lt d' (by omega)
    have hr_lt : r < v := Nat.mod_lt q_h (by omega)
    have hj_eq : j = q_h / v := by simp [j, q_h, Nat.div_div_eq_div_mul]
    have hd'_decomp : d' = h * (v * j + r) + s_nat := by
      have h1 : q_h = v * j + r := by
        rw [hj_eq, mul_comm]; exact (Nat.div_add_mod' q_h v).symm
      have h2 : d' = h * q_h + s_nat := by
        rw [mul_comm]; exact (Nat.div_add_mod' d' h).symm
      rw [h2, h1]
    have hj_lt_n : j < n := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < h * v)]
      have : n' = n * (h * v) := by simp [n']; ring
      omega
    have hnot1 : j ≠ n - 1 := by
      intro heq
      exact hnotE (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem_all, heq⟩))
    have hj_lt : j < n - 1 := by omega
    have hr_good : r ∈ Good := by
      by_contra hng
      exact hnotE (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem_all, hng⟩)))
    let cr : Bool := c r false
    let d_old : ℕ := j + if cr then 1 else 0
    have hd_old_lt : d_old < n := by
      have : (if cr then 1 else 0) ≤ 1 := by split_ifs <;> omega
      dsimp only [d_old]
      omega
    have hnot_old : (d_old, (g, (s_nat : ZMod h))) ∉ Eold := by
      intro hold
      exact hnotE (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hmem_all, hj_lt, hr_good, hold⟩)))
    -- Get witnessing pair in S
    obtain ⟨⟨i1, ⟨g1, t1⟩⟩, hx1, ⟨i2, ⟨g2, t2⟩⟩, hx2, hi_diff, hgs_diff⟩ :=
      hE_cov d_old hd_old_lt g (s_nat : ZMod h) hnot_old
    have hg_diff : g1 - g2 = g := congrArg Prod.fst hgs_diff
    have ht_diff : t1 - t2 = (s_nat : ZMod h) := congrArg Prod.snd hgs_diff
    -- Determine bit e such that (t1.val : ℤ) - t2.val = s_nat - h * e
    have ht_cases : ((t1.val : ℤ) - t2.val = s_nat) ∨ ((t1.val : ℤ) - t2.val = (s_nat : ℤ) - h) := by
      have ht1 : t1.val < h := ZMod.val_lt t1
      have ht2 : t2.val < h := ZMod.val_lt t2
      have hcong : ((t1.val : ℤ) - t2.val : ℤ) ≡ (s_nat : ℤ) [ZMOD (h : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact ht_diff
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at hcong
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hcong
      have hk_lt : k < 1 := by nlinarith only [ht1, ht2, hs_lt, hh, hk]
      have hk_gt : -2 < k := by nlinarith only [ht1, ht2, hs_lt, hh, hk]
      have hk_range : k = 0 ∨ k = -1 := by omega
      rcases hk_range with rfl | rfl
      · left; linarith
      · right; linarith
    let e_bit : Bool := decide (t1.val < t2.val)
    have ht_int : (t1.val : ℤ) - t2.val = (s_nat : ℤ) - (if e_bit then (h : ℤ) else 0) := by
      rcases ht_cases with hpos | hneg
      · have hle : ¬ t1.val < t2.val := by omega
        simp only [e_bit, hle, decide_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
        exact hpos
      · have hlt : t1.val < t2.val := by omega
        simp only [e_bit, hlt, decide_true, ↓reduceIte]
        exact hneg
    -- Use Lemma 3 with e_bit and common carry cr!
    obtain ⟨u1, hu1, u2, hu2, hu_diff⟩ := hP_rep r hr_lt e_bit
    have hcarry_eq : c r e_bit = cr := by
      cases e_bit
      · rfl
      · exact (hGood_sync r hr_good).symm
    rw [hcarry_eq] at hu_diff
    refine ⟨liftFn ((i1, (g1, t1)), u1), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hx1, hu1⟩),
            liftFn ((i2, (g2, t2)), u2), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hx2, hu2⟩), ?_, ?_⟩
    · -- Height difference equals d'
      change (h * (v * i2 + u2) + t2.val) + d' = h * (v * i1 + u1) + t1.val
      zify
      have hi_z : (i1 : ℤ) - i2 = (j : ℤ) + (if cr then 1 else 0) := by
        have h1 : (i2 : ℤ) + (d_old : ℤ) = (i1 : ℤ) := by exact_mod_cast hi_diff
        have hd_eq : (d_old : ℤ) = (j : ℤ) + (if cr then 1 else 0) := by
          dsimp only [d_old]; split_ifs <;> simp
        linarith
      have hd'_z : (d' : ℤ) = (h : ℤ) * ((v : ℤ) * j + r) + s_nat := by exact_mod_cast hd'_decomp
      rw [hd'_z]
      have hkey : ((h : ℤ) * ((v : ℤ) * i1 + u1) + t1.val) - ((h : ℤ) * ((v : ℤ) * i2 + u2) + t2.val) =
          (h : ℤ) * ((v : ℤ) * ((i1 : ℤ) - i2) + ((u1 : ℤ) - u2)) + ((t1.val : ℤ) - t2.val) := by ring
      rw [hi_z, hu_diff, ht_int] at hkey
      split_ifs at hkey <;> linarith
    · exact hg_diff
  · -- Normalized mark count bound: σ' ≤ (1 + η) * σ
    have hcard_G' : 0 < Fintype.card G' := Fintype.card_pos
    have hcard_prod : (Fintype.card (G' × ZMod h) : ℝ) = (Fintype.card G' : ℝ) * (h : ℝ) := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    have hS'_le : (S'.card : ℝ) ≤ (S.card : ℝ) * (P.card : ℝ) := by
      have h1 : S'.card ≤ S.card * P.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product])
      exact_mod_cast h1
    have hsqrt_n' : Real.sqrt ((n' : ℝ) * (Fintype.card G' : ℝ)) =
        Real.sqrt ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ)) * Real.sqrt (v : ℝ) := by
      rw [hcard_prod, ← Real.sqrt_mul (by positivity)]
      congr 1
      have hn'_r : (n' : ℝ) = (n : ℝ) * (v : ℝ) * (h : ℝ) := by simp [n']
      rw [hn'_r]; ring
    have hden_pos : 0 < Real.sqrt ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [hsqrt_n', div_le_iff₀ (mul_pos hden_pos hsv_pos)]
    calc (S'.card : ℝ) ≤ (S.card : ℝ) * (P.card : ℝ) := hS'_le
      _ ≤ (S.card : ℝ) * ((1 + η) * Real.sqrt (v : ℝ)) :=
          mul_le_mul_of_nonneg_left hP_card (Nat.cast_nonneg _)
      _ = (1 + η) * ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ))) *
          (Real.sqrt ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ)) * Real.sqrt (v : ℝ)) := by
          field_simp [hden_pos.ne']
  · -- Exceptional fraction bound: δ' ≤ δ + η + 1 / n
    have hcard_G' : 0 < Fintype.card G' := Fintype.card_pos
    have hcard_prod : (Fintype.card (G' × ZMod h) : ℝ) = (Fintype.card G' : ℝ) * (h : ℝ) := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    have hEnew_le : Enew.card ≤ E1.card + E2.card + E3.card := by
      calc Enew.card ≤ E1.card + (E2 ∪ E3).card := Finset.card_union_le _ _
        _ ≤ E1.card + (E2.card + E3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = E1.card + E2.card + E3.card := by omega
    -- Bound E1.card ≤ v * h * |G'|
    have hE1_le : E1.card ≤ v * h * Fintype.card G' := by
      let f1 : (ℕ × ℕ) × G' → ℕ × G' := fun p => (h * (v * (n - 1) + p.1.1) + p.1.2, p.2)
      have hsub : E1 ⊆ ((Finset.range v ×ˢ Finset.range h) ×ˢ (Finset.univ : Finset G')).image f1 := by
        intro ⟨d', g⟩ hmem
        have h1 := Finset.mem_filter.mp hmem
        have hj : d' / (h * v) = n - 1 := h1.2
        refine Finset.mem_image.mpr ⟨(((d' / h) % v, d' % h), g),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩,
            Finset.mem_univ g⟩, ?_⟩
        ext
        · dsimp only [f1]
          have hq : d' / h = v * (d' / (h * v)) + (d' / h) % v := by
            rw [← Nat.div_div_eq_div_mul, mul_comm v]; exact (Nat.div_add_mod' (d' / h) v).symm
          have hd : d' = h * (d' / h) + d' % h := by
            rw [mul_comm h]; exact (Nat.div_add_mod' d' h).symm
          rw [hj] at hq
          rw [← hq, ← hd]
        · rfl
      calc E1.card ≤ (((Finset.range v ×ˢ Finset.range h) ×ˢ (Finset.univ : Finset G')).image f1).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.range v ×ˢ Finset.range h) ×ˢ (Finset.univ : Finset G')).card := Finset.card_image_le
        _ = v * h * Fintype.card G' := by simp [Finset.card_product]
    -- Bound E2.card ≤ n * (v - Good.card) * h * |G'|
    have hE2_le : E2.card ≤ n * (v - Good.card) * h * Fintype.card G' := by
      let BadR := Finset.range v \ Good
      let f2 : ((ℕ × ℕ) × ℕ) × G' → ℕ × G' := fun p => (h * (v * p.1.1.1 + p.1.1.2) + p.1.2, p.2)
      have hsub : E2 ⊆ (((Finset.range n ×ˢ BadR) ×ˢ Finset.range h) ×ˢ (Finset.univ : Finset G')).image f2 := by
        intro ⟨d', g⟩ hmem
        have h1 := Finset.mem_filter.mp hmem
        have hd'_lt : d' < n' := Finset.mem_range.mp (Finset.mem_product.mp h1.1).1
        have hj_lt : d' / (h * v) < n := by
          rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < h * v)]
          have : n' = n * (h * v) := by simp [n']; ring
          omega
        refine Finset.mem_image.mpr ⟨(((d' / (h * v), (d' / h) % v), d' % h), g),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hj_lt,
             Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), h1.2⟩⟩,
            Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩, Finset.mem_univ g⟩, ?_⟩
        ext
        · dsimp only [f2]
          have hq : d' / h = v * (d' / (h * v)) + (d' / h) % v := by
            rw [← Nat.div_div_eq_div_mul, mul_comm v]; exact (Nat.div_add_mod' (d' / h) v).symm
          have hd : d' = h * (d' / h) + d' % h := by
            rw [mul_comm h]; exact (Nat.div_add_mod' d' h).symm
          rw [← hq, ← hd]
        · rfl
      have hBadR_card : BadR.card = v - Good.card := by
        have hsubG : Good ⊆ Finset.range v := fun r hr => Finset.mem_range.mpr (hGood_lt r hr)
        rw [Finset.card_sdiff_of_subset hsubG, Finset.card_range]
      calc E2.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_image_le
        _ = n * (v - Good.card) * h * Fintype.card G' := by simp [Finset.card_product, hBadR_card]
    -- Bound E3.card ≤ v * Eold.card via injection E3 → Good ×ˢ Eold
    have hE3_le : E3.card ≤ v * Eold.card := by
      let mapE3 : ℕ × G' → ℕ × (ℕ × (G' × ZMod h)) := fun p =>
        let j := p.1 / (h * v)
        let r := (p.1 / h) % v
        let s : ZMod h := ((p.1 % h : ℕ) : ZMod h)
        (r, (j + (if c r false then 1 else 0), (p.2, s)))
      have hinj : Set.InjOn mapE3 (E3 : Set (ℕ × G')) := by
        intro ⟨d1, g1⟩ h1 ⟨d2, g2⟩ h2 hEq
        have hr_eq : (d1 / h) % v = (d2 / h) % v := congrArg Prod.fst hEq
        have hrest := congrArg Prod.snd hEq
        have hj_add : d1 / (h * v) + (if c ((d1 / h) % v) false then 1 else 0) =
                      d2 / (h * v) + (if c ((d2 / h) % v) false then 1 else 0) := congrArg Prod.fst hrest
        rw [hr_eq] at hj_add
        have hj_eq : d1 / (h * v) = d2 / (h * v) := Nat.add_right_cancel hj_add
        have hg_eq : g1 = g2 := congrArg (fun x => x.2.1) hrest
        have hs_z : ((d1 % h : ℕ) : ZMod h) = ((d2 % h : ℕ) : ZMod h) := congrArg (fun x => x.2.2) hrest
        have hs_eq : d1 % h = d2 % h := by
          have := congrArg ZMod.val hs_z
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt d1 (by omega)),
               ZMod.val_natCast_of_lt (Nat.mod_lt d2 (by omega))] at this
        have hd_eq : d1 = d2 := by
          have hq1 : d1 / h = v * (d1 / (h * v)) + (d1 / h) % v := by
            rw [← Nat.div_div_eq_div_mul, mul_comm v]; exact (Nat.div_add_mod' (d1 / h) v).symm
          have hq2 : d2 / h = v * (d2 / (h * v)) + (d2 / h) % v := by
            rw [← Nat.div_div_eq_div_mul, mul_comm v]; exact (Nat.div_add_mod' (d2 / h) v).symm
          have h1' : d1 = h * (d1 / h) + d1 % h := by rw [mul_comm h]; exact (Nat.div_add_mod' d1 h).symm
          have h2' : d2 = h * (d2 / h) + d2 % h := by rw [mul_comm h]; exact (Nat.div_add_mod' d2 h).symm
          rw [h1', h2', hq1, hq2, hj_eq, hr_eq, hs_eq]
        exact Prod.ext hd_eq hg_eq
      have hmaps : E3.image mapE3 ⊆ Good ×ˢ Eold := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        have hp' := (Finset.mem_filter.mp hp).2
        exact Finset.mem_product.mpr ⟨hp'.2.1, hp'.2.2⟩
      have hGood_le_v : Good.card ≤ v := by
        have : Good ⊆ Finset.range v := fun r hr => Finset.mem_range.mpr (hGood_lt r hr)
        exact (Finset.card_le_card this).trans (by rw [Finset.card_range])
      calc E3.card = (E3.image mapE3).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Good ×ˢ Eold).card := Finset.card_le_card hmaps
        _ = Good.card * Eold.card := Finset.card_product _ _
        _ ≤ v * Eold.card := Nat.mul_le_mul_right _ hGood_le_v
    -- Combine the three bounds
    have hden_pos : (0 : ℝ) < (n' : ℝ) * (Fintype.card G' : ℝ) := by positivity
    have hn'_r : (n' : ℝ) = (n : ℝ) * (v : ℝ) * (h : ℝ) := by simp [n']
    rw [div_le_iff₀ hden_pos]
    have hEnew_r : (Enew.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by exact_mod_cast hEnew_le
    have h1_r : (E1.card : ℝ) ≤ (v : ℝ) * (h : ℝ) * (Fintype.card G' : ℝ) := by exact_mod_cast hE1_le
    have h2_r : (E2.card : ℝ) ≤ (n : ℝ) * ((v - Good.card : ℕ) : ℝ) * (h : ℝ) * (Fintype.card G' : ℝ) := by
      exact_mod_cast hE2_le
    have h3_r : (E3.card : ℝ) ≤ (v : ℝ) * (Eold.card : ℝ) := by exact_mod_cast hE3_le
    have h2_r' : (E2.card : ℝ) ≤ η * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by
      calc (E2.card : ℝ) ≤ (n : ℝ) * ((v - Good.card : ℕ) : ℝ) * (h : ℝ) * (Fintype.card G' : ℝ) := h2_r
        _ ≤ (n : ℝ) * (η * (v : ℝ)) * (h : ℝ) * (Fintype.card G' : ℝ) := by
            gcongr
        _ = η * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by rw [hn'_r]; ring
    have h1_r' : (E1.card : ℝ) ≤ (1 / (n : ℝ)) * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by
      calc (E1.card : ℝ) ≤ (v : ℝ) * (h : ℝ) * (Fintype.card G' : ℝ) := h1_r
        _ = (1 / (n : ℝ)) * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by
            rw [hn'_r]; field_simp [show (n : ℝ) ≠ 0 by positivity]
    have h3_r' : (E3.card : ℝ) ≤
        ((Eold.card : ℝ) / ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ))) * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by
      calc (E3.card : ℝ) ≤ (v : ℝ) * (Eold.card : ℝ) := h3_r
        _ = ((Eold.card : ℝ) / ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ))) * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by
            rw [hn'_r, hcard_prod]
            field_simp [show (n : ℝ) ≠ 0 by positivity, show (h : ℝ) ≠ 0 by positivity,
                        show (Fintype.card G' : ℝ) ≠ 0 by positivity]
    linarith

/-- Filling exceptional distances (Section 3, eq. (6)):
Given `S' ⊆ Finset.range n'` (`n' ≥ 2`) with exceptional distance set `E' ⊆ Finset.range n'`
such that every `d < n'` with `d ∉ E'` is represented in `S' - S'`, for any `L : ℕ` and `γ > 0`,
there exists a complete restricted sparse ruler `A` of span `N > L` satisfying (6). -/
theorem patch_exceptional_distances
    (n' : ℕ) (hn' : 2 ≤ n')
    (S' E' : Finset ℕ) (hS'_lt : ∀ x ∈ S', x < n')
    (hE'_cov : ∀ d < n', d ∉ E' → ∃ x ∈ S', ∃ y ∈ S', y + d = x)
    (L : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ (N : ℕ) (A : Finset ℕ),
      L < N ∧
      n' ≤ N + 1 ∧
      IsCompleteRestrictedRuler N A ∧
      ((A.card : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        (1 + γ) * ((S'.card : ℝ) / Real.sqrt (n' : ℝ)) +
          6 * Real.sqrt (2 * ((E'.card : ℝ) / (n' : ℝ)) + 1 / (n' : ℝ))) := by
  classical
  obtain ⟨v, P, _Good, c, hv_gt, hP_lt, hP_card, _, _, hP_rep, _⟩ :=
    lemma3_carry_basis γ hγ (max n' L)
  have hv_gt_n' : n' < v := lt_of_le_of_lt (le_max_left _ _) hv_gt
  have hv_gt_L : L < v := lt_of_le_of_lt (le_max_right _ _) hv_gt
  let N := n' * v - 1
  have hN1 : N + 1 = n' * v := by
    have : 1 ≤ n' * v := by nlinarith
    omega
  have hN_gt_L : L < N := by
    have : 2 * v ≤ n' * v := Nat.mul_le_mul_right v hn'
    omega
  -- Coarse-fine product A0 = v * S' + P
  let A0 : Finset ℕ := (S' ×ˢ P).image (fun p => v * p.1 + p.2)
  have hA0_le : ∀ a ∈ A0, a ≤ N := by
    intro a ha
    obtain ⟨⟨x, u⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hx, hu⟩ := Finset.mem_product.mp hmem
    have hx' : x < n' := hS'_lt x hx
    have hu' : u < v := hP_lt u hu
    have hlt_N : v * x + u < N + 1 := by
      rw [hN1]
      have h1 : x + 1 ≤ n' := hx'
      calc v * x + u < v * x + v := Nat.add_lt_add_left hu' _
        _ = v * (x + 1) := by ring
        _ ≤ v * n' := Nat.mul_le_mul_left v h1
        _ = n' * v := by ring
    dsimp only
    omega
  -- Bad bands: terminal band n' - 1, plus every band t < n' where t ∈ E' or t + 1 ∈ E'
  let BadBands : Finset ℕ :=
    (Finset.range n').filter (fun t => t = n' - 1 ∨ t ∈ E' ∨ t + 1 ∈ E')
  let J := BadBands.card
  have hJ_pos : 1 ≤ J := by
    have hmem : n' - 1 ∈ BadBands :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
    exact Finset.card_pos.mpr ⟨n' - 1, hmem⟩
  have hJ_le_n' : J ≤ n' := by
    calc J ≤ (Finset.range n').card := Finset.card_filter_le _ _
      _ = n' := Finset.card_range n'
  have hJ_le_2H : J ≤ 2 * E'.card + 1 := by
    have hsub : BadBands ⊆ insert (n' - 1) (E' ∪ E'.image (· - 1)) := by
      intro t ht
      have hp := (Finset.mem_filter.mp ht).2
      rcases hp with rfl | htE | ht1E
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ htE)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨t + 1, ht1E, by omega⟩))
    calc J ≤ (insert (n' - 1) (E' ∪ E'.image (· - 1))).card := Finset.card_le_card hsub
      _ ≤ (E' ∪ E'.image (· - 1)).card + 1 := Finset.card_insert_le _ _
      _ ≤ E'.card + (E'.image (· - 1)).card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ E'.card + E'.card + 1 := by
          have := Finset.card_image_le (s := E') (f := (· - 1)); omega
      _ = 2 * E'.card + 1 := by omega
  -- Common block [s0] and spaced right endpoints for each bad band
  let s0 := Nat.sqrt (J * v) + 1
  have hs0_pos : 1 ≤ s0 := Nat.succ_pos _
  have hs0_sq_gt : J * v < s0 * s0 := Nat.lt_succ_sqrt (J * v)
  have hs0_le_v : s0 ≤ v := by
    have hlt : J * v < v * v := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hJ_le_n' hv_gt_n') (by omega)
    have hsq : Nat.sqrt (J * v) < v := by
      rw [Nat.sqrt_lt', sq]
      exact hlt
    omega
  have hJ_le_s0 : J ≤ s0 := by
    have : J * J < s0 * s0 := by
      have : J * J ≤ J * v := Nat.mul_le_mul_left J (le_of_lt (lt_of_le_of_lt hJ_le_n' hv_gt_n'))
      omega
    nlinarith
  let Block : Finset ℕ := Finset.range s0
  let Endpoints : Finset ℕ :=
    BadBands.biUnion fun t =>
      (Finset.range (v / s0 + 1)).image fun j => min N (t * v + (j + 1) * s0 - 1)
  let A : Finset ℕ := A0 ∪ (Block ∪ Endpoints)
  have hn'_le_N1 : n' ≤ N + 1 := by
    rw [hN1]
    exact Nat.le_mul_of_pos_right n' (by omega)
  have hv_le_N : v ≤ N := by
    have : 2 * v ≤ n' * v := Nat.mul_le_mul_right v hn'
    omega
  refine ⟨N, A, hN_gt_L, hn'_le_N1, ⟨?_, ?_⟩, ?_⟩
  · -- ∀ a ∈ A, a ≤ N
    intro a ha
    rcases Finset.mem_union.mp ha with ha0 | hbe
    · exact hA0_le a ha0
    · rcases Finset.mem_union.mp hbe with hb | he
      · have ha_lt : a < s0 := Finset.mem_range.mp hb
        omega
      · obtain ⟨t, _, hj⟩ := Finset.mem_biUnion.mp he
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
        exact min_le_left _ _
  · -- Completeness: every 1 ≤ d ≤ N is represented in A - A
    intro d hd1 hdN
    let t := d / v
    let r := d % v
    have hr_lt : r < v := Nat.mod_lt d (by omega)
    have ht_lt : t < n' := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < v)]
      omega
    have hd_eq : d = t * v + r := (Nat.div_add_mod' d v).symm
    by_cases hbad : t ∈ BadBands
    · -- d lies in a bad band: covered by Endpoints - Block!
      let j := r / s0
      have hj_lt : j < v / s0 + 1 := by
        have : r / s0 ≤ v / s0 := Nat.div_le_div_right (le_of_lt hr_lt)
        omega
      let e := min N (t * v + (j + 1) * s0 - 1)
      have he_mem : e ∈ A :=
        Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, hbad, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj_lt)⟩))
      have hd_le_e : d ≤ e := by
        apply le_min hdN
        have h1 : r < (j + 1) * s0 := by
          have hj_eq : j = r / s0 := rfl
          rw [hj_eq]
          have := Nat.lt_div_mul_add (a := r) (b := s0) (by omega)
          nlinarith
        omega
      have he_sub_lt : e - d < s0 := by
        have he_le : e ≤ t * v + (j + 1) * s0 - 1 := min_le_right _ _
        have hj_le : j * s0 ≤ r := Nat.div_mul_le_self r s0
        have hjs : (j + 1) * s0 = j * s0 + s0 := by ring
        omega
      refine ⟨e - d, Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr he_sub_lt)), ?_⟩
      rwa [Nat.sub_add_cancel hd_le_e]
    · -- d lies in a good band: t < n' - 1, t ∉ E', t + 1 ∉ E'
      have hnot_cond : ¬ (t = n' - 1 ∨ t ∈ E' ∨ t + 1 ∈ E') := fun h =>
        hbad (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, h⟩)
      push Not at hnot_cond
      obtain ⟨ht_ne, ht_nE, ht1_nE⟩ := hnot_cond
      obtain ⟨u1, hu1, u2, hu2, hu_diff⟩ := hP_rep r hr_lt false
      let c_bit := c r false
      let t_req := t + if c_bit then 1 else 0
      have ht_req_lt : t_req < n' := by
        dsimp only [t_req]; split_ifs <;> omega
      have ht_req_nE : t_req ∉ E' := by
        dsimp only [t_req]; split_ifs <;> simpa
      obtain ⟨x1, hx1, x2, hx2, hx_diff⟩ := hE'_cov t_req ht_req_lt ht_req_nE
      refine ⟨v * x2 + u2,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x2, u2), Finset.mem_product.mpr ⟨hx2, hu2⟩, rfl⟩), ?_⟩
      have hsum : v * x2 + u2 + d = v * x1 + u1 := by
        zify
        have hx_z : (x1 : ℤ) - x2 = (t : ℤ) + (if c_bit then 1 else 0) := by
          have h1 : (x2 : ℤ) + (t_req : ℤ) = (x1 : ℤ) := by exact_mod_cast hx_diff
          have htr : (t_req : ℤ) = (t : ℤ) + (if c_bit then 1 else 0) := by
            dsimp only [t_req]; split_ifs <;> simp
          linarith
        have hd_z : (d : ℤ) = (t : ℤ) * v + r := by exact_mod_cast hd_eq
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hu_diff
        rw [hd_z]
        have hdiff_z : ((v : ℤ) * x1 + u1) - ((v : ℤ) * x2 + u2) = (v : ℤ) * ((x1 : ℤ) - x2) + ((u1 : ℤ) - u2) := by ring
        rw [hx_z, hu_diff] at hdiff_z
        split_ifs at hdiff_z <;> linarith
      rw [hsum]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x1, u1), Finset.mem_product.mpr ⟨hx1, hu1⟩, rfl⟩)
  · -- Cardinality bound (6)
    have hA0_card : A0.card ≤ S'.card * P.card :=
      Finset.card_image_le.trans (by rw [Finset.card_product])
    have hEnd_card : Endpoints.card ≤ J * (v / s0 + 1) := by
      calc Endpoints.card ≤ ∑ t ∈ BadBands, ((Finset.range (v / s0 + 1)).image _).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ BadBands, (v / s0 + 1) :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by rw [Finset.card_range])
        _ = J * (v / s0 + 1) := by simp [J]
    have hadd_le : Block.card + Endpoints.card ≤ 3 * s0 := by
      have hmul : J * (v / s0) < s0 := by
        have h1 : (J * (v / s0)) * s0 ≤ J * v := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left J (Nat.div_mul_le_self v s0)
        nlinarith only [h1, hs0_sq_gt]
      have hB : Block.card = s0 := Finset.card_range s0
      nlinarith only [hmul, hB, hEnd_card, hJ_le_s0]
    have hA_le : A.card ≤ S'.card * P.card + 3 * s0 := by
      calc A.card ≤ A0.card + (Block ∪ Endpoints).card := Finset.card_union_le _ _
        _ ≤ A0.card + (Block.card + Endpoints.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ S'.card * P.card + 3 * s0 := Nat.add_le_add hA0_card hadd_le
    -- Convert to ℝ: s0 ≤ 2 * √(J * v)
    have hs0_real : (s0 : ℝ) ≤ 2 * Real.sqrt ((J : ℝ) * (v : ℝ)) := by
      have h1 : (Nat.sqrt (J * v) : ℝ) ≤ Real.sqrt ((J : ℝ) * (v : ℝ)) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        apply Real.sqrt_le_sqrt
        have hsq : Nat.sqrt (J * v) * Nat.sqrt (J * v) ≤ J * v := Nat.sqrt_le (J * v)
        have : (Nat.sqrt (J * v) : ℝ) ^ 2 = ((Nat.sqrt (J * v) * Nat.sqrt (J * v) : ℕ) : ℝ) := by push_cast; ring
        rw [this]; exact_mod_cast hsq
      have h1_le : (1 : ℝ) ≤ Real.sqrt ((J : ℝ) * (v : ℝ)) := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        have : 1 ≤ J * v := by nlinarith
        exact_mod_cast this
      have hs0' : (s0 : ℝ) = (Nat.sqrt (J * v) : ℝ) + 1 := by simp [s0]
      linarith
    have hsqrt_N1 : Real.sqrt ((N + 1 : ℕ) : ℝ) = Real.sqrt (n' : ℝ) * Real.sqrt (v : ℝ) := by
      rw [hN1, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg n')]
    have hsn_pos : 0 < Real.sqrt (n' : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hv_pos_nat : 0 < v := by omega
    have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hv_pos_nat)
    rw [hsqrt_N1, div_le_iff₀ (mul_pos hsn_pos hsv_pos)]
    have hpart1 : (S'.card : ℝ) * (P.card : ℝ) ≤
        (1 + γ) * ((S'.card : ℝ) / Real.sqrt (n' : ℝ)) * (Real.sqrt (n' : ℝ) * Real.sqrt (v : ℝ)) := by
      calc (S'.card : ℝ) * (P.card : ℝ)
          ≤ (S'.card : ℝ) * ((1 + γ) * Real.sqrt (v : ℝ)) :=
            mul_le_mul_of_nonneg_left hP_card (Nat.cast_nonneg _)
        _ = (1 + γ) * ((S'.card : ℝ) / Real.sqrt (n' : ℝ)) * (Real.sqrt (n' : ℝ) * Real.sqrt (v : ℝ)) := by
            field_simp [hsn_pos.ne']
    have hpart2 : (3 * s0 : ℝ) ≤
        6 * Real.sqrt (2 * ((E'.card : ℝ) / (n' : ℝ)) + 1 / (n' : ℝ)) * (Real.sqrt (n' : ℝ) * Real.sqrt (v : ℝ)) := by
      have hJ_r : (J : ℝ) ≤ 2 * (E'.card : ℝ) + 1 := by exact_mod_cast hJ_le_2H
      have hprod_sqrt : Real.sqrt (2 * ((E'.card : ℝ) / (n' : ℝ)) + 1 / (n' : ℝ)) *
          (Real.sqrt (n' : ℝ) * Real.sqrt (v : ℝ)) = Real.sqrt ((2 * (E'.card : ℝ) + 1) * (v : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [show (n' : ℝ) ≠ 0 by positivity]
      rw [mul_assoc, hprod_sqrt]
      have hsqrt_le : Real.sqrt ((J : ℝ) * (v : ℝ)) ≤ Real.sqrt ((2 * (E'.card : ℝ) + 1) * (v : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hJ_r (Nat.cast_nonneg v))
      linarith
    have hA_r : (A.card : ℝ) ≤ (S'.card : ℝ) * (P.card : ℝ) + 3 * (s0 : ℝ) := by exact_mod_cast hA_le
    linarith

end SparseRulers.Patching

end



/-!
# Section 2: Lifted Erdős–Turán Parabola, LP-Weighted Sampling, and Hyperplane Labeling

Formalizes the optimal `(R = 7/2, a = 5/4, M = 120)` construction:
- Baseline `B ⊆ [n] × ZMod p` (`n = 420 * m`, parabola on `[150 * m, 420 * m)`, full fiber at `0`).
- Exact ticket-count inequality `120 * (H_D + 8 * R_max) ≥ 1200296 * p * ell` from `Weights.lp_bound`.
- Finite-sum Chebyshev + Markov averaging over `Ω := Fin k → Fin T` yielding a realization
  whose omitted target fraction is `≤ 10 ^ (-20)`.
- Application of Lemma 2 (`simultaneous_hyperplane_cover`) to enlarge the label group to
  `G = ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)` with `σ ≤ 1.70875` and `δ ≤ 10 ^ (-20)`.
-/

noncomputable section

open scoped BigOperators
open SparseRulers.Weights SparseRulers.HyperplaneCover SparseRulers.FiniteProb SparseRulers.CarryFolding

namespace SparseRulers.ParabolaSampling

section Construction

open Classical

/-- Parameters for primes `q ≥ 10^40`, `p ≥ 10^40 * q^2`. -/
def sParam (p : ℕ) : ℕ := 1 + p / (M * scale)
def mParam (p : ℕ) : ℕ := scale * sParam p
def nParam (p : ℕ) : ℕ := N * mParam p
def ellParam (q : ℕ) : ℕ := q ^ 2
def kParam (q p : ℕ) : ℕ := kTot * sParam p * q

/-- Baseline mark set `B = ({0} × ZMod p) ∪ {(j, j^2 mod p) : 150*m ≤ j < 420*m}`. -/
def baseline (p : ℕ) [NeZero p] : Finset (ℕ × ZMod p) :=
  ({0} ×ˢ (Finset.univ : Finset (ZMod p))) ∪
    ((Finset.Ico (idxA * mParam p) (nParam p)).image fun j => (j, ((j : ZMod p) ^ 2)))

/-- Height-dependent ticket weight `t_j`. -/
def tWeight (q p j : ℕ) : ℕ :=
  ellParam q * w (j / mParam p) + extraCoeff * mParam p * (if j < ellParam q then 1 else 0)

/-- Maximum tickets at a single position. -/
def rMax (q p : ℕ) : ℕ :=
  wMax * ellParam q + extraCoeff * mParam p

/-- Total tickets `T = kTot * m * p * ell`. -/
def totalTickets (q p : ℕ) : ℕ :=
  kTot * mParam p * p * ellParam q

/-- Interior targets `(d, a)`: `d + ell ≤ n` and `¬ (p ∣ d)` (which implies `1 ≤ d`). -/
def isInterior (q p d : ℕ) : Prop :=
  d + ellParam q ≤ nParam p ∧ ¬ (p ∣ d)

lemma mParam_bounds (p : ℕ) : p ≤ M * mParam p ∧ M * mParam p ≤ p + M * scale := by
  unfold mParam sParam
  have hpos : 0 < M * scale := by decide
  have h1 : p < (1 + p / (M * scale)) * (M * scale) := by
    have := Nat.lt_div_mul_add (a := p) (b := M * scale) hpos
    linarith
  have h2 : (p / (M * scale)) * (M * scale) ≤ p := Nat.div_mul_le_self p (M * scale)
  have hmul : M * (scale * (1 + p / (M * scale))) = (1 + p / (M * scale)) * (M * scale) := by ring
  rw [hmul]
  constructor
  · omega
  · have : (1 + p / (M * scale)) * (M * scale) = (p / (M * scale)) * (M * scale) + M * scale := by ring
    omega

lemma baseline_card_le (p : ℕ) [NeZero p] :
    (baseline p).card ≤ p + (N - idxA) * mParam p := by
  classical
  unfold baseline nParam
  calc (baseline p).card
      ≤ ({0} ×ˢ (Finset.univ : Finset (ZMod p))).card +
        ((Finset.Ico (idxA * mParam p) (N * mParam p)).image _).card := Finset.card_union_le _ _
    _ ≤ p + (Finset.Ico (idxA * mParam p) (N * mParam p)).card := by
        have h1 : ({0} ×ˢ (Finset.univ : Finset (ZMod p))).card = p := by
          simp [ZMod.card]
        rw [h1]
        exact Nat.add_le_add_left Finset.card_image_le p
    _ = p + (N - idxA) * mParam p := by
        rw [Nat.card_Ico, Nat.mul_sub_right_distrib]

/-- Every interior target `(d, a)` is represented in `B - B`. -/
lemma interior_in_baseline_diff (q p : ℕ) [Fact p.Prime] (hq1 : 1 ≤ q) (hp3 : 3 ≤ p)
    (d : ℕ) (a : ZMod p) (hd : isInterior q p d) :
    ∃ b1 ∈ baseline p, ∃ b2 ∈ baseline p, b2.1 + d = b1.1 ∧ b1.2 - b2.2 = a := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hell_pos : 1 ≤ ellParam q := by unfold ellParam; nlinarith
  have hd_lt_n : d < nParam p := by have := hd.1; omega
  by_cases hge : idxA * mParam p ≤ d
  · -- Use parabola mark at d and zero-fiber mark at (0, d^2 - a)
    refine ⟨(d, (d : ZMod p) ^ 2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hge, hd_lt_n⟩)),
      (0, (d : ZMod p) ^ 2 - a),
      Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_univ _⟩),
      by omega, by ring⟩
  · -- d < 150 * m: lower indices [150*m, 150*m + p) ⊆ [150*m, 420*m - d) form a complete residue system!
    have hd_lt_a : d < idxA * mParam p := Nat.lt_of_not_ge hge
    have hp_le : p ≤ M * mParam p := (mParam_bounds p).1
    have h2d_ne : (2 * (d : ZMod p)) ≠ 0 := by
      intro h0
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h2
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        have hle := Nat.le_of_dvd (by decide) hdvd
        omega
      have hd0 : (d : ZMod p) = 0 := (mul_eq_zero.mp h0).resolve_left h2_ne
      exact hd.2 ((ZMod.natCast_eq_zero_iff d p).mp hd0)
    let j0 : ZMod p := (a - (d : ZMod p) ^ 2) / (2 * (d : ZMod p))
    -- Pick unique j ∈ [idxA * m, idxA * m + p) with (j : ZMod p) = j0
    let shift : ZMod p := j0 - ((idxA * mParam p : ℕ) : ZMod p)
    let j : ℕ := idxA * mParam p + shift.val
    have hj_ge : idxA * mParam p ≤ j := Nat.le_add_right _ _
    have hj_lt_bound : j + d < nParam p := by
      have hs_lt : shift.val < p := ZMod.val_lt shift
      have hN : N = idxA + idxA + M := by decide
      have hj_eq : j = idxA * mParam p + shift.val := rfl
      unfold nParam
      rw [hN, hj_eq]; nlinarith
    have hj_lt_n : j < nParam p := by omega
    have hj_mod : (j : ZMod p) = j0 := by
      simp only [j, Nat.cast_add, ZMod.natCast_zmod_val, shift]
      ring
    refine ⟨(j + d, ((j + d : ℕ) : ZMod p) ^ 2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, hj_lt_bound⟩)),
      (j, (j : ZMod p) ^ 2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hj_ge, hj_lt_n⟩)),
      rfl, ?_⟩
    rw [Nat.cast_add]
    have hdiff : ((j : ZMod p) + (d : ZMod p)) ^ 2 - (j : ZMod p) ^ 2 =
        (2 * (d : ZMod p)) * (j : ZMod p) + (d : ZMod p) ^ 2 := by ring
    rw [hdiff, hj_mod]
    simp only [j0]
    rw [mul_div_cancel₀ _ h2d_ne]
    ring

/-- Exact total ticket count `∑_{y ∈ [n] × ZMod p} tWeight q p y.1 = totalTickets q p`. -/
lemma sum_tWeight_eq (q p : ℕ) [NeZero p] (hell : ellParam q ≤ nParam p) :
    (Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p))).sum (fun y => tWeight q p y.1) =
      totalTickets q p := by
  classical
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [← Finset.mul_sum]
  -- Split tWeight into the two sums over Finset.range (nParam p)
  have hsum_j : (Finset.range (nParam p)).sum (tWeight q p) = kTot * mParam p * ellParam q := by
    unfold tWeight
    rw [Finset.sum_add_distrib]
    have h1 : (Finset.range (nParam p)).sum (fun j => ellParam q * w (j / mParam p)) =
        ellParam q * (mParam p * sumW) := by
      rw [← Finset.mul_sum]
      apply congrArg (ellParam q * ·)
      -- Group Finset.range (N * m) into N bins of size m
      have hbin : (Finset.range (N * mParam p)).sum (fun j => w (j / mParam p)) =
          (Finset.range N).sum (fun i => mParam p * w i) := by
        let e : Fin N × Fin (mParam p) ≃ Fin (N * mParam p) := finProdFinEquiv
        have hm_pos : 0 < mParam p := by
          change 0 < scale * (1 + p / (M * scale))
          unfold scale
          positivity
        rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        rw [← Fintype.sum_equiv e (fun ij => w ((e ij).1 / mParam p)) (fun x => w (x.1 / mParam p)) (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconst : ∀ r : Fin (mParam p), w ((e (i, r)).1 / mParam p) = w i.1 := by
          intro r
          have hval : (e (i, r)).1 = mParam p * i.1 + r.1 := by
            simp [e, finProdFinEquiv, mul_comm, add_comm]
          rw [hval, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt r.2, add_zero]
        simp [hconst]
      unfold nParam
      rw [hbin, ← Finset.mul_sum, sum_w_eq]
    have h2 : (Finset.range (nParam p)).sum (fun j => extraCoeff * mParam p * (if j < ellParam q then 1 else 0)) =
        extraCoeff * mParam p * ellParam q := by
      rw [← Finset.mul_sum]
      have hfilt : (Finset.range (nParam p)).sum (fun j => if j < ellParam q then 1 else 0) = ellParam q := by
        rw [← Finset.sum_filter]
        have hf : (Finset.range (nParam p)).filter (fun j => j < ellParam q) = Finset.range (ellParam q) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf]; simp
      rw [hfilt]
    rw [h1, h2]
    have hk : sumW + extraCoeff = kTot := by decide
    have : ellParam q * (mParam p * sumW) + extraCoeff * mParam p * ellParam q =
        (sumW + extraCoeff) * mParam p * ellParam q := by ring
    rw [this, hk]
  rw [hsum_j]
  unfold totalTickets
  ring

/-- Helper: at most `5` natural numbers `j < nParam p` can lie in a fixed residue class mod `p`
(since `nParam p = 420 * m ≤ 4 * p` for `p ≥ 10^10`). -/
lemma card_residue_lt_n_le_five (p : ℕ) (hp : 10 ^ 10 ≤ p) (r0 : ZMod p) :
    ((Finset.range (nParam p)).filter (fun j : ℕ => (j : ZMod p) = r0)).card ≤ 5 := by
  classical
  haveI : NeZero p := ⟨by omega⟩
  have hn_lt : nParam p < 5 * p := by
    have h2 := (mParam_bounds p).2
    unfold nParam N M scale at *
    omega
  have hsub : (Finset.range (nParam p)).filter (fun j : ℕ => (j : ZMod p) = r0) ⊆
      (Finset.range 5).image (fun q0 : ℕ => q0 * p + r0.val) := by
    intro j hj
    have hj_lt : j < nParam p := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj_mod : (j : ZMod p) = r0 := (Finset.mem_filter.mp hj).2
    have hrem : j % p = r0.val := by
      have := congrArg ZMod.val hj_mod
      rwa [ZMod.val_natCast] at this
    have hq_lt : j / p < 5 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
      omega
    refine Finset.mem_image.mpr ⟨j / p, Finset.mem_range.mpr hq_lt, ?_⟩
    rw [← hrem, Nat.div_add_mod' j p]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

/-- Exact bin-shift sum identity for Section 2.1:
For `d = i * m + r` (`0 ≤ r < m`), shifting bins `[0, N)` by `+d` and `-d` yields
`(m - r) * S 0 i + r * S 1 i`. -/
lemma bin_shift_sum (p d : ℕ) (_hd : d < nParam p) :
    (Finset.range (nParam p)).sum (fun j =>
      w (j / mParam p) * ((if idxA * mParam p ≤ j + d ∧ j + d < nParam p then 1 else 0) +
                   (if idxA * mParam p + d ≤ j then 1 else 0))) =
      (mParam p - d % mParam p) * S 0 (d / mParam p) + (d % mParam p) * S 1 (d / mParam p) := by
  set m := mParam p
  set i := d / m
  set r := d % m
  have hm_pos : 0 < m := by
    change 0 < scale * (1 + p / (M * scale))
    unfold scale
    positivity
  have hr_lt : r < m := Nat.mod_lt d hm_pos
  have hd_eq : d = i * m + r := (Nat.div_add_mod' d m).symm
  -- Rewrite sum over Finset.range (N * m) as double sum over u < N and t < m (j = u * m + t)
  have hdouble : ∀ f : ℕ → ℕ,
      (Finset.range (nParam p)).sum f =
        (Finset.range N).sum (fun u => (Finset.range m).sum (fun t => f (u * m + t))) := by
    intro f
    unfold nParam
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    rw [← Fintype.sum_equiv finProdFinEquiv (fun ut => f (finProdFinEquiv ut).1) (fun x => f x.1) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    simp [finProdFinEquiv, m]; ring
  rw [hdouble]
  -- Simplify each inner sum over t ∈ Finset.range m
  have hinner : ∀ u ∈ Finset.range N,
      (Finset.range m).sum (fun t =>
        w ((u * m + t) / m) *
          ((if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) +
           (if idxA * m + d ≤ u * m + t then 1 else 0))) =
      w u * ((m - r) * (bIndicator ((u : ℤ) + (i : ℤ) + 0) + bIndicator ((u : ℤ) - (i : ℤ) - 0)) +
             r * (bIndicator ((u : ℤ) + (i : ℤ) + 1) + bIndicator ((u : ℤ) - (i : ℤ) - 1))) := by
    intro u hu
    have hdiv : ∀ t ∈ Finset.range m, w ((u * m + t) / m) = w u := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [mul_comm u m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt ht', add_zero]
    have h1 : (Finset.range m).sum (fun t =>
        w ((u * m + t) / m) *
          ((if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) +
           (if idxA * m + d ≤ u * m + t then 1 else 0))) =
        w u * ((Finset.range m).sum (fun t => if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) +
               (Finset.range m).sum (fun t => if idxA * m + d ≤ u * m + t then 1 else 0)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hdiv t ht]
    rw [h1]
    apply congrArg (w u * ·)
    -- Split first sum at t < m - r vs t ≥ m - r
    have hup : (Finset.range m).sum (fun t => if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) =
        (m - r) * bIndicator ((u : ℤ) + (i : ℤ) + 0) + r * bIndicator ((u : ℤ) + (i : ℤ) + 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun t => t < m - r)]
      have hA : ((Finset.range m).filter (fun t => t < m - r)).sum
          (fun t => if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) =
          (m - r) * bIndicator ((u : ℤ) + (i : ℤ) + 0) := by
        have hconst : ∀ t ∈ (Finset.range m).filter (fun t => t < m - r),
            (if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) =
              bIndicator ((u : ℤ) + (i : ℤ) + 0) := by
          intro t ht
          have ht1 : t < m - r := (Finset.mem_filter.mp ht).2
          have hsum_eq : u * m + t + d = (u + i) * m + (t + r) := by rw [hd_eq]; ring
          have htr : t + r < m := by omega
          unfold bIndicator nParam
          have hlo : (idxA * m ≤ (u + i) * m + (t + r)) ↔ (idxA ≤ u + i) := by
            constructor <;> intro h <;> nlinarith only [hm_pos, htr, h]
          have hhi : ((u + i) * m + (t + r) < N * m) ↔ (u + i < N) := by
            constructor <;> intro h <;> nlinarith only [hm_pos, htr, h]
          rw [hsum_eq]
          by_cases hcond : idxA ≤ u + i ∧ u + i < N
          · rw [if_pos ⟨hlo.mpr hcond.1, hhi.mpr hcond.2⟩, if_pos ⟨by omega, by omega⟩]
          · rw [if_neg (fun h => hcond ⟨hlo.mp h.1, hhi.mp h.2⟩), if_neg (fun h => hcond ⟨by omega, by omega⟩)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hfilt : (Finset.range m).filter (fun t => t < m - r) = Finset.range (m - r) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, Finset.card_range]
      have hB : ((Finset.range m).filter (fun t => ¬ t < m - r)).sum
          (fun t => if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) =
          r * bIndicator ((u : ℤ) + (i : ℤ) + 1) := by
        have hconst : ∀ t ∈ (Finset.range m).filter (fun t => ¬ t < m - r),
            (if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) =
              bIndicator ((u : ℤ) + (i : ℤ) + 1) := by
          intro t ht
          have ht0 : t < m := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          have ht1 : m - r ≤ t := Nat.le_of_not_lt (Finset.mem_filter.mp ht).2
          have hsum_eq : u * m + t + d = (u + i + 1) * m + (t + r - m) := by
            rw [hd_eq]; zify [show m ≤ t + r by omega]; ring
          have htr : t + r - m < m := by omega
          unfold bIndicator nParam
          have hlo : (idxA * m ≤ (u + i + 1) * m + (t + r - m)) ↔ (idxA ≤ u + i + 1) := by
            constructor <;> intro h <;> nlinarith only [hm_pos, htr, h]
          have hhi : ((u + i + 1) * m + (t + r - m) < N * m) ↔ (u + i + 1 < N) := by
            constructor <;> intro h <;> nlinarith only [hm_pos, htr, h]
          rw [hsum_eq]
          by_cases hcond : idxA ≤ u + i + 1 ∧ u + i + 1 < N
          · rw [if_pos ⟨hlo.mpr hcond.1, hhi.mpr hcond.2⟩, if_pos ⟨by omega, by omega⟩]
          · rw [if_neg (fun h => hcond ⟨hlo.mp h.1, hhi.mp h.2⟩), if_neg (fun h => hcond ⟨by omega, by omega⟩)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hcard : ((Finset.range m).filter (fun t => ¬ t < m - r)).card = r := by
          have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range m) (p := fun t => t < m - r)
          have hfilt : (Finset.range m).filter (fun t => t < m - r) = Finset.range (m - r) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt, Finset.card_range, Finset.card_range] at hsum
          omega
        rw [hcard]
      rw [hA, hB]
    -- Split second sum at t ≥ r vs t < r
    have hdn : (Finset.range m).sum (fun t => if idxA * m + d ≤ u * m + t then 1 else 0) =
        (m - r) * bIndicator ((u : ℤ) - (i : ℤ) - 0) + r * bIndicator ((u : ℤ) - (i : ℤ) - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun t => r ≤ t)]
      have hA : ((Finset.range m).filter (fun t => r ≤ t)).sum
          (fun t => if idxA * m + d ≤ u * m + t then 1 else 0) =
          (m - r) * bIndicator ((u : ℤ) - (i : ℤ) - 0) := by
        have hconst : ∀ t ∈ (Finset.range m).filter (fun t => r ≤ t),
            (if idxA * m + d ≤ u * m + t then 1 else 0) = bIndicator ((u : ℤ) - (i : ℤ) - 0) := by
          intro t ht
          have ht0 : t < m := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          have ht1 : r ≤ t := (Finset.mem_filter.mp ht).2
          have hu_lt : u < N := Finset.mem_range.mp hu
          unfold bIndicator
          have hiff : (idxA * m + d ≤ u * m + t) ↔ ((idxA : ℤ) ≤ (u : ℤ) - (i : ℤ) - 0 ∧ (u : ℤ) - (i : ℤ) - 0 < (N : ℤ)) := by
            rw [hd_eq]
            constructor
            · intro h
              have hle : idxA + i ≤ u := by nlinarith only [hm_pos, ht0, ht1, h]
              have hu_z : (u : ℤ) < (N : ℤ) := by exact_mod_cast hu_lt
              have hi_nn : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
              exact ⟨by omega, by linarith⟩
            · intro ⟨h1, _⟩
              have h1' : idxA + i ≤ u := by omega
              nlinarith only [hm_pos, ht1, h1']
          by_cases hc : idxA * m + d ≤ u * m + t
          · rw [if_pos hc, if_pos (hiff.mp hc)]
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hcard : ((Finset.range m).filter (fun t => r ≤ t)).card = m - r := by
          have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range m) (p := fun t => t < r)
          have hfilt1 : (Finset.range m).filter (fun t => t < r) = Finset.range r := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
          have hfilt2 : (Finset.range m).filter (fun t => ¬ t < r) = (Finset.range m).filter (fun t => r ≤ t) := by
            ext t; simp only [Finset.mem_filter, not_lt]
          rw [hfilt1, hfilt2, Finset.card_range, Finset.card_range] at hsum
          omega
        rw [hcard]
      have hB : ((Finset.range m).filter (fun t => ¬ r ≤ t)).sum
          (fun t => if idxA * m + d ≤ u * m + t then 1 else 0) =
          r * bIndicator ((u : ℤ) - (i : ℤ) - 1) := by
        have hconst : ∀ t ∈ (Finset.range m).filter (fun t => ¬ r ≤ t),
            (if idxA * m + d ≤ u * m + t then 1 else 0) = bIndicator ((u : ℤ) - (i : ℤ) - 1) := by
          intro t ht
          have ht1 : t < r := Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2
          have hu_lt : u < N := Finset.mem_range.mp hu
          unfold bIndicator
          have hiff : (idxA * m + d ≤ u * m + t) ↔ ((idxA : ℤ) ≤ (u : ℤ) - (i : ℤ) - 1 ∧ (u : ℤ) - (i : ℤ) - 1 < (N : ℤ)) := by
            rw [hd_eq]
            constructor
            · intro h
              have hle : idxA + i + 1 ≤ u := by nlinarith only [hm_pos, ht1, hr_lt, h]
              have hu_z : (u : ℤ) < (N : ℤ) := by exact_mod_cast hu_lt
              have hi_nn : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
              exact ⟨by omega, by linarith⟩
            · intro ⟨h1, _⟩
              have h1' : idxA + i + 1 ≤ u := by omega
              nlinarith only [hm_pos, ht1, hr_lt, h1']
          by_cases hc : idxA * m + d ≤ u * m + t
          · rw [if_pos hc, if_pos (hiff.mp hc)]
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hfilt : (Finset.range m).filter (fun t => ¬ r ≤ t) = Finset.range r := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range, not_le]
          exact ⟨fun h => h.2, fun h => ⟨lt_trans h hr_lt, h⟩⟩
        rw [hfilt, Finset.card_range]
      rw [hA, hB]
    rw [hup, hdn]; ring
  rw [Finset.sum_congr rfl hinner]
  unfold S
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Nat.cast_zero, Nat.cast_one]
  ring

/-- Eligible partner positions `y ∈ [n] × ZMod p` for target `D = (d, a)`. -/
def eligiblePos (p d : ℕ) [NeZero p] (a : ZMod p) : Finset (ℕ × ZMod p) :=
  (Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p))).filter fun y =>
    ∃ b ∈ baseline p, (y.1 + d = b.1 ∧ b.2 - y.2 = a) ∨ (b.1 + d = y.1 ∧ y.2 - b.2 = a)

private abbrev E0Set (p d : ℕ) [NeZero p] : Finset (ℕ × ZMod p) :=
  ({d} : Finset ℕ) ×ˢ (Finset.univ : Finset (ZMod p))

private abbrev JupSet (p d : ℕ) : Finset ℕ :=
  (Finset.range (nParam p)).filter (fun j => idxA * mParam p ≤ j + d ∧ j + d < nParam p)

private abbrev JdnSet (p d : ℕ) : Finset ℕ :=
  (Finset.range (nParam p)).filter (fun j => idxA * mParam p + d ≤ j)

private abbrev EupSet (p d : ℕ) [NeZero p] (a : ZMod p) : Finset (ℕ × ZMod p) :=
  (JupSet p d).image (fun j => (j, ((j + d : ℕ) : ZMod p) ^ 2 - a))

private abbrev EdnSet (p d : ℕ) [NeZero p] (a : ZMod p) : Finset (ℕ × ZMod p) :=
  (JdnSet p d).image (fun j => (j, ((j - d : ℕ) : ZMod p) ^ 2 + a))

private lemma eligiblePos_subsets (q p : ℕ) [Fact p.Prime]
    (d : ℕ) (a : ZMod p) (hd_lt_n : d < nParam p) :
    E0Set p d ⊆ eligiblePos p d a ∧
    EupSet p d a ⊆ eligiblePos p d a ∧
    EdnSet p d a ⊆ eligiblePos p d a ∧
    (∀ y ∈ Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p)), tWeight q p y.1 ≤ rMax q p) := by
  have hm_pos : 0 < mParam p := by
    change 0 < scale * (1 + p / (M * scale))
    unfold scale
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨j, z⟩ hmem
    have hj : j = d := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1
    subst hj
    unfold eligiblePos
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd_lt_n, Finset.mem_univ z⟩,
      (0, z - a), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_univ _⟩),
      Or.inr ⟨by omega, by ring⟩⟩
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hj1 := Finset.mem_filter.mp hj
    unfold eligiblePos
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj1.1, Finset.mem_univ _⟩,
      (j + d, ((j + d : ℕ) : ZMod p) ^ 2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr hj1.2)),
      Or.inl ⟨rfl, by ring⟩⟩
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hj1 := Finset.mem_filter.mp hj
    have hj_lt : j < nParam p := Finset.mem_range.mp hj1.1
    unfold eligiblePos
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj1.1, Finset.mem_univ _⟩,
      (j - d, ((j - d : ℕ) : ZMod p) ^ 2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)),
      Or.inr ⟨by omega, by ring⟩⟩
  · intro y hy
    have hy1 : y.1 < nParam p := Finset.mem_range.mp (Finset.mem_product.mp hy).1
    have hdiv : y.1 / mParam p < N := by
      rw [Nat.div_lt_iff_lt_mul hm_pos]
      simpa [nParam, mul_comm] using hy1
    have hw := w_le_max (y.1 / mParam p) hdiv
    unfold tWeight rMax
    have hif : (if y.1 < ellParam q then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h1 : ellParam q * w (y.1 / mParam p) ≤ wMax * ellParam q := by
      rw [mul_comm (ellParam q)]; exact Nat.mul_le_mul_right _ hw
    have h2 : extraCoeff * mParam p * (if y.1 < ellParam q then 1 else 0) ≤ extraCoeff * mParam p := by
      calc extraCoeff * mParam p * (if y.1 < ellParam q then 1 else 0)
          ≤ extraCoeff * mParam p * 1 := Nat.mul_le_mul_left _ hif
        _ = extraCoeff * mParam p := mul_one _
    omega

private lemma eligiblePos_overlaps (p : ℕ) [Fact p.Prime]
    (hp10 : 10 ^ 10 ≤ p) (d : ℕ) (a : ZMod p) (hd_ndvd : ¬ (p ∣ d)) :
    (E0Set p d ∩ EupSet p d a).card ≤ 1 ∧
    (E0Set p d ∩ EdnSet p d a).card ≤ 1 ∧
    (EupSet p d a ∩ EdnSet p d a).card ≤ 5 := by
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.card_le_one.mpr fun y1 hy1 y2 hy2 => ?_
    have h1a : y1.1 = d := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hy1).1).1
    have h2a : y2.1 = d := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hy2).1).1
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy1).2
    obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy2).2
    dsimp only at h1a h2a; subst h1a; subst h2a; rfl
  · refine Finset.card_le_one.mpr fun y1 hy1 y2 hy2 => ?_
    have h1a : y1.1 = d := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hy1).1).1
    have h2a : y2.1 = d := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hy2).1).1
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy1).2
    obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy2).2
    dsimp only at h1a h2a; subst h1a; subst h2a; rfl
  · have h4d_ne : (4 * (d : ZMod p)) ≠ 0 := by
      intro h0
      have h4_ne : (4 : ZMod p) ≠ 0 := by
        intro h4
        have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h4)
        have := Nat.le_of_dvd (by decide) hdvd; omega
      have hd0 := (mul_eq_zero.mp h0).resolve_left h4_ne
      exact hd_ndvd ((ZMod.natCast_eq_zero_iff d p).mp hd0)
    let r0 : ZMod p := (2 * a) / (4 * (d : ZMod p))
    have hinj : Set.InjOn Prod.fst ((EupSet p d a ∩ EdnSet p d a : Finset (ℕ × ZMod p)) : Set (ℕ × ZMod p)) := by
      intro y1 hy1 y2 hy2 hfst
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy1).1
      obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy2).1
      dsimp only at hfst; subst hfst; rfl
    have hmaps : (EupSet p d a ∩ EdnSet p d a).image Prod.fst ⊆
        (Finset.range (nParam p)).filter (fun j => (j : ZMod p) = r0) := by
      intro j hj
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨j1, hj1, hEq1⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
      obtain ⟨j2, hj2, hEq2⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
      have hj12 : j1 = j2 := (congrArg Prod.fst hEq1).trans (congrArg Prod.fst hEq2).symm
      subst hj12
      have hy1 : y.1 = j1 := (congrArg Prod.fst hEq1).symm
      rw [hy1]
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj1).1, ?_⟩
      have hz := (congrArg Prod.snd hEq1).trans (congrArg Prod.snd hEq2).symm
      have hj_ge_d : d ≤ j1 := by
        have := (Finset.mem_filter.mp hj2).2; omega
      have hcast : ((j1 - d : ℕ) : ZMod p) = (j1 : ZMod p) - (d : ZMod p) := Nat.cast_sub hj_ge_d
      rw [Nat.cast_add, hcast] at hz
      have hlin : (4 * (d : ZMod p)) * (j1 : ZMod p) = 2 * a := by linear_combination hz
      simp only [r0]
      rw [← hlin, mul_div_cancel_left₀ _ h4d_ne]
    calc (EupSet p d a ∩ EdnSet p d a).card
        = ((EupSet p d a ∩ EdnSet p d a).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range (nParam p)).filter (fun j : ℕ => (j : ZMod p) = r0)).card := Finset.card_le_card hmaps
      _ ≤ 5 := card_residue_lt_n_le_five p hp10 r0

private lemma eligiblePos_IE_overlap (q p : ℕ) [Fact p.Prime]
    (hp10 : 10 ^ 10 ≤ p) (d : ℕ) (a : ZMod p) (hd_lt_n : d < nParam p) (hd_ndvd : ¬ (p ∣ d)) :
    (E0Set p d).sum (fun y => tWeight q p y.1) +
      (EupSet p d a).sum (fun y => tWeight q p y.1) +
      (EdnSet p d a).sum (fun y => tWeight q p y.1) ≤
      (eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p := by
  obtain ⟨hE0_sub, hEup_sub, hEdn_sub, ht_le⟩ := eligiblePos_subsets q p d a hd_lt_n
  obtain ⟨hI1, hI2, hI3⟩ := eligiblePos_overlaps p hp10 d a hd_ndvd
  have hIE : (E0Set p d).sum (fun y => tWeight q p y.1) +
      (EupSet p d a).sum (fun y => tWeight q p y.1) +
      (EdnSet p d a).sum (fun y => tWeight q p y.1) ≤
      (eligiblePos p d a).sum (fun y => tWeight q p y.1) +
        (E0Set p d ∩ EupSet p d a).sum (fun y => tWeight q p y.1) +
        (E0Set p d ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) +
        (EupSet p d a ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) := by
    have h1 := Finset.sum_union_inter (s₁ := E0Set p d) (s₂ := EupSet p d a) (f := fun y => tWeight q p y.1)
    have h2 := Finset.sum_union_inter (s₁ := E0Set p d ∪ EupSet p d a) (s₂ := EdnSet p d a) (f := fun y => tWeight q p y.1)
    have hsub_u : E0Set p d ∪ EupSet p d a ∪ EdnSet p d a ⊆ eligiblePos p d a :=
      Finset.union_subset (Finset.union_subset hE0_sub hEup_sub) hEdn_sub
    have hle_u : (E0Set p d ∪ EupSet p d a ∪ EdnSet p d a).sum (fun y => tWeight q p y.1) ≤
        (eligiblePos p d a).sum (fun y => tWeight q p y.1) :=
      Finset.sum_le_sum_of_subset hsub_u
    have hsub_i : (E0Set p d ∪ EupSet p d a) ∩ EdnSet p d a ⊆
        (E0Set p d ∩ EdnSet p d a) ∪ (EupSet p d a ∩ EdnSet p d a) := by
      intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
      rcases hx.1 with h | h
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr ⟨h, hx.2⟩
    have hle_i : ((E0Set p d ∪ EupSet p d a) ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) ≤
        (E0Set p d ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) +
        (EupSet p d a ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) := by
      have hu2 := Finset.sum_union_inter (s₁ := E0Set p d ∩ EdnSet p d a)
        (s₂ := EupSet p d a ∩ EdnSet p d a) (f := fun y => tWeight q p y.1)
      have hsub2 : ((E0Set p d ∪ EupSet p d a) ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) ≤
          ((E0Set p d ∩ EdnSet p d a) ∪ (EupSet p d a ∩ EdnSet p d a)).sum (fun y => tWeight q p y.1) :=
        Finset.sum_le_sum_of_subset hsub_i
      omega
    omega
  have hbnd : ∀ S : Finset (ℕ × ZMod p), S ⊆ eligiblePos p d a →
      S.sum (fun y => tWeight q p y.1) ≤ S.card * rMax q p := by
    intro S hS
    calc S.sum (fun y => tWeight q p y.1)
        ≤ S.sum (fun _ => rMax q p) := Finset.sum_le_sum fun y hy =>
          ht_le y (Finset.mem_filter.mp (hS hy)).1
      _ = S.card * rMax q p := by simp
  have h1' : (E0Set p d ∩ EupSet p d a).sum (fun y => tWeight q p y.1) ≤ 1 * rMax q p :=
    (hbnd _ (Finset.inter_subset_left.trans hE0_sub)).trans (Nat.mul_le_mul_right _ hI1)
  have h2' : (E0Set p d ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) ≤ 1 * rMax q p :=
    (hbnd _ (Finset.inter_subset_left.trans hE0_sub)).trans (Nat.mul_le_mul_right _ hI2)
  have h3' : (EupSet p d a ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) ≤ 5 * rMax q p :=
    (hbnd _ (Finset.inter_subset_left.trans hEup_sub)).trans (Nat.mul_le_mul_right _ hI3)
  omega

private lemma hextra_card_ge (q p d : ℕ) (hd_le : d + ellParam q ≤ nParam p) :
    ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) ≤
      ((JupSet p d).filter (fun j => j < ellParam q)).card := by
  unfold bIndicator
  split_ifs with hb
  · rw [mul_one]
    have hi_ge : idxA ≤ d / mParam p := by omega
    have hd_ge : idxA * mParam p ≤ d :=
      le_trans (Nat.mul_le_mul_right (mParam p) hi_ge) (Nat.div_mul_le_self d (mParam p))
    have hsub : Finset.range (ellParam q) ⊆ (JupSet p d).filter (fun j => j < ellParam q) := by
      intro j hj
      have hj' : j < ellParam q := Finset.mem_range.mp hj
      have hj_lt : j < nParam p := by omega
      have h1 : idxA * mParam p ≤ j + d := by omega
      have h2 : j + d < nParam p := by omega
      have hjup : j ∈ JupSet p d := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨hjup, hj'⟩
    calc ellParam q = (Finset.range (ellParam q)).card := (Finset.card_range _).symm
      _ ≤ ((JupSet p d).filter (fun j => j < ellParam q)).card := Finset.card_le_card hsub
  · simp

private lemma hparab_sum_eq (p d : ℕ) (hd_lt_n : d < nParam p) :
    (JupSet p d).sum (fun j => w (j / mParam p)) + (JdnSet p d).sum (fun j => w (j / mParam p)) =
      (mParam p - d % mParam p) * S 0 (d / mParam p) + (d % mParam p) * S 1 (d / mParam p) := by
  refine Eq.trans ?_ (bin_shift_sum p d hd_lt_n)
  dsimp only [JupSet, JdnSet]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : idxA * mParam p ≤ j + d ∧ j + d < nParam p
  · by_cases h2 : idxA * mParam p + d ≤ j
    · simp only [if_pos h1, if_pos h2, Nat.mul_add, mul_one]
    · simp only [if_pos h1, if_neg h2, add_zero, mul_one]
  · by_cases h2 : idxA * mParam p + d ≤ j
    · simp only [if_neg h1, if_pos h2, zero_add, mul_one]
    · simp only [if_neg h1, if_neg h2, add_zero, mul_zero]

private lemma Eup_Edn_sum_lower (q p : ℕ) [NeZero p] (d : ℕ) (a : ZMod p)
    (hd_le : d + ellParam q ≤ nParam p) (hd_lt_n : d < nParam p) :
    extraCoeff * mParam p * ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) +
        ellParam q * ((mParam p - d % mParam p) * S 0 (d / mParam p) + (d % mParam p) * S 1 (d / mParam p)) ≤
      (EupSet p d a).sum (fun y => tWeight q p y.1) +
      (EdnSet p d a).sum (fun y => tWeight q p y.1) := by
  have hinj_up : Set.InjOn (fun j : ℕ => (j, ((j + d : ℕ) : ZMod p) ^ 2 - a)) (JupSet p d : Set ℕ) :=
    fun _ _ _ _ h => congrArg Prod.fst h
  have hinj_dn : Set.InjOn (fun j : ℕ => (j, ((j - d : ℕ) : ZMod p) ^ 2 + a)) (JdnSet p d : Set ℕ) :=
    fun _ _ _ _ h => congrArg Prod.fst h
  rw [Finset.sum_image hinj_up, Finset.sum_image hinj_dn]
  dsimp only
  have hEup_eq : (JupSet p d).sum (tWeight q p) =
      ellParam q * (JupSet p d).sum (fun j => w (j / mParam p)) +
      extraCoeff * mParam p * ((JupSet p d).filter (fun j => j < ellParam q)).card := by
    unfold tWeight
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
    simp only [Nat.cast_id]
  have hEdn_ge : ellParam q * (JdnSet p d).sum (fun j => w (j / mParam p)) ≤ (JdnSet p d).sum (tWeight q p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Nat.le_add_right _ _
  have hextra_ge := hextra_card_ge q p d hd_le
  have hparab := hparab_sum_eq p d hd_lt_n
  rw [hEup_eq]
  have hmul_ex : extraCoeff * mParam p * ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) ≤
      extraCoeff * mParam p * ((JupSet p d).filter (fun j => j < ellParam q)).card := by
    rw [mul_assoc (extraCoeff * mParam p)]
    exact Nat.mul_le_mul_left _ hextra_ge
  have hmul_p : ellParam q * ((mParam p - d % mParam p) * S 0 (d / mParam p) + (d % mParam p) * S 1 (d / mParam p)) =
      ellParam q * (JupSet p d).sum (fun j => w (j / mParam p)) + ellParam q * (JdnSet p d).sum (fun j => w (j / mParam p)) :=
    (congrArg (ellParam q * ·) hparab.symm).trans (mul_add _ _ _)
  calc extraCoeff * mParam p * ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) +
        ellParam q * ((mParam p - d % mParam p) * S 0 (d / mParam p) + (d % mParam p) * S 1 (d / mParam p))
      = extraCoeff * mParam p * ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) +
          (ellParam q * (JupSet p d).sum (fun j => w (j / mParam p)) +
            ellParam q * (JdnSet p d).sum (fun j => w (j / mParam p))) :=
          congrArg (extraCoeff * mParam p * ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) + ·) hmul_p
    _ ≤ extraCoeff * mParam p * ((JupSet p d).filter (fun j => j < ellParam q)).card +
          (ellParam q * (JupSet p d).sum (fun j => w (j / mParam p)) + (JdnSet p d).sum (tWeight q p)) :=
          Nat.add_le_add hmul_ex (Nat.add_le_add_left hEdn_ge _)
    _ = ellParam q * (JupSet p d).sum (fun j => w (j / mParam p)) +
          extraCoeff * mParam p * ((JupSet p d).filter (fun j => j < ellParam q)).card + (JdnSet p d).sum (tWeight q p) := by
          rw [← add_assoc, add_comm (extraCoeff * mParam p * _)]

/-- Section 2.1 Ticket Count Inequality:
`120 * (H_D + 8 * R_max) ≥ minLHS * p * ell` for every interior target `D = (d, a)`. -/
theorem H_D_lower_bound (q p : ℕ) [Fact p.Prime] (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p)
    (d : ℕ) (a : ZMod p) (hd : isInterior q p d) :
    minLHS * p * ellParam q ≤
      M * ((eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p) := by
  have hq_pos : 1 ≤ q := le_trans (Nat.one_le_pow 40 10 (by decide)) hq
  have hq2_pos : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
  have hp10 : 10 ^ 10 ≤ p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 10 ≤ 40))
      (le_trans (Nat.le_mul_of_pos_right (10 ^ 40) hq2_pos) hp)
  have hell_pos : 1 ≤ ellParam q := hq2_pos
  have hd_lt_n : d < nParam p := by have := hd.1; omega
  set m := mParam p
  have hm_pos : 0 < m := by
    change 0 < scale * (1 + p / (M * scale))
    unfold scale
    positivity
  set i := d / m
  set r := d % m
  have hi_lt : i < N := by
    rw [Nat.div_lt_iff_lt_mul hm_pos]
    simpa [nParam, mul_comm] using hd_lt_n
  have hr_lt : r < m := Nat.mod_lt d hm_pos
  have hp_le_Mm : p ≤ M * m := (mParam_bounds p).1
  have hIE := eligiblePos_IE_overlap q p hp10 d a hd_lt_n hd.2
  have hsum_up_dn := Eup_Edn_sum_lower q p d a hd.1 hd_lt_n
  have hsum_E0 : p * ellParam q * w i ≤ (E0Set p d).sum (fun y => tWeight q p y.1) := by
    have h1 : (E0Set p d).sum (fun y => tWeight q p y.1) = p * tWeight q p d := by
      simp [E0Set, ZMod.card]
    rw [h1]
    unfold tWeight
    have : ellParam q * w i ≤ ellParam q * w (d / mParam p) + extraCoeff * mParam p * (if d < ellParam q then 1 else 0) :=
      Nat.le_add_right _ _
    rw [mul_assoc p (ellParam q)]
    exact Nat.mul_le_mul_left p this
  have hlp0 : minLHS ≤ lhs 0 i := lp_bound i hi_lt 0 (by decide)
  have hlp1 : minLHS ≤ lhs 1 i := lp_bound i hi_lt 1 (by decide)
  have hlp_comb : m * minLHS ≤ (m - r) * lhs 0 i + r * lhs 1 i := by
    have h1 : (m - r) * minLHS ≤ (m - r) * lhs 0 i := Nat.mul_le_mul_left _ hlp0
    have h2 : r * minLHS ≤ r * lhs 1 i := Nat.mul_le_mul_left _ hlp1
    calc m * minLHS = ((m - r) + r) * minLHS := by rw [Nat.sub_add_cancel (le_of_lt hr_lt)]
      _ = (m - r) * minLHS + r * minLHS := Nat.add_mul _ _ _
      _ ≤ (m - r) * lhs 0 i + r * lhs 1 i := Nat.add_le_add h1 h2
  have hlhs_expand : (m - r) * lhs 0 i + r * lhs 1 i =
      m * M * (w i + c0 * bIndicator (i : ℤ)) + ((m - r) * S 0 i + r * S 1 i) := by
    unfold lhs
    set A := M * (w i + c0 * bIndicator (i : ℤ))
    set s0 := S 0 i
    set s1 := S 1 i
    calc (m - r) * (A + s0) + r * (A + s1)
        = ((m - r) + r) * A + ((m - r) * s0 + r * s1) := by ring
      _ = m * A + ((m - r) * s0 + r * s1) := by rw [Nat.sub_add_cancel (le_of_lt hr_lt)]
      _ = m * M * (w i + c0 * bIndicator (i : ℤ)) + ((m - r) * s0 + r * s1) := by rw [mul_assoc]
  have hfinal_m : m * (minLHS * p * ellParam q) ≤
      m * (M * ((eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p)) := by
    have hcomb1 : p * ellParam q * w i + extraCoeff * m * ellParam q * bIndicator (i : ℤ) +
        ellParam q * ((m - r) * S 0 i + r * S 1 i) ≤
        (eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p := by
      calc p * ellParam q * w i + extraCoeff * m * ellParam q * bIndicator (i : ℤ) +
            ellParam q * ((m - r) * S 0 i + r * S 1 i)
          = p * ellParam q * w i + (extraCoeff * m * ellParam q * bIndicator (i : ℤ) +
            ellParam q * ((m - r) * S 0 i + r * S 1 i)) := add_assoc _ _ _
        _ ≤ (E0Set p d).sum (fun y => tWeight q p y.1) +
            ((EupSet p d a).sum (fun y => tWeight q p y.1) + (EdnSet p d a).sum (fun y => tWeight q p y.1)) :=
            Nat.add_le_add hsum_E0 hsum_up_dn
        _ = (E0Set p d).sum (fun y => tWeight q p y.1) + (EupSet p d a).sum (fun y => tWeight q p y.1) +
            (EdnSet p d a).sum (fun y => tWeight q p y.1) := (add_assoc _ _ _).symm
        _ ≤ (eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p := hIE
    have hcomb2 : M * m * (p * ellParam q * w i + extraCoeff * m * ellParam q * bIndicator (i : ℤ) +
        ellParam q * ((m - r) * S 0 i + r * S 1 i)) ≤
        m * (M * ((eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p)) := by
      rw [mul_comm M m, mul_assoc]
      exact Nat.mul_le_mul_left m (Nat.mul_le_mul_left M hcomb1)
    have hstep : m * (minLHS * p * ellParam q) ≤
        M * m * (p * ellParam q * w i + extraCoeff * m * ellParam q * bIndicator (i : ℤ) +
          ellParam q * ((m - r) * S 0 i + r * S 1 i)) := by
      set wi := w i
      set bi := bIndicator (i : ℤ)
      set sComb := (m - r) * S 0 i + r * S 1 i
      have h1 : m * (minLHS * p * ellParam q) = (m * minLHS) * (p * ellParam q) := by ring
      rw [h1]
      calc (m * minLHS) * (p * ellParam q)
          ≤ ((m - r) * lhs 0 i + r * lhs 1 i) * (p * ellParam q) := Nat.mul_le_mul_right _ hlp_comb
        _ = (m * M * (wi + c0 * bi) + sComb) * (p * ellParam q) :=
              congrArg (· * (p * ellParam q)) hlhs_expand
        _ = m * M * wi * (p * ellParam q) + m * M * c0 * bi * (p * ellParam q) +
            sComb * (p * ellParam q) := by ring
        _ ≤ m * M * wi * (p * ellParam q) + m * M * c0 * bi * ((M * m) * ellParam q) +
            sComb * ((M * m) * ellParam q) := by
              have ha1 : m * M * c0 * bi * (p * ellParam q) ≤
                  m * M * c0 * bi * (M * m * ellParam q) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp_le_Mm)
              have ha2 : sComb * (p * ellParam q) ≤
                  sComb * (M * m * ellParam q) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp_le_Mm)
              exact Nat.add_le_add (Nat.add_le_add_left ha1 _) ha2
        _ = M * m * (p * ellParam q * wi + extraCoeff * m * ellParam q * bi +
              ellParam q * sComb) := by unfold extraCoeff; ring
    exact hstep.trans hcomb2
  exact Nat.le_of_mul_le_mul_left hfinal_m hm_pos

end Construction

end SparseRulers.ParabolaSampling

end



/-!
# Sections 2.2 & 2.3: Probabilistic Sample Existence and Hyperplane Labeling

Given primes `q ≥ 10^40` and `p ≥ 10^40 * q^2`, we:
1. Build an explicit ticket-to-position map `posOfTicket : Fin T → ℕ × ZMod p` whose fiber
   over every position `y ∈ [n] × ZMod p` has cardinality `tWeight q p y.1`.
2. Apply `FiniteProb` (Chebyshev + Markov + finite averaging over `Ω := Fin k → Fin T`)
   to obtain a deterministic sample `ω : Fin k → Fin T` whose fraction of omitted targets
   is at most `10 ^ (-20)`.
3. Extract edge-disjoint `(q + 1)`-matchings between `B` and `Fin k` for all good targets,
   apply `HyperplaneCover.simultaneous_hyperplane_cover`, and enlarge the label group to
   `G = ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)` with `σ ≤ 1.70875` and `δ ≤ 10 ^ (-20)`.
-/

noncomputable section

open scoped BigOperators
open SparseRulers.Weights SparseRulers.HyperplaneCover SparseRulers.FiniteProb
open SparseRulers.CarryFolding SparseRulers.ParabolaSampling

namespace SparseRulers.SamplingMain

open Classical

/-- Existence of a ticket-assignment function `posOfTicket : Fin T → ℕ × ZMod p`
whose fiber over each `y ∈ [n] × ZMod p` has size `tWeight q p y.1`. -/
lemma exists_ticket_map (q p : ℕ) [NeZero p] (hell : ellParam q ≤ nParam p) :
    ∃ posOf : Fin (totalTickets q p) → ℕ × ZMod p,
      (∀ t, posOf t ∈ Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p))) ∧
      ∀ y ∈ Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p)),
        (Finset.univ.filter (fun t => posOf t = y)).card = tWeight q p y.1 := by
  classical
  let dom : Finset (ℕ × ZMod p) := Finset.range (nParam p) ×ˢ Finset.univ
  let sigmaType := Σ y : {y // y ∈ dom}, Fin (tWeight q p y.1.1)
  have hcard : Fintype.card sigmaType = totalTickets q p := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort dom (fun y => tWeight q p y.1)]
    exact sum_tWeight_eq q p hell
  let e : Fin (totalTickets q p) ≃ sigmaType :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun t => (e t).1.1, fun t => (e t).1.2, ?_⟩
  intro y hy
  have hbij : (Finset.univ.filter (fun t => (e t).1.1 = y)).card =
      (Finset.univ.filter (fun s : sigmaType => s.1 = ⟨y, hy⟩)).card := by
    refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
    · intro t ht
      have h1 : (e t).1.1 = y := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext h1⟩
    · intro t1 _ t2 _ hEq; exact e.injective hEq
    · intro s hs
      refine ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply s⟩
      have h1 : s.1 = ⟨y, hy⟩ := (Finset.mem_filter.mp hs).2
      rw [e.apply_symm_apply, h1]
  rw [hbij]
  have hfib : (Finset.univ.filter (fun s : sigmaType => s.1 = ⟨y, hy⟩)).card = tWeight q p y.1 := by
    have hcard_fin : (Finset.univ.filter (fun s : sigmaType => s.1 = ⟨y, hy⟩)).card =
        (Finset.univ : Finset (Fin (tWeight q p y.1))).card := by
      refine Finset.card_bij
        (fun s hs => Fin.cast (congrArg (fun u : {u // u ∈ dom} => tWeight q p u.1.1) (Finset.mem_filter.mp hs).2) s.2)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s1 hs1 s2 hs2 hEq
        have h1 : s1.1 = ⟨y, hy⟩ := (Finset.mem_filter.mp hs1).2
        have h2 : s2.1 = ⟨y, hy⟩ := (Finset.mem_filter.mp hs2).2
        cases s1 with | mk a1 b1 =>
        cases s2 with | mk a2 b2 =>
        dsimp only at h1 h2 hEq
        subst h1; subst h2
        congr 1
      · intro b _
        exact ⟨⟨⟨y, hy⟩, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hcard_fin, Finset.card_univ, Fintype.card_fin]
  exact hfib

/-- Arithmetic helper 1: lower bound on expected hits `μ ≥ (5001/5000) * q`. -/
private lemma mu_lower_arith {p ell ad q : ℝ} (hp : 0 < p) (hell : (10 ^ 80 : ℝ) ≤ ell)
    (hq : 0 < q) (had : (1200296 / 120 : ℝ) * p * ell - 48000 * p ≤ ad) :
    ((5001 : ℝ) / 5000) * q * ((10000 : ℝ) * p * ell) ≤ q * ad := by
  have h1 : (10002 : ℝ) * p * ell ≤ ad := by
    have hpe : (48000 : ℝ) * p ≤ (48000 / 10 ^ 80 : ℝ) * p * ell := by
      have : (48000 : ℝ) ≤ (48000 / 10 ^ 80 : ℝ) * ell := by linarith
      nlinarith only [hp, this]
    nlinarith only [had, hpe, hp, hell]
  nlinarith only [hq, h1, hp, hell]

/-- Arithmetic helper 2: omitted target fraction bound `((ell + 5) * p) ≤ n * p / (2 * 10^20)`. -/
private lemma bad_frac_arith {p ell m n : ℝ} (hp : 0 < p) (hell : (10 ^ 40 : ℝ) ≤ ell)
    (hpe : (10 ^ 40 : ℝ) * ell ≤ p) (hpm : p ≤ 120 * m) (hn : n = 420 * m) :
    (ell + 5) * p * (2 * (10 : ℝ) ^ 20) ≤ n * p := by
  have h1 : (ell + 5) * (2 * (10 : ℝ) ^ 20) ≤ n := by linarith
  nlinarith only [hp, h1]

/-- Arithmetic helper 3: squared normalized mark count bound `(p + 270*m + 1524873*s)^2 ≤ 1.70875^2 * (2 * 420 * m * p)`. -/
private lemma sigma_sq_arith {p m s : ℝ} (hp_big : (10 ^ 120 : ℝ) ≤ p)
    (hp_le : p ≤ 120 * m) (hm_le : 120 * m ≤ p + 1200000) (hm_eq : m = 10000 * s) :
    (p + 270 * m + 1524873 * s) ^ 2 ≤ ((170875 : ℝ) / 100000) ^ 2 * (2 * (420 * m) * p) := by
  have hm_big : (10 ^ 110 : ℝ) ≤ m := by linarith
  have hlhs : p + 270 * m + 1524873 * s ≤ (5424873 / 10000 : ℝ) * m := by linarith
  have hlhs_nn : 0 ≤ p + 270 * m + 1524873 * s := by linarith
  have hsq1 : (p + 270 * m + 1524873 * s) ^ 2 ≤ ((5424873 / 10000 : ℝ) * m) ^ 2 := by
    nlinarith only [hlhs, hlhs_nn]
  have hrhs : (2 * 420 * m) * (120 * m - 1200000) ≤ 2 * (420 * m) * p := by
    nlinarith only [hm_le, hm_big]
  nlinarith only [hsq1, hrhs, hm_big]

/-- Elementary parameter bounds derived from `q ≥ 10^40` and `p ≥ 10^40 * q^2`. -/
private lemma param_ge_bounds (q p : ℕ) (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p) :
    10 ^ 80 ≤ ellParam q ∧
    10 ^ 120 ≤ p ∧
    10 ^ 30 ≤ nParam p ∧
    ellParam q ≤ nParam p ∧
    rMax q p ≤ 6000 * p := by
  have hq2 : 10 ^ 80 ≤ q ^ 2 := by
    have h1 : (10 ^ 40 : ℕ) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
    simpa [← pow_mul] using h1
  have hp120 : 10 ^ 120 ≤ p := by
    have h1 : 10 ^ 40 * 10 ^ 80 ≤ 10 ^ 40 * q ^ 2 := Nat.mul_le_mul_left _ hq2
    have h2 : (10 ^ 120 : ℕ) = 10 ^ 40 * 10 ^ 80 := by norm_num
    exact le_trans (h2 ▸ h1) hp
  have hm_lo : p ≤ M * mParam p := (mParam_bounds p).1
  have hm_hi : M * mParam p ≤ p + M * scale := (mParam_bounds p).2
  have hn_ge_p : p ≤ nParam p := by
    have hMN : M ≤ N := by decide
    exact le_trans hm_lo (Nat.mul_le_mul_right (mParam p) hMN)
  have hn30 : 10 ^ 30 ≤ nParam p := by
    have h30 : (10 ^ 30 : ℕ) ≤ 10 ^ 120 := by norm_num
    exact le_trans (le_trans h30 hp120) hn_ge_p
  have hell_le_p : ellParam q ≤ p := by
    have h1 : 1 ≤ 10 ^ 40 := by norm_num
    calc ellParam q = 1 * q ^ 2 := by unfold ellParam; ring
      _ ≤ 10 ^ 40 * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) h1
      _ ≤ p := hp
  have hell_le_n : ellParam q ≤ nParam p := le_trans hell_le_p hn_ge_p
  have hrMax : rMax q p ≤ 6000 * p := by
    have hw_le : wMax ≤ 10 ^ 40 := by unfold wMax; norm_num
    have hterm1 : wMax * ellParam q ≤ p :=
      le_trans (Nat.mul_le_mul_right (q ^ 2) hw_le) hp
    have hmul : extraCoeff * mParam p = c0 * (M * mParam p) := by unfold extraCoeff; ring
    have hterm2 : extraCoeff * mParam p ≤ c0 * (p + M * scale) := by
      rw [hmul]; exact Nat.mul_le_mul_left c0 hm_hi
    have hconst : c0 * (M * scale) ≤ 10 ^ 120 := by unfold c0 M scale; norm_num
    have hconst_p : c0 * (M * scale) ≤ p := le_trans hconst hp120
    have hc0_eq : c0 = 5451 := rfl
    unfold rMax
    calc wMax * ellParam q + extraCoeff * mParam p
        ≤ p + c0 * (p + M * scale) := Nat.add_le_add hterm1 hterm2
      _ = p + c0 * p + c0 * (M * scale) := by ring
      _ ≤ p + c0 * p + p := Nat.add_le_add_left hconst_p _
      _ = (c0 + 2) * p := by ring
      _ ≤ 6000 * p := by rw [hc0_eq]; exact Nat.mul_le_mul_right p (by decide)
  exact ⟨hq2, hp120, hn30, hell_le_n, hrMax⟩

private lemma totalTickets_pos (q p : ℕ) (hq : 0 < q) (hp : 0 < p) : 1 ≤ totalTickets q p := by
  have hs : 0 < sParam p := Nat.le_add_right 1 _
  have hm : 0 < mParam p := Nat.mul_pos (by decide : 0 < scale) hs
  have h1 : 0 < kTot * mParam p := Nat.mul_pos (by decide : 0 < kTot) hm
  have h2 : 0 < kTot * mParam p * p := Nat.mul_pos h1 hp
  exact Nat.mul_pos h2 (Nat.pow_pos hq)

private def allTargets (p : ℕ) [NeZero p] : Finset (ℕ × ZMod p) :=
  Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p))

private def intTargets (q p : ℕ) [NeZero p] : Finset (ℕ × ZMod p) :=
  (allTargets p).filter (fun D => isInterior q p D.1)

private def witB (p : ℕ) [NeZero p] (D y : ℕ × ZMod p) (hy : y ∈ eligiblePos p D.1 D.2) :
    ℕ × ZMod p :=
  (Finset.mem_filter.mp hy).2.choose

private lemma witB_spec (p : ℕ) [NeZero p] (D y : ℕ × ZMod p) (hy : y ∈ eligiblePos p D.1 D.2) :
    witB p D y hy ∈ baseline p ∧
      ((y.1 + D.1 = (witB p D y hy).1 ∧ (witB p D y hy).2 - y.2 = D.2) ∨
       ((witB p D y hy).1 + D.1 = y.1 ∧ y.2 - (witB p D y hy).2 = D.2)) :=
  (Finset.mem_filter.mp hy).2.choose_spec

private def AD (q p : ℕ) [NeZero p] (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (D : ℕ × ZMod p) : Finset (Fin (totalTickets q p)) :=
  Finset.univ.filter (fun t => posOf t ∈ eligiblePos p D.1 D.2)

private def AbD (q p : ℕ) [NeZero p] (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (D b : ℕ × ZMod p) : Finset (Fin (totalTickets q p)) :=
  Finset.univ.filter (fun t => ∃ hy : posOf t ∈ eligiblePos p D.1 D.2, witB p D (posOf t) hy = b)

private def distinctB (q p : ℕ) [NeZero p] (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (D : ℕ × ZMod p) (ω : Fin (kParam q p) → Fin (totalTickets q p)) : Finset (ℕ × ZMod p) :=
  (baseline p).filter (fun b => ∃ i : Fin (kParam q p), ω i ∈ AbD q p posOf D b)

private lemma card_AD_eq (q p : ℕ) [NeZero p]
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (hpos_fib : ∀ y ∈ allTargets p,
      (Finset.univ.filter (fun t => posOf t = y)).card = tWeight q p y.1)
    (D : ℕ × ZMod p) :
    (AD q p posOf D).card = (eligiblePos p D.1 D.2).sum (fun y => tWeight q p y.1) := by
  have hpart : AD q p posOf D =
      (eligiblePos p D.1 D.2).biUnion (fun y => Finset.univ.filter (fun t => posOf t = y)) := by
    ext t; simp [AD]
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun y hy => ?_
    exact hpos_fib y (Finset.mem_filter.mp hy).1
  · intro y1 _ y2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma sum_card_AbD_eq (q p : ℕ) [NeZero p]
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p) (D : ℕ × ZMod p) :
    (baseline p).sum (fun b => (AbD q p posOf D b).card) = (AD q p posOf D).card := by
  have hpart : AD q p posOf D = (baseline p).biUnion (AbD q p posOf D) := by
    ext t
    simp only [AD, AbD, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy; exact ⟨witB p D (posOf t) hy, (witB_spec p D (posOf t) hy).1, hy, rfl⟩
    · rintro ⟨_, _, hy, _⟩; exact hy
  rw [hpart, Finset.card_biUnion]
  intro b1 _ b2 _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro t h1 h2
  obtain ⟨_, hb1⟩ := (Finset.mem_filter.mp h1).2
  obtain ⟨_, hb2⟩ := (Finset.mem_filter.mp h2).2
  exact hne (hb1.symm.trans hb2)

private lemma card_AbD_le (q p : ℕ) [NeZero p]
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (hpos_fib : ∀ y ∈ allTargets p,
      (Finset.univ.filter (fun t => posOf t = y)).card = tWeight q p y.1)
    (D b : ℕ × ZMod p) :
    (AbD q p posOf D b).card ≤ 2 * rMax q p := by
  have hm_pos : 0 < mParam p := Nat.mul_pos (by decide : 0 < scale) (Nat.le_add_right 1 _)
  let posSet : Finset (ℕ × ZMod p) :=
    (eligiblePos p D.1 D.2).filter (fun y => ∃ hy : y ∈ eligiblePos p D.1 D.2, witB p D y hy = b)
  have hposSet_card : posSet.card ≤ 2 := by
    let y1 : ℕ × ZMod p := (b.1 - D.1, b.2 - D.2)
    let y2 : ℕ × ZMod p := (b.1 + D.1, b.2 + D.2)
    have hsub : posSet ⊆ {y1, y2} := by
      intro y hy
      obtain ⟨hy_el, _, hwb⟩ := Finset.mem_filter.mp hy
      have hspec := (witB_spec p D y hy_el).2
      rw [hwb] at hspec
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hy_eq : y = y1 := by
          ext
          · dsimp only [y1]; omega
          · dsimp only [y1]; linear_combination -h2
        rw [hy_eq]; exact Finset.mem_insert_self _ _
      · have hy_eq : y = y2 := by
          ext
          · dsimp only [y2]; omega
          · dsimp only [y2]; linear_combination h2
        rw [hy_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hpart : AbD q p posOf D b =
      posSet.biUnion (fun y => Finset.univ.filter (fun t => posOf t = y)) := by
    ext t
    simp only [AbD, posSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy, rfl⟩; exact ⟨posOf t, ⟨hy, hy, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨hy, _, rfl⟩, rfl⟩; exact ⟨hy, rfl⟩
  rw [hpart]
  calc (posSet.biUnion (fun y => Finset.univ.filter (fun t => posOf t = y))).card
      ≤ posSet.sum (fun y => (Finset.univ.filter (fun t => posOf t = y)).card) := Finset.card_biUnion_le
    _ = posSet.sum (fun y => tWeight q p y.1) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        exact hpos_fib y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
    _ ≤ posSet.sum (fun _ => rMax q p) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy_dom := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
        have hy1 : y.1 < nParam p := Finset.mem_range.mp (Finset.mem_product.mp hy_dom).1
        have hdiv : y.1 / mParam p < N := by
          rw [Nat.div_lt_iff_lt_mul hm_pos]
          simpa [nParam, mul_comm] using hy1
        have hw := w_le_max (y.1 / mParam p) hdiv
        unfold tWeight rMax
        have hif : (if y.1 < ellParam q then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have h1 : ellParam q * w (y.1 / mParam p) ≤ wMax * ellParam q := by
          rw [mul_comm (ellParam q)]; exact Nat.mul_le_mul_right _ hw
        have h2 : extraCoeff * mParam p * (if y.1 < ellParam q then 1 else 0) ≤ extraCoeff * mParam p := by
          calc extraCoeff * mParam p * (if y.1 < ellParam q then 1 else 0)
              ≤ extraCoeff * mParam p * 1 := Nat.mul_le_mul_left _ hif
            _ = extraCoeff * mParam p := mul_one _
        exact Nat.add_le_add h1 h2
    _ = posSet.card * rMax q p := by simp
    _ ≤ 2 * rMax q p := Nat.mul_le_mul_right _ hposSet_card

/-- Step 2: Per-target Chebyshev + Markov failure count bound over `Ω = Fin k → Fin T`. -/
private lemma per_target_fail_bound (q p : ℕ) [Fact q.Prime] [Fact p.Prime]
    (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p)
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (hpos_fib : ∀ y ∈ allTargets p,
      (Finset.univ.filter (fun t => posOf t = y)).card = tWeight q p y.1)
    (D : ℕ × ZMod p) (hD : D ∈ intTargets q p) :
    (∑ ω : Fin (kParam q p) → Fin (totalTickets q p),
      if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0) ≤
      (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * ((10000400000 : ℝ) / (q : ℝ)) := by
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hT_pos : 1 ≤ totalTickets q p := totalTickets_pos q p hq_pos hp_pos
  obtain ⟨hell80, _, _, _, hrMax_le⟩ := param_ge_bounds q p hq hp
  have hq_r_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hell_r_pos : (0 : ℝ) < (ellParam q : ℝ) := by unfold ellParam; positivity
  have hD_int : isInterior q p D.1 := (Finset.mem_filter.mp hD).2
  -- Exact ratio k / T = q / (scale * p * ell)
  have hkT : (kParam q p : ℝ) / (totalTickets q p : ℝ) =
      (q : ℝ) / ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ)) := by
    have hk_r : (kParam q p : ℝ) = (kTot : ℝ) * (sParam p : ℝ) * (q : ℝ) := by
      unfold kParam; push_cast; ring
    have hT_r : (totalTickets q p : ℝ) =
        (kTot : ℝ) * ((scale : ℝ) * (sParam p : ℝ)) * (p : ℝ) * (ellParam q : ℝ) := by
      unfold totalTickets mParam; push_cast; ring
    rw [hk_r, hT_r]
    have hkTot_ne : (kTot : ℝ) ≠ 0 := by unfold kTot; norm_num
    have hs_pos : 0 < sParam p := Nat.le_add_right 1 _
    have hs_ne : (sParam p : ℝ) ≠ 0 := by positivity
    have hsc_ne : (scale : ℝ) ≠ 0 := by unfold scale; norm_num
    field_simp [hkTot_ne, hs_ne, hsc_ne, hp_r_pos.ne', hell_r_pos.ne']
  let μ : ℝ := (kParam q p : ℝ) * ((AD q p posOf D).card : ℝ) / (totalTickets q p : ℝ)
  have hμ_ge : ((5001 : ℝ) / 5000) * (q : ℝ) ≤ μ := by
    have hHD := H_D_lower_bound q p hq hp D.1 D.2 hD_int
    rw [← card_AD_eq q p posOf hpos_fib D] at hHD
    have hHD_r : (minLHS : ℝ) * (p : ℝ) * (ellParam q : ℝ) ≤
        (M : ℝ) * (((AD q p posOf D).card : ℝ) + 8 * (rMax q p : ℝ)) := by exact_mod_cast hHD
    have hrMax_r : (rMax q p : ℝ) ≤ 6000 * (p : ℝ) := by exact_mod_cast hrMax_le
    have hmin : (minLHS : ℝ) = 1200296 := by unfold minLHS; norm_num
    have hM : (M : ℝ) = 120 := by unfold M; norm_num
    have hsc : (scale : ℝ) = 10000 := by unfold scale; norm_num
    rw [hmin, hM] at hHD_r
    have hAD_lo : ((1200296 : ℝ) / 120) * (p : ℝ) * (ellParam q : ℝ) - 48000 * (p : ℝ) ≤
        ((AD q p posOf D).card : ℝ) := by linarith
    have hμ_eq : μ = (q : ℝ) * ((AD q p posOf D).card : ℝ) /
        ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ)) := by
      calc μ = ((kParam q p : ℝ) / (totalTickets q p : ℝ)) * ((AD q p posOf D).card : ℝ) := by ring
        _ = ((q : ℝ) / ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ))) * ((AD q p posOf D).card : ℝ) := by rw [hkT]
        _ = (q : ℝ) * ((AD q p posOf D).card : ℝ) / ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ)) := by ring
    have hsc_pos : (0 : ℝ) < (scale : ℝ) := by rw [hsc]; norm_num
    rw [hμ_eq, le_div_iff₀ (by positivity : (0 : ℝ) < (scale : ℝ) * (p : ℝ) * (ellParam q : ℝ)), hsc]
    have hell_big : (10 ^ 80 : ℝ) ≤ (ellParam q : ℝ) := by exact_mod_cast hell80
    exact mu_lower_arith hp_r_pos hell_big hq_r_pos hAD_lo
  have hμ_pos : 0 < μ := by linarith
  let ξ : ℝ := μ / (100000 : ℝ)
  have hξ_pos : 0 < ξ := by positivity
  have hq_2ξ : (q : ℝ) + 2 * ξ ≤ μ := by
    have : (q : ℝ) ≤ (5000 / 5001 : ℝ) * μ := by linarith
    unfold ξ; linarith
  let Ω := Fin (kParam q p) → Fin (totalTickets q p)
  let Z : Ω → ℝ := fun ω => ∑ i : Fin (kParam q p), if ω i ∈ AD q p posOf D then (1 : ℝ) else 0
  let Zb (b : ℕ × ZMod p) (ω : Ω) : ℕ :=
    (Finset.univ.filter (fun i : Fin (kParam q p) => ω i ∈ AbD q p posOf D b)).card
  let C : Ω → ℝ := fun ω => ∑ b ∈ baseline p, ((Zb b ω * (Zb b ω - 1) : ℕ) : ℝ)
  have hZ_le : ∀ ω : Ω, Z ω ≤ ((distinctB q p posOf D ω).card : ℝ) + C ω := by
    intro ω
    have hZ_sum : Z ω = ∑ b ∈ baseline p, (Zb b ω : ℝ) := by
      have h1 : Z ω = ((Finset.univ.filter (fun i : Fin (kParam q p) => ω i ∈ AD q p posOf D)).card : ℝ) := by
        unfold Z
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      have hpart : Finset.univ.filter (fun i : Fin (kParam q p) => ω i ∈ AD q p posOf D) =
          (baseline p).biUnion (fun b => Finset.univ.filter (fun i : Fin (kParam q p) => ω i ∈ AbD q p posOf D b)) := by
        ext i
        simp only [AD, AbD, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hy; exact ⟨witB p D (posOf (ω i)) hy, (witB_spec p D (posOf (ω i)) hy).1, hy, rfl⟩
        · rintro ⟨_, _, hy, _⟩; exact hy
      rw [hpart, Finset.card_biUnion]
      · simp [Zb]
      · intro b1 _ b2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i h1 h2
        obtain ⟨_, hb1⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2
        obtain ⟨_, hb2⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2
        exact hne (hb1.symm.trans hb2)
    rw [hZ_sum]
    have hdist_sum : ((distinctB q p posOf D ω).card : ℝ) =
        ∑ b ∈ baseline p, if 1 ≤ Zb b ω then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1
      ext b
      simp only [distinctB, Zb, Finset.mem_filter]
      constructor
      · rintro ⟨hb, i, hi⟩
        exact ⟨hb, Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
      · rintro ⟨hb, hpos⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        exact ⟨hb, i, (Finset.mem_filter.mp hi).2⟩
    rw [hdist_sum]
    simp only [C, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hnat : Zb b ω ≤ (if 1 ≤ Zb b ω then 1 else 0) + Zb b ω * (Zb b ω - 1) := by
      rcases Zb b ω with _ | _ | m0
      · simp
      · simp
      · simp only [Nat.add_one_sub_one, show 1 ≤ m0 + 2 by omega, ↓reduceIte]
        nlinarith only
    have hcast : (Zb b ω : ℝ) ≤
        ((if 1 ≤ Zb b ω then 1 else 0 : ℕ) : ℝ) + ((Zb b ω * (Zb b ω - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    split_ifs at hcast ⊢ <;> simpa using hcast
  have hpt : ∀ ω : Ω, (if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0) ≤
      (Z ω - μ) ^ 2 / ξ ^ 2 + C ω / ξ := by
    intro ω
    have hnn1 : 0 ≤ (Z ω - μ) ^ 2 / ξ ^ 2 := by positivity
    have hnn2 : 0 ≤ C ω / ξ := by
      apply div_nonneg
      · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      · exact le_of_lt hξ_pos
    by_cases hbad : (distinctB q p posOf D ω).card ≤ q
    · rw [if_pos hbad]
      have hdist_le : ((distinctB q p posOf D ω).card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hbad
      have hZC : Z ω - C ω ≤ (q : ℝ) := by linarith [hZ_le ω]
      by_cases hC_ge : ξ ≤ C ω
      · have : 1 ≤ C ω / ξ := (one_le_div hξ_pos).mpr hC_ge
        linarith
      · have hC_lt : C ω < ξ := lt_of_not_ge hC_ge
        have hZ_le_μξ : Z ω ≤ μ - ξ := by linarith
        have hsq : ξ ^ 2 ≤ (Z ω - μ) ^ 2 := by nlinarith only [hZ_le_μξ, hξ_pos]
        have : 1 ≤ (Z ω - μ) ^ 2 / ξ ^ 2 := (one_le_div (by positivity)).mpr hsq
        linarith
    · rw [if_neg hbad]; linarith
  have hsum_var := sum_sq_sub_mean_le (kParam q p) (totalTickets q p) hT_pos (AD q p posOf D)
  dsimp only at hsum_var
  have hsum_C : (∑ ω : Ω, C ω) ≤
      (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 * μ / (q : ℝ)) := by
    simp only [C]
    rw [Finset.sum_comm]
    have hterm : ∀ b ∈ baseline p,
        (∑ ω : Ω, ((Zb b ω * (Zb b ω - 1) : ℕ) : ℝ)) ≤
          (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 / (q : ℝ)) *
            ((kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) := by
      intro b _
      have hcol := sum_collisions_eq (kParam q p) (totalTickets q p) hT_pos (AbD q p posOf D b)
      dsimp only at hcol
      rw [hcol]
      have hk1 : ((kParam q p - 1 : ℕ) : ℝ) ≤ (kParam q p : ℝ) := by
        exact_mod_cast Nat.sub_le (kParam q p) 1
      have hpi : (kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ) ≤
          4 / (q : ℝ) := by
        have hab_r : ((AbD q p posOf D b).card : ℝ) ≤ 2 * (rMax q p : ℝ) := by
          exact_mod_cast card_AbD_le q p posOf hpos_fib D b
        have hrMax_r : (rMax q p : ℝ) ≤ 6000 * (p : ℝ) := by exact_mod_cast hrMax_le
        have hsc : (scale : ℝ) = 10000 := by unfold scale; norm_num
        have hell_eq : (ellParam q : ℝ) = (q : ℝ) ^ 2 := by unfold ellParam; push_cast; ring
        calc (kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)
            = ((kParam q p : ℝ) / (totalTickets q p : ℝ)) * ((AbD q p posOf D b).card : ℝ) := by ring
          _ = ((q : ℝ) / ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ))) * ((AbD q p posOf D b).card : ℝ) := by rw [hkT]
          _ ≤ ((q : ℝ) / ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ))) * (12000 * (p : ℝ)) := by
              gcongr; linarith
          _ = 12000 / (10000 * (q : ℝ)) := by rw [hsc, hell_eq]; field_simp [hp_r_pos.ne', hq_r_pos.ne']
          _ ≤ 4 / (q : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hq_r_pos]; linarith
      calc (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (kParam q p : ℝ) *
              ((kParam q p - 1 : ℕ) : ℝ) * (((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) ^ 2
          ≤ (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (kParam q p : ℝ) *
              (kParam q p : ℝ) * (((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) ^ 2 := by gcongr
        _ = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) *
              ((kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) *
              ((kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) := by ring
        _ ≤ (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 / (q : ℝ)) *
              ((kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) := by gcongr
    calc ∑ b ∈ baseline p, ∑ ω : Ω, ((Zb b ω * (Zb b ω - 1) : ℕ) : ℝ)
        ≤ ∑ b ∈ baseline p, ((((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 / (q : ℝ)) *
            ((kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 / (q : ℝ)) *
            ((kParam q p : ℝ) * (∑ b ∈ baseline p, ((AbD q p posOf D b).card : ℝ)) / (totalTickets q p : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.mul_sum]
      _ = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 * μ / (q : ℝ)) := by
          have hsum_ab : ∑ b ∈ baseline p, ((AbD q p posOf D b).card : ℝ) = ((AD q p posOf D).card : ℝ) := by
            exact_mod_cast sum_card_AbD_eq q p posOf D
          rw [hsum_ab]; ring
  calc ∑ ω : Ω, (if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0)
      ≤ ∑ ω : Ω, ((Z ω - μ) ^ 2 / ξ ^ 2 + C ω / ξ) := Finset.sum_le_sum fun ω _ => hpt ω
    _ = (∑ ω : Ω, (Z ω - μ) ^ 2) / ξ ^ 2 + (∑ ω : Ω, C ω) / ξ := by
        rw [Finset.sum_add_distrib]
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
    _ ≤ ((((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * μ) / ξ ^ 2 +
          ((((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 * μ / (q : ℝ))) / ξ := by
        gcongr
    _ = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (10000000000 / μ + 400000 / (q : ℝ)) := by
        unfold ξ; field_simp [hμ_pos.ne', hq_r_pos.ne']; ring
    _ ≤ (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * ((10000400000 : ℝ) / (q : ℝ)) := by
        gcongr
        have h1 : (q : ℝ) ≤ μ := by linarith
        have h2 : (10000000000 : ℝ) / μ ≤ 10000000000 / (q : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hq_r_pos h1
        have hadd : (10000400000 : ℝ) / (q : ℝ) = 10000000000 / (q : ℝ) + 400000 / (q : ℝ) := by ring
        linarith

/-- Step 3: Averaging over `Ω = Fin k → Fin T` yields a deterministic realization `ω`. -/
private lemma exists_good_sample (q p : ℕ) [Fact q.Prime] [Fact p.Prime]
    (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p)
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (hpos_fib : ∀ y ∈ allTargets p,
      (Finset.univ.filter (fun t => posOf t = y)).card = tWeight q p y.1) :
    ∃ ω : Fin (kParam q p) → Fin (totalTickets q p),
      (∑ D ∈ intTargets q p, if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0) ≤
        ((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ)) := by
  have hT_pos : 1 ≤ totalTickets q p :=
    totalTickets_pos q p (Fact.out : q.Prime).pos (Fact.out : p.Prime).pos
  let Ω := Fin (kParam q p) → Fin (totalTickets q p)
  haveI : Nonempty Ω := ⟨fun _ => ⟨0, hT_pos⟩⟩
  have hsum_all :
      (∑ ω : Ω, ∑ D ∈ intTargets q p, if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0) ≤
        (Fintype.card Ω : ℝ) * (((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ))) := by
    rw [Finset.sum_comm]
    have hcard_Ω : (Fintype.card Ω : ℝ) = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) := by
      simp [Ω, Fintype.card_fin]
    rw [hcard_Ω]
    calc ∑ D ∈ intTargets q p, ∑ ω : Ω, (if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0)
        ≤ ∑ _D ∈ intTargets q p,
            ((((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * ((10000400000 : ℝ) / (q : ℝ))) :=
          Finset.sum_le_sum fun D hD => per_target_fail_bound q p hq hp posOf hpos_fib D hD
      _ = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) *
            (((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ))) := by
          simp; ring
  exact exists_le_of_sum_le
    (fun ω : Ω => ∑ D ∈ intTargets q p, if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0)
    (((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ))) hsum_all

/-- Step 4a: Fraction of omitted targets `allTargets \ Dgood` is at most `1 / 10^20`, and `Dgood` is nonempty. -/
private lemma omitted_targets_bound (q p : ℕ) [Fact q.Prime] [Fact p.Prime]
    (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p)
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (ω : Fin (kParam q p) → Fin (totalTickets q p))
    (hω : (∑ D ∈ intTargets q p, if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0) ≤
      ((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ))) :
    let Dgood : Finset (ℕ × ZMod p) :=
      (intTargets q p).filter (fun D => ¬ (distinctB q p posOf D ω).card ≤ q)
    ((allTargets p \ Dgood).card : ℝ) ≤
      ((nParam p : ℝ) * (p : ℝ)) / ((10 ^ 20 : ℕ) : ℝ) ∧ Dgood.Nonempty := by
  intro Dgood
  obtain ⟨hell80, hp120, hn30, hell_le_n, _⟩ := param_ge_bounds q p hq hp
  have hq_r_pos : (0 : ℝ) < (q : ℝ) := by have := (Fact.out : q.Prime).pos; positivity
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := by have := (Fact.out : p.Prime).pos; positivity
  have hall_card : (allTargets p).card = nParam p * p := by
    simp [allTargets, Finset.card_product, ZMod.card]
  have hnonint : (allTargets p \ intTargets q p).card ≤ (ellParam q + 5) * p := by
    have hsub : allTargets p \ intTargets q p ⊆
        ((Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d)) ×ˢ (Finset.univ : Finset (ZMod p)) := by
      intro D hD
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hD
      have hnot : ¬ isInterior q p D.1 := fun hi => h2 (Finset.mem_filter.mpr ⟨h1, hi⟩)
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp h1).1, hnot⟩, Finset.mem_univ _⟩
    have hfilt_le : ((Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d)).card ≤ ellParam q + 5 := by
      have h1 : (Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d) ⊆
          Finset.Ico (nParam p - ellParam q) (nParam p) ∪
            (Finset.range (nParam p)).filter (fun d : ℕ => (d : ZMod p) = 0) := by
        intro d hd
        obtain ⟨hd_lt, hnot⟩ := Finset.mem_filter.mp hd
        have hd_lt' := Finset.mem_range.mp hd_lt
        unfold isInterior at hnot
        by_cases hle : d + ellParam q ≤ nParam p
        · have hdvd : p ∣ d := by tauto
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd_lt, (ZMod.natCast_eq_zero_iff d p).mpr hdvd⟩)
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, hd_lt'⟩)
      calc ((Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d)).card
          ≤ (Finset.Ico (nParam p - ellParam q) (nParam p)).card +
              ((Finset.range (nParam p)).filter (fun d : ℕ => (d : ZMod p) = 0)).card :=
            (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        _ ≤ ellParam q + 5 := by
            have hico : (Finset.Ico (nParam p - ellParam q) (nParam p)).card = ellParam q := by
              rw [Nat.card_Ico]; omega
            have hp10 : 10 ^ 10 ≤ p := le_trans (by norm_num) hp120
            have h5 : ((Finset.range (nParam p)).filter (fun d : ℕ => (d : ZMod p) = 0)).card ≤ 5 :=
              card_residue_lt_n_le_five p hp10 0
            omega
    calc (allTargets p \ intTargets q p).card
        ≤ (((Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d)) ×ˢ (Finset.univ : Finset (ZMod p))).card :=
          Finset.card_le_card hsub
      _ = ((Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d)).card * p := by
          simp [Finset.card_product, ZMod.card]
      _ ≤ (ellParam q + 5) * p := Nat.mul_le_mul_right p hfilt_le
  have hfail_card : ((intTargets q p \ Dgood).card : ℝ) ≤
      ((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ)) := by
    have heq : ((intTargets q p \ Dgood).card : ℝ) =
        ∑ D ∈ intTargets q p, if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext D; simp [Dgood]; tauto
    rw [heq]; exact hω
  have hbad_le : ((allTargets p \ Dgood).card : ℝ) ≤
      ((nParam p : ℝ) * (p : ℝ)) / ((10 ^ 20 : ℕ) : ℝ) := by
    have hsplit : allTargets p \ Dgood ⊆ (allTargets p \ intTargets q p) ∪ (intTargets q p \ Dgood) := by
      intro D hD
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hD
      by_cases hi : D ∈ intTargets q p
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, hi⟩)
    have hle_sum : ((allTargets p \ Dgood).card : ℝ) ≤
        ((allTargets p \ intTargets q p).card : ℝ) + ((intTargets q p \ Dgood).card : ℝ) := by
      have hnat := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      exact_mod_cast hnat
    have h1 : ((allTargets p \ intTargets q p).card : ℝ) ≤ ((ellParam q : ℝ) + 5) * (p : ℝ) := by
      exact_mod_cast hnonint
    have hint_le : ((intTargets q p).card : ℝ) ≤ (nParam p : ℝ) * (p : ℝ) := by
      have : (intTargets q p).card ≤ (allTargets p).card := Finset.card_filter_le _ _
      rw [hall_card] at this; exact_mod_cast this
    have hq_big : (10 ^ 40 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hp_big : (10 ^ 40 : ℝ) * (ellParam q : ℝ) ≤ (p : ℝ) := by
      have : 10 ^ 40 * ellParam q ≤ p := hp
      exact_mod_cast this
    have hn_big : (p : ℝ) ≤ 120 * (mParam p : ℝ) := by
      have : p ≤ M * mParam p := (mParam_bounds p).1
      have hM : (M : ℝ) = 120 := by unfold M; norm_num
      have hr : (p : ℝ) ≤ (M : ℝ) * (mParam p : ℝ) := by exact_mod_cast this
      rwa [hM] at hr
    have hn_eq : (nParam p : ℝ) = 420 * (mParam p : ℝ) := by
      unfold nParam N; push_cast; ring
    have hell_big : (10 ^ 40 : ℝ) ≤ (ellParam q : ℝ) := by
      have h40 : (10 ^ 40 : ℕ) ≤ 10 ^ 80 := by norm_num
      exact_mod_cast le_trans h40 hell80
    have hpow20 : (((10 ^ 20 : ℕ) : ℝ)) = (10 : ℝ) ^ 20 := by norm_num
    rw [hpow20]
    have hterm1 : ((ellParam q : ℝ) + 5) * (p : ℝ) ≤ ((nParam p : ℝ) * (p : ℝ)) / (2 * (10 : ℝ) ^ 20) := by
      rw [le_div_iff₀ (by positivity)]
      exact bad_frac_arith hp_r_pos hell_big hp_big hn_big hn_eq
    have hterm2 : ((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ)) ≤
        ((nParam p : ℝ) * (p : ℝ)) / (2 * (10 : ℝ) ^ 20) := by
      have hfrac2 : (10000400000 : ℝ) / (q : ℝ) ≤ 1 / (2 * (10 : ℝ) ^ 20) := by
        rw [div_le_div_iff₀ hq_r_pos (by positivity)]
        linarith
      calc ((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ))
          ≤ ((nParam p : ℝ) * (p : ℝ)) * (1 / (2 * (10 : ℝ) ^ 20)) := by gcongr
        _ = ((nParam p : ℝ) * (p : ℝ)) / (2 * (10 : ℝ) ^ 20) := by ring
    linarith
  have hDgood_ne : Dgood.Nonempty := by
    have hnp_r : ((allTargets p).card : ℝ) = (nParam p : ℝ) * (p : ℝ) := by exact_mod_cast hall_card
    have hn_pos : 0 < nParam p := by omega
    have hlt_all : ((allTargets p \ Dgood).card : ℝ) < ((allTargets p).card : ℝ) := by
      rw [hnp_r]
      have hnp_pos : (0 : ℝ) < (nParam p : ℝ) * (p : ℝ) := by positivity
      have hpow_gt : (1 : ℝ) < ((10 ^ 20 : ℕ) : ℝ) := by norm_num
      have hdiv_lt : ((nParam p : ℝ) * (p : ℝ)) / ((10 ^ 20 : ℕ) : ℝ) < (nParam p : ℝ) * (p : ℝ) :=
        div_lt_self hnp_pos hpow_gt
      linarith
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sdiff_empty] at hlt_all
    exact lt_irrefl _ hlt_all
  exact ⟨hbad_le, hDgood_ne⟩

/-- Step 4b: Extract edge-disjoint `(q + 1)`-matchings between `B` and `Fin k` for all `D ∈ Dgood`. -/
private lemma extract_disjoint_matchings (q p : ℕ) [NeZero p]
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (ω : Fin (kParam q p) → Fin (totalTickets q p))
    (Dgood : Finset (ℕ × ZMod p))
    (hDgood_sub : ∀ D ∈ Dgood, D ∈ intTargets q p ∧ q < (distinctB q p posOf D ω).card) :
    ∃ Mmatch : {D : ℕ × ZMod p // D ∈ Dgood} →
        Finset ({b : ℕ × ZMod p // b ∈ baseline p} × Fin (kParam q p)),
      (∀ D, (Mmatch D).card = q + 1) ∧
      (∀ D b1 b2 y, (b1, y) ∈ Mmatch D → (b2, y) ∈ Mmatch D → b1 = b2) ∧
      (∀ D b y1 y2, (b, y1) ∈ Mmatch D → (b, y2) ∈ Mmatch D → y1 = y2) ∧
      (∀ D1 D2 p0, p0 ∈ Mmatch D1 → p0 ∈ Mmatch D2 → D1 = D2) ∧
      (∀ D p0, p0 ∈ Mmatch D → ω p0.2 ∈ AbD q p posOf D.1 p0.1.1) := by
  let BType := {b : ℕ × ZMod p // b ∈ baseline p}
  let DType := {D : ℕ × ZMod p // D ∈ Dgood}
  have hmatch_ex : ∀ D : DType, ∃ MD : Finset (BType × Fin (kParam q p)),
      MD.card = q + 1 ∧
      (∀ b1 b2 y, (b1, y) ∈ MD → (b2, y) ∈ MD → b1 = b2) ∧
      (∀ b y1 y2, (b, y1) ∈ MD → (b, y2) ∈ MD → y1 = y2) ∧
      (∀ p0 ∈ MD, ω p0.2 ∈ AbD q p posOf D.1 p0.1.1) := by
    intro D
    have hgt : q < (distinctB q p posOf D.1 ω).card := (hDgood_sub D.1 D.2).2
    obtain ⟨Bsub, hBsub_sub, hBsub_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    have hy_ex : ∀ b ∈ Bsub, ∃ y : Fin (kParam q p), ω y ∈ AbD q p posOf D.1 b := fun b hb =>
      (Finset.mem_filter.mp (hBsub_sub hb)).2
    let fPair : {b // b ∈ Bsub} → BType × Fin (kParam q p) := fun b =>
      (⟨b.1, (Finset.mem_filter.mp (hBsub_sub b.2)).1⟩, (hy_ex b.1 b.2).choose)
    have hf_inj : Function.Injective fPair := fun b1 b2 hEq =>
      Subtype.ext (congrArg (fun x => x.1.1) hEq)
    let MD : Finset (BType × Fin (kParam q p)) := Finset.univ.image fPair
    refine ⟨MD, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hBsub_card]
    · intro b1 b2 y h1 h2
      obtain ⟨u1, _, hu1⟩ := Finset.mem_image.mp h1
      obtain ⟨u2, _, hu2⟩ := Finset.mem_image.mp h2
      have hy1 : (hy_ex u1.1 u1.2).choose = y := congrArg Prod.snd hu1
      have hy2 : (hy_ex u2.1 u2.2).choose = y := congrArg Prod.snd hu2
      have hmem1 : ω y ∈ AbD q p posOf D.1 u1.1 := hy1 ▸ (hy_ex u1.1 u1.2).choose_spec
      have hmem2 : ω y ∈ AbD q p posOf D.1 u2.1 := hy2 ▸ (hy_ex u2.1 u2.2).choose_spec
      obtain ⟨_, heq1⟩ := (Finset.mem_filter.mp hmem1).2
      obtain ⟨_, heq2⟩ := (Finset.mem_filter.mp hmem2).2
      have hu12 : u1.1 = u2.1 := heq1.symm.trans heq2
      have hb1 : b1.1 = u1.1 := (congrArg (fun x => x.1.1) hu1).symm
      have hb2 : b2.1 = u2.1 := (congrArg (fun x => x.1.1) hu2).symm
      exact Subtype.ext (hb1.trans (hu12.trans hb2.symm))
    · intro b y1 y2 h1 h2
      obtain ⟨u1, _, hu1⟩ := Finset.mem_image.mp h1
      obtain ⟨u2, _, hu2⟩ := Finset.mem_image.mp h2
      have hu12 : u1 = u2 :=
        Subtype.ext ((congrArg (fun x => x.1.1) hu1).trans (congrArg (fun x => x.1.1) hu2).symm)
      subst hu12
      exact (congrArg Prod.snd hu1).symm.trans (congrArg Prod.snd hu2)
    · intro p0 hp0
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp0
      exact (hy_ex u.1 u.2).choose_spec
  let Mmatch : DType → Finset (BType × Fin (kParam q p)) := fun D => (hmatch_ex D).choose
  refine ⟨Mmatch,
    fun D => (hmatch_ex D).choose_spec.1,
    fun D => (hmatch_ex D).choose_spec.2.1,
    fun D => (hmatch_ex D).choose_spec.2.2.1,
    ?_,
    fun D => (hmatch_ex D).choose_spec.2.2.2⟩
  intro D1 D2 ⟨b, y⟩ h1 h2
  have hm1 := (hmatch_ex D1).choose_spec.2.2.2 (b, y) h1
  have hm2 := (hmatch_ex D2).choose_spec.2.2.2 (b, y) h2
  obtain ⟨hy1, hwb1⟩ := (Finset.mem_filter.mp hm1).2
  obtain ⟨hy2, hwb2⟩ := (Finset.mem_filter.mp hm2).2
  have hsp1 := (witB_spec p D1.1 (posOf (ω y)) hy1).2
  have hsp2 := (witB_spec p D2.1 (posOf (ω y)) hy2).2
  rw [hwb1] at hsp1; rw [hwb2] at hsp2
  have hD1_pos : 1 ≤ D1.1.1 := by
    have hndvd := (Finset.mem_filter.mp (hDgood_sub D1.1 D1.2).1).2.2
    by_contra h0
    have hzero : D1.1.1 = 0 := by omega
    exact hndvd (hzero ▸ dvd_zero p)
  have hD2_pos : 1 ≤ D2.1.1 := by
    have hndvd := (Finset.mem_filter.mp (hDgood_sub D2.1 D2.2).1).2.2
    by_contra h0
    have hzero : D2.1.1 = 0 := by omega
    exact hndvd (hzero ▸ dvd_zero p)
  have hEq : D1.1 = D2.1 := by
    rcases hsp1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hsp2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Prod.ext (by omega) (h1b.symm.trans h2b)
    · omega
    · omega
    · exact Prod.ext (by omega) (h1b.symm.trans h2b)
  exact Subtype.ext hEq

/-- **Main Result of Section 2:**
For primes `q ≥ 10^40` and `p ≥ 10^40 * q^2`, there exists a labeled mark set
`S ⊆ [n] × (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q))` with `10^30 ≤ n`, `1 ≤ h`,
normalized mark count `σ ≤ 1.70875`, and exceptional target fraction `δ ≤ 10^(-20)`. -/
theorem parabola_labeled_set (q p : ℕ) [Fact q.Prime] [Fact p.Prime]
    (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p) :
    ∃ (n h : ℕ) (S E : Finset (ℕ × (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)))),
      10 ^ 30 ≤ n ∧
      1 ≤ h ∧
      (∀ x ∈ S, x.1 < n) ∧
      (∀ d < n, ∀ g : ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q),
        (d, g) ∉ E → IsMeasured S d g) ∧
      ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)) : ℝ)) ≤
        (170875 : ℝ) / 100000) ∧
      ((E.card : ℝ) / ((n : ℝ) * (Fintype.card (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)) : ℝ)) ≤
        (1 : ℝ) / (10 ^ 20 : ℕ)) := by
  obtain ⟨_, hp120, hn30, hell_le_n, _⟩ := param_ge_bounds q p hq hp
  have hm_bounds := mParam_bounds p
  -- Step 1: Ticket map
  obtain ⟨posOf, hpos_mem, hpos_fib⟩ := exists_ticket_map q p hell_le_n
  -- Step 2 & 3: Deterministic good sample ω
  obtain ⟨ω, hω⟩ := exists_good_sample q p hq hp posOf hpos_fib
  -- Step 4a: Good interior targets Dgood and omitted-target bound
  let Dgood : Finset (ℕ × ZMod p) :=
    (intTargets q p).filter (fun D => ¬ (distinctB q p posOf D ω).card ≤ q)
  obtain ⟨hbad_le, hDgood_ne⟩ := omitted_targets_bound q p hq hp posOf ω hω
  -- Step 4b: Edge-disjoint (q + 1)-matchings Mmatch
  have hDgood_sub : ∀ D ∈ Dgood, D ∈ intTargets q p ∧ q < (distinctB q p posOf D ω).card := by
    intro D hD
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hD
    exact ⟨h1, Nat.lt_of_not_ge h2⟩
  obtain ⟨Mmatch, hM_card, hM_left, hM_right, hM_disj, hM_ab⟩ :=
    extract_disjoint_matchings q p posOf ω Dgood hDgood_sub
  -- Step 5: Simultaneous hyperplane cover (Lemma 2)
  let BType := {b : ℕ × ZMod p // b ∈ baseline p}
  let DType := {D : ℕ × ZMod p // D ∈ Dgood}
  haveI : Nonempty DType := ⟨⟨hDgood_ne.choose, hDgood_ne.choose_spec⟩⟩
  obtain ⟨V, instAdd, instMod, instFD, h, Psub, Rsub, hh_pos, hV_rank, hP_rank, hR_rank, hP_sup, hcover⟩ :=
    simultaneous_hyperplane_cover q Mmatch hM_card hM_left hM_right hM_disj
  letI := instAdd; letI := instMod; letI := instFD
  letI : Fintype V :=
    Fintype.ofEquiv (Fin (Module.finrank (ZMod q) V) → ZMod q)
      (Module.finBasis (ZMod q) V).equivFun.symm.toEquiv
  let eV : V ≃ₗ[ZMod q] (Fin (2 * h) → ZMod q) :=
    (Module.finBasis (ZMod q) V).equivFun.trans
      (LinearEquiv.funCongrLeft (ZMod q) (ZMod q) (finCongr hV_rank).symm)
  let G := ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)
  let Sbase : Finset (ℕ × G) :=
    (Finset.univ : Finset BType).biUnion fun b =>
      (Finset.univ.filter (fun v : V => v ∈ Psub b)).image fun v =>
        (b.1.1, (b.1.2, (0 : ZMod 2), eV v))
  let Spart : Finset (ℕ × G) :=
    (Finset.univ : Finset (Fin (kParam q p))).biUnion fun y =>
      (Finset.univ.filter (fun v : V => v ∈ Rsub y)).image fun v =>
        ((posOf (ω y)).1, ((posOf (ω y)).2, (1 : ZMod 2), eV v))
  let S : Finset (ℕ × G) := Sbase ∪ Spart
  let E : Finset (ℕ × G) :=
    (Finset.range (nParam p) ×ˢ (Finset.univ : Finset G)).filter (fun x => (x.1, x.2.1) ∉ Dgood)

  refine ⟨nParam p, h, S, E, hn30, hh_pos, ?_, ?_, ?_, ?_⟩
  · -- ∀ x ∈ S, x.1 < nParam p
    intro x hx
    rcases Finset.mem_union.mp hx with hb | hp0
    · obtain ⟨b, _, hv⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      have hb2 := b.2
      unfold baseline at hb2
      rcases Finset.mem_union.mp hb2 with h0 | hpara
      · have : b.1.1 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp h0).1
        dsimp only; rw [this]; omega
      · obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp hpara
        have : b.1.1 = j := (congrArg Prod.fst hjEq).symm
        dsimp only; rw [this]; exact (Finset.mem_Ico.mp hj).2
    · obtain ⟨y, _, hv⟩ := Finset.mem_biUnion.mp hp0
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mp (Finset.mem_product.mp (hpos_mem (ω y))).1
  · -- Coverage outside E
    intro d hd ⟨a, b2, vec⟩ hnotE
    have hDgood : (d, a) ∈ Dgood := by
      by_contra hng
      exact hnotE (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd, Finset.mem_univ _⟩, hng⟩)
    let v_target : V := eV.symm vec
    have hD_int : isInterior q p d := (Finset.mem_filter.mp (hDgood_sub (d, a) hDgood).1).2
    have hb2_cases : b2 = 0 ∨ b2 = 1 := by
      fin_cases b2
      · left; rfl
      · right; rfl
    rcases hb2_cases with rfl | rfl
    · -- Even target (b2 = 0)
      have hq1 : 1 ≤ q := (Fact.out : q.Prime).one_le
      have hp3 : 3 ≤ p := by
        have h3 : 3 ≤ 10 ^ 120 := by norm_num
        exact le_trans h3 hp120
      obtain ⟨b1, hb1, b2', hb2', h1d, h1a⟩ := interior_in_baseline_diff q p hq1 hp3 d a hD_int
      have hne : (⟨b1, hb1⟩ : BType) ≠ ⟨b2', hb2'⟩ := by
        intro heq
        have h1eq : b1.1 = b2'.1 := congrArg (fun x => x.1.1) heq
        have hd0 : d = 0 := by omega
        exact hD_int.2 (by rw [hd0]; exact dvd_zero p)
      have hmem_sup : v_target ∈ Psub ⟨b1, hb1⟩ ⊔ Psub ⟨b2', hb2'⟩ := by
        rw [hP_sup _ _ hne]; trivial
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Submodule.mem_sup.mp hmem_sup
      refine ⟨(b1.1, (b1.2, 0, eV v1)),
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨b1, hb1⟩, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩, rfl⟩⟩),
        (b2'.1, (b2'.2, 0, eV (-v2))),
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨b2', hb2'⟩, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨-v2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.neg_mem _ hv2⟩, rfl⟩⟩),
        h1d, ?_⟩
      refine Prod.ext h1a (Prod.ext (by change (0 : ZMod 2) - 0 = 0; decide) ?_)
      change eV v1 - eV (-v2) = vec
      rw [map_neg, sub_neg_eq_add, ← map_add, hv12]
      exact eV.apply_symm_apply vec
    · -- Odd target (b2 = 1)
      obtain ⟨⟨b, y⟩, hby_mem, hv_mem⟩ := hcover ⟨(d, a), hDgood⟩ v_target
      obtain ⟨vb, hvb, vy, hvy, hvby⟩ := Submodule.mem_sup.mp hv_mem
      have hm_ab := hM_ab ⟨(d, a), hDgood⟩ (b, y) hby_mem
      obtain ⟨hy_el, hwb⟩ := (Finset.mem_filter.mp hm_ab).2
      have hsp := (witB_spec p (d, a) (posOf (ω y)) hy_el).2
      rw [hwb] at hsp
      rcases hsp with ⟨h1d, h1a⟩ | ⟨h1d, h1a⟩
      · refine ⟨(b.1.1, (b.1.2, 0, eV vb)),
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨vb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩, rfl⟩⟩),
          ((posOf (ω y)).1, ((posOf (ω y)).2, 1, eV (-vy))),
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨-vy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.neg_mem _ hvy⟩, rfl⟩⟩),
          h1d, ?_⟩
        refine Prod.ext h1a (Prod.ext (by change (0 : ZMod 2) - 1 = 1; decide) ?_)
        change eV vb - eV (-vy) = vec
        rw [map_neg, sub_neg_eq_add, ← map_add, hvby]
        exact eV.apply_symm_apply vec
      · refine ⟨((posOf (ω y)).1, ((posOf (ω y)).2, 1, eV vy)),
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨vy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩, rfl⟩⟩),
          (b.1.1, (b.1.2, 0, eV (-vb))),
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨-vb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.neg_mem _ hvb⟩, rfl⟩⟩),
          h1d, ?_⟩
        refine Prod.ext h1a (Prod.ext (by change (1 : ZMod 2) - 0 = 1; decide) ?_)
        change eV vy - eV (-vb) = vec
        rw [map_neg, sub_neg_eq_add, ← map_add, add_comm vy vb, hvby]
        exact eV.apply_symm_apply vec
  · -- Normalized mark count bound: σ ≤ 1.70875
    have hcard_sub : ∀ (W : Submodule (ZMod q) V),
        (Finset.univ.filter (fun v : V => v ∈ W)).card = q ^ Module.finrank (ZMod q) W := by
      intro W
      rw [← Fintype.card_subtype (fun v : V => v ∈ W)]
      rw [Fintype.card_congr (Module.finBasis (ZMod q) W).equivFun.toEquiv,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hSbase_card : Sbase.card ≤ (baseline p).card * q ^ h := by
      calc Sbase.card
          ≤ ∑ b : BType, ((Finset.univ.filter (fun v : V => v ∈ Psub b)).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ b : BType, (Finset.univ.filter (fun v : V => v ∈ Psub b)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ _b : BType, q ^ h := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hcard_sub (Psub b), hP_rank b]
        _ = (baseline p).card * q ^ h := by simp [BType]
    have hSpart_card : Spart.card ≤ kParam q p * q ^ (h - 1) := by
      calc Spart.card
          ≤ ∑ y : Fin (kParam q p), ((Finset.univ.filter (fun v : V => v ∈ Rsub y)).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ y : Fin (kParam q p), (Finset.univ.filter (fun v : V => v ∈ Rsub y)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ _y : Fin (kParam q p), q ^ (h - 1) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hcard_sub (Rsub y), hR_rank y]
        _ = kParam q p * q ^ (h - 1) := by simp
    have hS_le : S.card ≤ (p + (N - idxA) * mParam p + kTot * sParam p) * q ^ h := by
      have hk_mul : kParam q p * q ^ (h - 1) = (kTot * sParam p) * q ^ h := by
        have hqh : q ^ h = q * q ^ (h - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hh_pos, pow_succ']
        rw [hqh]; unfold kParam; ring
      have hb_le := baseline_card_le p
      calc S.card ≤ Sbase.card + Spart.card := Finset.card_union_le _ _
        _ ≤ (baseline p).card * q ^ h + kParam q p * q ^ (h - 1) := Nat.add_le_add hSbase_card hSpart_card
        _ ≤ (p + (N - idxA) * mParam p) * q ^ h + (kTot * sParam p) * q ^ h := by
            rw [hk_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hb_le) _
        _ = (p + (N - idxA) * mParam p + kTot * sParam p) * q ^ h := by ring
    have hcard_G : Fintype.card G = 2 * p * q ^ (2 * h) := by
      simp [G, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      ring
    have hden_sqrt : Real.sqrt ((nParam p : ℝ) * (Fintype.card G : ℝ)) =
        Real.sqrt (2 * (nParam p : ℝ) * (p : ℝ)) * (q : ℝ) ^ h := by
      rw [hcard_G, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      have hq2h : ((q : ℝ) ^ (2 * h)) = ((q : ℝ) ^ h) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hq2h, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring_nf
    have hq_r_pos : (0 : ℝ) < (q : ℝ) := by have := (Fact.out : q.Prime).pos; positivity
    have hp_r_pos : (0 : ℝ) < (p : ℝ) := by have := (Fact.out : p.Prime).pos; positivity
    have hn_r_pos : (0 : ℝ) < (nParam p : ℝ) := by
      have : 0 < nParam p := by omega
      positivity
    rw [hden_sqrt, div_le_iff₀ (by positivity)]
    have hS_r : (S.card : ℝ) ≤
        ((p : ℝ) + ((N - idxA : ℕ) : ℝ) * (mParam p : ℝ) + (kTot : ℝ) * (sParam p : ℝ)) * (q : ℝ) ^ h := by
      exact_mod_cast hS_le
    have hmain_sq : ((p : ℝ) + ((N - idxA : ℕ) : ℝ) * (mParam p : ℝ) + (kTot : ℝ) * (sParam p : ℝ)) ^ 2 ≤
        ((170875 : ℝ) / 100000) ^ 2 * (2 * (nParam p : ℝ) * (p : ℝ)) := by
      have hM_r : (M : ℝ) = 120 := by unfold M; norm_num
      have hMs_r : ((M * scale : ℕ) : ℝ) = 1200000 := by unfold M scale; norm_num
      have hp_le : (p : ℝ) ≤ 120 * (mParam p : ℝ) := by
        have hr : (p : ℝ) ≤ (M : ℝ) * (mParam p : ℝ) := by exact_mod_cast hm_bounds.1
        rwa [hM_r] at hr
      have hm_le : 120 * (mParam p : ℝ) ≤ (p : ℝ) + 1200000 := by
        have hr : (M : ℝ) * (mParam p : ℝ) ≤ (p : ℝ) + ((M * scale : ℕ) : ℝ) := by
          exact_mod_cast hm_bounds.2
        rwa [hM_r, hMs_r] at hr
      have hm_eq : (mParam p : ℝ) = 10000 * (sParam p : ℝ) := by
        unfold mParam scale; push_cast; ring
      have hn_eq : (nParam p : ℝ) = 420 * (mParam p : ℝ) := by
        unfold nParam N; push_cast; ring
      have hNidx : ((N - idxA : ℕ) : ℝ) = 270 := by unfold N idxA; norm_num
      have hkTot_r : (kTot : ℝ) = 1524873 := by unfold kTot; norm_num
      have hp_big : (10 ^ 120 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp120
      rw [hNidx, hkTot_r, hn_eq]
      exact sigma_sq_arith hp_big hp_le hm_le hm_eq
    have hmain : (p : ℝ) + ((N - idxA : ℕ) : ℝ) * (mParam p : ℝ) + (kTot : ℝ) * (sParam p : ℝ) ≤
        ((170875 : ℝ) / 100000) * Real.sqrt (2 * (nParam p : ℝ) * (p : ℝ)) := by
      have hsq_rhs : (((170875 : ℝ) / 100000) * Real.sqrt (2 * (nParam p : ℝ) * (p : ℝ))) ^ 2 =
          ((170875 : ℝ) / 100000) ^ 2 * (2 * (nParam p : ℝ) * (p : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [Real.sqrt_nonneg (2 * (nParam p : ℝ) * (p : ℝ)), hsq_rhs, hmain_sq]
    calc (S.card : ℝ)
        ≤ ((p : ℝ) + ((N - idxA : ℕ) : ℝ) * (mParam p : ℝ) + (kTot : ℝ) * (sParam p : ℝ)) * (q : ℝ) ^ h := hS_r
      _ ≤ (((170875 : ℝ) / 100000) * Real.sqrt (2 * (nParam p : ℝ) * (p : ℝ))) * (q : ℝ) ^ h := by gcongr
      _ = (170875 : ℝ) / 100000 * (Real.sqrt (2 * (nParam p : ℝ) * (p : ℝ)) * (q : ℝ) ^ h) := by ring
  · -- Exceptional target fraction bound: δ ≤ 10^(-20)
    let G2 := ZMod 2 × (Fin (2 * h) → ZMod q)
    let fLift : (ℕ × ZMod p) × G2 → ℕ × G := fun x => (x.1.1, (x.1.2, x.2))
    have hfLift_inj : Function.Injective fLift := by
      intro ⟨⟨d1, a1⟩, g1⟩ ⟨⟨d2, a2⟩, g2⟩ hEq
      have hd : d1 = d2 := congrArg Prod.fst hEq
      have ha : a1 = a2 := congrArg (fun x => x.2.1) hEq
      have hg : g1 = g2 := congrArg (fun x => x.2.2) hEq
      exact Prod.ext (Prod.ext hd ha) hg
    have hE_eq_img : E = ((allTargets p \ Dgood) ×ˢ (Finset.univ : Finset G2)).image fLift := by
      ext ⟨d, a, g2⟩
      simp only [E, allTargets, fLift, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨hd, hnd⟩
        exact ⟨((d, a), g2), ⟨hd, hnd⟩, rfl⟩
      · rintro ⟨⟨⟨d', a'⟩, g2'⟩, ⟨hd', hnd'⟩, hEq⟩
        have h1 : d' = d := congrArg Prod.fst hEq
        have h2 : a' = a := congrArg (fun x => x.2.1) hEq
        subst h1; subst h2
        exact ⟨hd', hnd'⟩
    have hE_card : E.card = (allTargets p \ Dgood).card * Fintype.card G2 := by
      rw [hE_eq_img, Finset.card_image_of_injective _ hfLift_inj, Finset.card_product, Finset.card_univ]
    have hG_card : Fintype.card G = p * Fintype.card G2 := by
      change Fintype.card (ZMod p × G2) = p * Fintype.card G2
      rw [Fintype.card_prod, ZMod.card]
    have hG2_pos : (0 : ℝ) < (Fintype.card G2 : ℝ) := by
      have : 0 < Fintype.card G2 := Fintype.card_pos
      exact_mod_cast this
    have hp_r_pos : (0 : ℝ) < (p : ℝ) := by have := (Fact.out : p.Prime).pos; positivity
    have hn_r_pos : (0 : ℝ) < (nParam p : ℝ) := by
      have : 0 < nParam p := by omega
      positivity
    rw [hE_card, hG_card]
    push_cast
    have hcancel :
        ((allTargets p \ Dgood).card : ℝ) * (Fintype.card G2 : ℝ) /
            ((nParam p : ℝ) * ((p : ℝ) * (Fintype.card G2 : ℝ))) =
          ((allTargets p \ Dgood).card : ℝ) / ((nParam p : ℝ) * (p : ℝ)) := by
      field_simp [hG2_pos.ne']
    rw [hcancel, div_le_iff₀ (by positivity)]
    calc ((allTargets p \ Dgood).card : ℝ)
        ≤ ((nParam p : ℝ) * (p : ℝ)) / ((10 ^ 20 : ℕ) : ℝ) := hbad_le
      _ = (1 : ℝ) / ((10 ^ 20 : ℕ) : ℝ) * ((nParam p : ℝ) * (p : ℝ)) := by ring

end SparseRulers.SamplingMain

end



/-!
# Main Theorem: Strict Improvement on Erdős Problem #170 (`25 |A|² ≤ 73 N`)

Combines:
1. `SamplingMain.parabola_labeled_set` (LP certificate at `R = 7/2, a = 5/4, M = 120`,
   probabilistic parabola sampling, and simultaneous hyperplane cover giving `σ ≤ 1.70875`
   and `δ ≤ 10^(-20)`).
2. Iterated cyclic coordinate folding (`Patching.fold_cyclic_coord`) removing
   `Fin (2 * h) → ZMod q`, `ZMod 2`, and `ZMod p` while preserving `σ ≤ 1.70876` and `δ ≤ 10^(-18)`.
3. Erdős–Gál exceptional-band patching (`Patching.patch_exceptional_distances`), yielding
   for every `L : ℕ` a complete restricted sparse ruler `A ⊆ {0, …, N}` with `N > L` and
   `25 * A.card ^ 2 ≤ 73 * N` (i.e., `|A|² / N ≤ 73 / 25 = 2.920 < 3`).
-/

noncomputable section

open scoped BigOperators
open SparseRulers.CarryFolding SparseRulers.Patching SparseRulers.SamplingMain

namespace SparseRulers

/-- Elementary bound `(1 + x) ^ m ≤ 1 + 2 * m * x` whenever `0 ≤ x` and `m * x ≤ 1 / 2`. -/
private lemma one_add_pow_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) :
    ∀ m : ℕ, (m : ℝ) * x ≤ 1 / 2 → (1 + x) ^ m ≤ 1 + 2 * (m : ℝ) * x := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hmx
    have hmx_prev : (m : ℝ) * x ≤ 1 / 2 := by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      nlinarith
    have hih := ih hmx_prev
    have hstep : (1 + x) ^ (m + 1) = (1 + x) ^ m * (1 + x) := pow_succ (1 + x) m
    rw [hstep]
    have h1 : (1 + x) ^ m * (1 + x) ≤ (1 + 2 * (m : ℝ) * x) * (1 + x) := by
      gcongr
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (sq_nonneg x)]

/-- Transport a labeled mark set `(S, E)` along an additive group equivalence `e : G1 ≃+ G2`. -/
private lemma transport_labeled_equiv
    {G1 G2 : Type*} [AddCommGroup G1] [Fintype G1] [DecidableEq G1]
    [AddCommGroup G2] [Fintype G2] [DecidableEq G2]
    (e : G1 ≃+ G2) (n : ℕ) (S E : Finset (ℕ × G1))
    (hS_lt : ∀ x ∈ S, x.1 < n)
    (hE_cov : ∀ d < n, ∀ g : G1, (d, g) ∉ E → IsMeasured S d g) :
    ∃ (S' E' : Finset (ℕ × G2)),
      (∀ x ∈ S', x.1 < n) ∧
      (∀ d < n, ∀ g : G2, (d, g) ∉ E' → IsMeasured S' d g) ∧
      S'.card = S.card ∧
      E'.card = E.card ∧
      Fintype.card G2 = Fintype.card G1 := by
  let f : ℕ × G1 → ℕ × G2 := fun p => (p.1, e p.2)
  have hf_inj : Function.Injective f := fun ⟨a1, g1⟩ ⟨a2, g2⟩ hEq => by
    simp only [f, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (e.injective hEq.2)
  refine ⟨S.image f, E.image f, ?_, ?_,
    Finset.card_image_of_injective _ hf_inj,
    Finset.card_image_of_injective _ hf_inj,
    (Fintype.card_congr e.toEquiv).symm⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hS_lt p hp
  · intro d hd g hnotE'
    have hnotE : (d, e.symm g) ∉ E := by
      intro hmem
      apply hnotE'
      exact Finset.mem_image.mpr ⟨(d, e.symm g), hmem, by simp [f]⟩
    obtain ⟨x1, hx1, x2, hx2, h1, h2⟩ := hE_cov d hd (e.symm g) hnotE
    refine ⟨f x1, Finset.mem_image_of_mem f hx1, f x2, Finset.mem_image_of_mem f hx2, h1, ?_⟩
    change e x1.2 - e x2.2 = g
    rw [← map_sub, h2, e.apply_symm_apply]

/-- Additive equivalence peeling off coordinate `0` of `Fin (m + 1) → ZMod q`. -/
private def peelVecEquiv (G' : Type*) [AddCommGroup G'] (m q : ℕ) :
    G' × (Fin (m + 1) → ZMod q) ≃+ (G' × (Fin m → ZMod q)) × ZMod q where
  toFun p := ((p.1, fun i => p.2 i.succ), p.2 0)
  invFun p := (p.1.1, Fin.cons p.2 p.1.2)
  left_inv p := Prod.ext rfl (funext fun i => Fin.cases (by simp) (fun j => by simp) i)
  right_inv p := by
    ext
    · rfl
    · simp
    · simp
  map_add' p1 p2 := by
    ext <;> rfl

/-- Iterated cyclic coordinate folding removing `Fin m → ZMod q` (`q ≥ 2`). -/
private theorem fold_vec_zmod
    (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∀ (m : ℕ) {G' : Type*} [AddCommGroup G'] [Fintype G'] [DecidableEq G']
      (n : ℕ), 2 ≤ n →
      ∀ (S E : Finset (ℕ × (G' × (Fin m → ZMod q)))),
      (∀ x ∈ S, x.1 < n) →
      (∀ d < n, ∀ g : G' × (Fin m → ZMod q), (d, g) ∉ E → IsMeasured S d g) →
      ∀ (η : ℝ), 0 < η →
    ∃ (n' : ℕ) (S' E' : Finset (ℕ × G')),
      2 ^ m * n ≤ n' ∧
      (∀ x ∈ S', x.1 < n') ∧
      (∀ d < n', ∀ g : G', (d, g) ∉ E' → IsMeasured S' d g) ∧
      ((S'.card : ℝ) / Real.sqrt ((n' : ℝ) * (Fintype.card G' : ℝ)) ≤
        (1 + η) ^ m *
          ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G' × (Fin m → ZMod q)) : ℝ)))) ∧
      ((E'.card : ℝ) / ((n' : ℝ) * (Fintype.card G' : ℝ)) ≤
        (E.card : ℝ) / ((n : ℝ) * (Fintype.card (G' × (Fin m → ZMod q)) : ℝ)) +
          (m : ℝ) * η + (2 - 2 / (2 : ℝ) ^ m) / (n : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro G' _ _ _ n hn S E hS_lt hE_cov η hη
    let e0 : G' × (Fin 0 → ZMod q) ≃+ G' :=
      { toFun := Prod.fst
        invFun := fun g => (g, Fin.elim0)
        left_inv := fun ⟨g, v⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    obtain ⟨S', E', hlt', hcov', hSc, hEc, hGc⟩ :=
      transport_labeled_equiv e0 n S E hS_lt hE_cov
    refine ⟨n, S', E', by simp, hlt', hcov', ?_, ?_⟩
    · rw [hSc, hGc]; simp
    · rw [hEc, hGc]; simp
  | succ m ih =>
    intro G' _ _ _ n hn S E hS_lt hE_cov η hη
    -- Peel one ZMod q coordinate using peelVecEquiv
    let ePeel := peelVecEquiv G' m q
    obtain ⟨S0, E0, hS0_lt, hE0_cov, hS0c, hE0c, hG0c⟩ :=
      transport_labeled_equiv ePeel n S E hS_lt hE_cov
    -- Fold the peeled ZMod q coordinate
    obtain ⟨n1, S1, E1, hn1_ge, hS1_lt, hE1_cov, hσ1, hδ1⟩ :=
      fold_cyclic_coord n q hn hq S0 hS0_lt E0
        (fun d hd g s hnot => hE0_cov d hd (g, s) hnot) η hη
    -- Apply induction hypothesis to fold the remaining Fin m → ZMod q
    have hn1_ge2 : 2 ≤ n1 := by omega
    obtain ⟨n', S', E', hn'_ge, hS'_lt, hE'_cov, hσ', hδ'⟩ :=
      ih n1 hn1_ge2 S1 E1 hS1_lt hE1_cov η hη
    refine ⟨n', S', E', ?_, hS'_lt, hE'_cov, ?_, ?_⟩
    · calc 2 ^ (m + 1) * n = 2 ^ m * (2 * n) := by rw [pow_succ]; ring
        _ ≤ 2 ^ m * n1 := Nat.mul_le_mul_left _ hn1_ge
        _ ≤ n' := hn'_ge
    · have h1η_nn : (0 : ℝ) ≤ (1 + η) ^ m := by positivity
      calc (S'.card : ℝ) / Real.sqrt ((n' : ℝ) * (Fintype.card G' : ℝ))
          ≤ (1 + η) ^ m * ((S1.card : ℝ) / Real.sqrt ((n1 : ℝ) * (Fintype.card (G' × (Fin m → ZMod q)) : ℝ))) := hσ'
        _ ≤ (1 + η) ^ m * ((1 + η) * ((S0.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card ((G' × (Fin m → ZMod q)) × ZMod q) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hσ1 h1η_nn
        _ = (1 + η) ^ (m + 1) * ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G' × (Fin (m + 1) → ZMod q)) : ℝ))) := by
            rw [hS0c, hG0c, pow_succ]; ring
    · have hgeo_nn : (0 : ℝ) ≤ 2 - 2 / (2 : ℝ) ^ m := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hdiv : 2 / (2 : ℝ) ^ m ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hn1_r : 2 * (n : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hn1_ge
      have hdiv_n1 : (2 - 2 / (2 : ℝ) ^ m) / (n1 : ℝ) ≤ (2 - 2 / (2 : ℝ) ^ m) / (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_left hgeo_nn (by positivity) hn1_r
      have hgeo_step : 1 / (n : ℝ) + (2 - 2 / (2 : ℝ) ^ m) / (2 * (n : ℝ)) =
          (2 - 2 / (2 : ℝ) ^ (m + 1)) / (n : ℝ) := by
        rw [pow_succ]
        field_simp [show (n : ℝ) ≠ 0 by positivity, show ((2 : ℝ) ^ m) ≠ 0 by positivity]
        ring
      have hcast_m : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hE0c, hG0c] at hδ1
      rw [hcast_m]
      linarith

/-- **Main Theorem (Erdős Problem #170 — Strict Improvement `73 / 25 = 2.920 < 3`):**
For every `L : ℕ`, there exist `N > L` and a complete restricted sparse ruler
`A ⊆ {0, …, N}` with `25 * A.card ^ 2 ≤ 73 * N`. -/
theorem restricted_rulers_73_25 :
    ∀ L : ℕ, ∃ N > L, ∃ A : Finset ℕ,
      IsCompleteRestrictedRuler N A ∧ 25 * A.card ^ 2 ≤ 73 * N := by
  intro L
  -- Step 1: Pick primes q ≥ 10^40 and p ≥ 10^40 * q^2
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (10 ^ 40)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (10 ^ 40 * q ^ 2)
  haveI : Fact q.Prime := ⟨hq_prime⟩
  haveI : Fact p.Prime := ⟨hp_prime⟩
  -- Step 2: Obtain the labeled parabola + hyperplane-cover set from Section 2
  obtain ⟨n0, h, S0, E0, hn0_ge, _hh_pos, hS0_lt, hE0_cov, hσ0, hδ0⟩ :=
    parabola_labeled_set q p hq_ge hp_ge
  -- Step 3: Reassociate ZMod p × (ZMod 2 × (Fin (2 * h) → ZMod q)) ≃+ (ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)
  let eAssoc : (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)) ≃+
      ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) :=
    { toFun := fun ⟨a, b, v⟩ => ((a, b), v)
      invFun := fun ⟨⟨a, b⟩, v⟩ => (a, b, v)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Sa, Ea, hSa_lt, hEa_cov, hSac, hEac, hGac⟩ :=
    transport_labeled_equiv eAssoc n0 S0 E0 hS0_lt hE0_cov
  -- Step 4: Fold Fin (2 * h) → ZMod q, then ZMod 2, then ZMod p with per-step η = 1 / (10^20 * (2 * h + 10))
  let η : ℝ := 1 / ((10 : ℝ) ^ 20 * (2 * (h : ℝ) + 10))
  have hη_pos : 0 < η := by positivity
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hn0_ge2 : 2 ≤ n0 := by omega
  obtain ⟨n1, S1, E1, hn1_ge, hS1_lt, hE1_cov, hσ1, hδ1⟩ :=
    fold_vec_zmod q hq_ge2 (2 * h) n0 hn0_ge2 Sa Ea hSa_lt hEa_cov η hη_pos
  have hn1_ge_n0 : n0 ≤ n1 := by
    have : 1 ≤ 2 ^ (2 * h) := Nat.one_le_pow _ _ (by norm_num)
    calc n0 = 1 * n0 := by ring
      _ ≤ 2 ^ (2 * h) * n0 := Nat.mul_le_mul_right _ this
      _ ≤ n1 := hn1_ge
  have hn1_ge2 : 2 ≤ n1 := by omega
  -- Fold ZMod 2
  obtain ⟨n2, S2, E2, hn2_ge, hS2_lt, hE2_cov, hσ2, hδ2⟩ :=
    fold_cyclic_coord n1 2 hn1_ge2 (by omega) S1 hS1_lt E1
      (fun d hd g s hnot => hE1_cov d hd (g, s) hnot) η hη_pos
  have hn2_ge_n0 : n0 ≤ n2 := by omega
  have hn2_ge2 : 2 ≤ n2 := by omega
  -- Transport ZMod p ≃+ Unit × ZMod p and fold ZMod p
  let eUnit : ZMod p ≃+ Unit × ZMod p :=
    { toFun := fun a => ((), a)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨S2u, E2u, hS2u_lt, hE2u_cov, hS2uc, hE2uc, hG2uc⟩ :=
    transport_labeled_equiv eUnit n2 S2 E2 hS2_lt hE2_cov
  obtain ⟨n3, S3, E3, hn3_ge, hS3_lt, hE3_cov, hσ3, hδ3⟩ :=
    fold_cyclic_coord n2 p hn2_ge2 hp_ge2 S2u hS2u_lt E2u
      (fun d hd g s hnot => hE2u_cov d hd (g, s) hnot) η hη_pos
  have hn3_ge30 : 10 ^ 30 ≤ n3 := by omega
  -- Step 5: Project S3, E3 : Finset (ℕ × Unit) down to Finset ℕ
  let S' : Finset ℕ := S3.image Prod.fst
  let E' : Finset ℕ := E3.image Prod.fst
  have hfst_inj : Function.Injective (Prod.fst : ℕ × Unit → ℕ) := fun ⟨a1, ⟨⟩⟩ ⟨a2, ⟨⟩⟩ hEq => by
    simp only at hEq; exact Prod.ext hEq rfl
  have hS'_card : S'.card = S3.card := Finset.card_image_of_injective _ hfst_inj
  have hE'_card : E'.card = E3.card := Finset.card_image_of_injective _ hfst_inj
  have hS'_lt : ∀ x ∈ S', x < n3 := by
    intro x hx
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hx
    exact hS3_lt p0 hp0
  have hE'_cov : ∀ d < n3, d ∉ E' → ∃ x ∈ S', ∃ y ∈ S', y + d = x := by
    intro d hd hnotE'
    have hnotE3 : (d, ()) ∉ E3 := fun hmem =>
      hnotE' (Finset.mem_image.mpr ⟨(d, ()), hmem, rfl⟩)
    obtain ⟨x1, hx1, x2, hx2, hdiff, _⟩ := hE3_cov d hd () hnotE3
    exact ⟨x1.1, Finset.mem_image_of_mem _ hx1, x2.1, Finset.mem_image_of_mem _ hx2, hdiff⟩
  -- Step 6: Bound σ' ≤ 1.70876 and δ' ≤ 10^(-18)
  have hmh_bound : ((2 * h + 2 : ℕ) : ℝ) * η ≤ 1 / (10 : ℝ) ^ 20 := by
    have hcast : ((2 * h + 2 : ℕ) : ℝ) = 2 * (h : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    unfold η
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ (h : ℝ) := by positivity
    nlinarith
  have hpow_le : (1 + η) ^ (2 * h + 2) ≤ 1 + 2 / (10 : ℝ) ^ 20 := by
    have h1 := one_add_pow_le_one_add_two_mul hη_pos.le (2 * h + 2) (by linarith)
    linarith
  have hσ'_le : (S'.card : ℝ) / Real.sqrt (n3 : ℝ) ≤ (170876 : ℝ) / 100000 := by
    have hunit_card : (Fintype.card Unit : ℝ) = 1 := by simp
    have hσ3_eq : (S'.card : ℝ) / Real.sqrt (n3 : ℝ) =
        (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ)) := by
      rw [hS'_card, hunit_card, mul_one]
    rw [hσ3_eq]
    have hσ0_a : (Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ)) ≤
        (170875 : ℝ) / 100000 := by
      rw [hSac, hGac]; exact hσ0
    have hσ2u : (S2u.card : ℝ) / Real.sqrt ((n2 : ℝ) * (Fintype.card (Unit × ZMod p) : ℝ)) =
        (S2.card : ℝ) / Real.sqrt ((n2 : ℝ) * (Fintype.card (ZMod p) : ℝ)) := by
      rw [hS2uc, hG2uc]
    have hchain : (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ)) ≤
        (1 + η) ^ (2 * h + 2) *
          ((Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ))) := by
      have h1η_nn : (0 : ℝ) ≤ 1 + η := by positivity
      have hstep3 : (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ)) ≤
          (1 + η) * ((S2.card : ℝ) / Real.sqrt ((n2 : ℝ) * (Fintype.card (ZMod p) : ℝ))) := by
        rw [← hσ2u]; exact hσ3
      have hstep2 : (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ)) ≤
          (1 + η) * ((1 + η) * ((S1.card : ℝ) / Real.sqrt ((n1 : ℝ) * (Fintype.card (ZMod p × ZMod 2) : ℝ)))) :=
        hstep3.trans (mul_le_mul_of_nonneg_left hσ2 h1η_nn)
      have hstep1 : (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ)) ≤
          (1 + η) * ((1 + η) * ((1 + η) ^ (2 * h) *
            ((Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ))))) :=
        hstep2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ1 h1η_nn) h1η_nn)
      have hpow_eq : (1 + η) * ((1 + η) * (1 + η) ^ (2 * h)) = (1 + η) ^ (2 * h + 2) := by
        rw [pow_succ, pow_succ]; ring
      linarith [show (1 + η) * ((1 + η) * ((1 + η) ^ (2 * h) *
            ((Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ))))) =
          (1 + η) ^ (2 * h + 2) *
            ((Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ))) by
        rw [← hpow_eq]; ring]
    have hnn_sa : 0 ≤ (Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ)) := by
      positivity
    calc (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ))
        ≤ (1 + η) ^ (2 * h + 2) *
            ((Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ))) := hchain
      _ ≤ (1 + 2 / (10 : ℝ) ^ 20) * ((170875 : ℝ) / 100000) := by gcongr
      _ ≤ (170876 : ℝ) / 100000 := by norm_num
  have hδ'_le : (E'.card : ℝ) / (n3 : ℝ) ≤ 1 / (10 : ℝ) ^ 18 := by
    have hunit_card : (Fintype.card Unit : ℝ) = 1 := by simp
    have hδ3_eq : (E'.card : ℝ) / (n3 : ℝ) =
        (E3.card : ℝ) / ((n3 : ℝ) * (Fintype.card Unit : ℝ)) := by
      rw [hE'_card, hunit_card, mul_one]
    rw [hδ3_eq]
    rw [hEac, hGac] at hδ1
    rw [hE2uc, hG2uc] at hδ3
    have hδ0' : (E0.card : ℝ) / ((n0 : ℝ) * (Fintype.card (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)) : ℝ)) ≤
        1 / (10 : ℝ) ^ 20 := by
      have hpow20 : ((10 ^ 20 : ℕ) : ℝ) = (10 : ℝ) ^ 20 := by norm_num
      rwa [hpow20] at hδ0
    have hn0_r : (10 : ℝ) ^ 30 ≤ (n0 : ℝ) := by exact_mod_cast hn0_ge
    have hn1_r : (10 : ℝ) ^ 30 ≤ (n1 : ℝ) := by exact_mod_cast le_trans hn0_ge hn1_ge_n0
    have hn2_r : (10 : ℝ) ^ 30 ≤ (n2 : ℝ) := by exact_mod_cast le_trans hn0_ge hn2_ge_n0
    have hgeo_le : (2 - 2 / (2 : ℝ) ^ (2 * h)) / (n0 : ℝ) ≤ 2 / (10 : ℝ) ^ 30 := by
      have h1 : 2 - 2 / (2 : ℝ) ^ (2 * h) ≤ 2 := by
        have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (2 * h) := by positivity
        linarith
      calc (2 - 2 / (2 : ℝ) ^ (2 * h)) / (n0 : ℝ)
          ≤ 2 / (n0 : ℝ) := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ 2 / (10 : ℝ) ^ 30 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hn0_r
    have h1n1 : 1 / (n1 : ℝ) ≤ 1 / (10 : ℝ) ^ 30 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hn1_r
    have h1n2 : 1 / (n2 : ℝ) ≤ 1 / (10 : ℝ) ^ 30 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hn2_r
    have hsum_η : ((2 * h : ℕ) : ℝ) * η + η + η = ((2 * h + 2 : ℕ) : ℝ) * η := by
      push_cast; ring
    linarith
  -- Step 7: Apply Erdős–Gál exceptional-band patching with γ = 10^(-6)
  obtain ⟨N, A, hN_gt_L, hN1_ge, hRuler, hA_bound⟩ :=
    patch_exceptional_distances n3 (by omega) S' E' hS'_lt hE'_cov L (1 / (10 : ℝ) ^ 6) (by positivity)
  refine ⟨N, hN_gt_L, A, hRuler, ?_⟩
  -- Step 8: Deduce 25 * A.card ^ 2 ≤ 73 * N from |A| / √(N + 1) ≤ 1.70877 and N + 1 ≥ 10^30
  have hn3_r : (10 : ℝ) ^ 30 ≤ (n3 : ℝ) := by exact_mod_cast hn3_ge30
  have h1n3 : 1 / (n3 : ℝ) ≤ 1 / (10 : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hn3_r
  have hrad_le : 2 * ((E'.card : ℝ) / (n3 : ℝ)) + 1 / (n3 : ℝ) ≤ (2 / (10 : ℝ) ^ 9) ^ 2 := by
    have : (2 / (10 : ℝ) ^ 9) ^ 2 = 4 / (10 : ℝ) ^ 18 := by norm_num
    rw [this]; linarith
  have hsqrt_le : Real.sqrt (2 * ((E'.card : ℝ) / (n3 : ℝ)) + 1 / (n3 : ℝ)) ≤ 2 / (10 : ℝ) ^ 9 := by
    calc Real.sqrt (2 * ((E'.card : ℝ) / (n3 : ℝ)) + 1 / (n3 : ℝ))
        ≤ Real.sqrt ((2 / (10 : ℝ) ^ 9) ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = 2 / (10 : ℝ) ^ 9 := Real.sqrt_sq (by positivity)
  have hratio_le : (A.card : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ (170877 : ℝ) / 100000 := by
    have h1 : (1 + 1 / (10 : ℝ) ^ 6) * ((S'.card : ℝ) / Real.sqrt (n3 : ℝ)) ≤
        (1 + 1 / (10 : ℝ) ^ 6) * ((170876 : ℝ) / 100000) := by gcongr
    have h2 : (1 + 1 / (10 : ℝ) ^ 6) * ((170876 : ℝ) / 100000) + 6 * (2 / (10 : ℝ) ^ 9) ≤
        (170877 : ℝ) / 100000 := by norm_num
    linarith
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hA_le : (A.card : ℝ) ≤ ((170877 : ℝ) / 100000) * Real.sqrt ((N + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hN1_pos)).mp hratio_le
  have hA_sq : (A.card : ℝ) ^ 2 ≤ ((170877 : ℝ) / 100000) ^ 2 * ((N + 1 : ℕ) : ℝ) := by
    have hsq := sq_le_sq' (by linarith [show (0 : ℝ) ≤ (A.card : ℝ) by positivity]) hA_le
    rwa [mul_pow, Real.sq_sqrt hN1_pos.le] at hsq
  have hN_ge : (10 ^ 29 : ℝ) ≤ (N : ℝ) := by
    have : 10 ^ 30 ≤ N + 1 := le_trans hn3_ge30 hN1_ge
    have : 10 ^ 29 ≤ N := by omega
    exact_mod_cast this
  have hcastN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcastN1] at hA_sq
  have hfinal_r : (25 : ℝ) * (A.card : ℝ) ^ 2 ≤ 73 * (N : ℝ) := by
    have hcoeff : (25 : ℝ) * ((170877 : ℝ) / 100000) ^ 2 ≤ 73 - 1 / 1000 := by norm_num
    nlinarith only [hA_sq, hN_ge, hcoeff]
  exact_mod_cast hfinal_r

end SparseRulers

end


namespace RulerGaps

def gaps (r s : ℕ) : List ℕ :=
  List.replicate r 1 ++ [r+1] ++ List.replicate r (2*r+1) ++
    List.replicate s (4*r+3) ++ List.replicate (r+1) (2*r+2) ++ List.replicate r 1

def marks (r s : ℕ) := ((gaps r s).scanl (· + ·) 0).toFinset

theorem scan_bounds (l : List ℕ) (x : ℕ) :
    ∀ t ∈ l.scanl (· + ·) x, x ≤ t ∧ t ≤ x+l.sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    intro t ht
    simp only [List.scanl_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp
    · obtain ⟨h₁,h₂⟩ := ih (x+a) t ht
      simp only [List.sum_cons]
      omega

theorem scan_nodup (l : List ℕ) (x : ℕ) (hl : ∀ t ∈ l, 0 < t) :
    (l.scanl (· + ·) x).Nodup := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.scanl_cons, List.nodup_cons]
    refine ⟨?_,ih (x+a) (fun t ht => hl t (List.mem_cons_of_mem _ ht))⟩
    intro hx
    have h := (scan_bounds l (x+a) x hx).1
    have ha := hl a List.mem_cons_self
    omega

theorem gaps_pos (r s : ℕ) : ∀ t ∈ gaps r s, 0 < t := by
  intro t ht
  simp [gaps] at ht
  omega

theorem card_marks (r s : ℕ) : (marks r s).card=4*r+s+3 := by
  unfold marks
  rw [List.toFinset_card_of_nodup (scan_nodup _ _ (gaps_pos r s))]
  simp [gaps]
  omega

theorem gap_sum (r s : ℕ) : (gaps r s).sum = 4*r*(r+s+2)+3*(s+1) := by
  simp [gaps]
  ring

theorem le_span {r s t : ℕ} (ht : t ∈ marks r s) :
    t ≤ 4*r*(r+s+2)+3*(s+1) := by
  rw [←gap_sum]
  simpa using (scan_bounds (gaps r s) 0 t (List.mem_toFinset.mp ht)).2

theorem span_bound (r s : ℕ) :
    3*(4*r*(r+s+2)+3*(s+1)) ≤ (4*r+s+3)^2+3*(4*r+s+3) := by
  zify
  nlinarith [sq_nonneg (2*(r:ℤ)-s)]

end RulerGaps

namespace RulerBasics

def Full (N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a ≤ N) ∧ ∀ d : ℕ, 1 ≤ d → d ≤ N → ∃ a ∈ A, a + d ∈ A

theorem span_le_card_sq {N : ℕ} {A : Finset ℕ} (h : Full N A) : N ≤ A.card^2 := by
  classical
  have hs : Finset.Icc 1 N ⊆ (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 - p.2) := by
    intro d hd
    obtain ⟨x,hx,hxd⟩ := h.2 d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
    exact Finset.mem_image.mpr ⟨(x+d,x),Finset.mem_product.mpr ⟨hxd,hx⟩,by simp⟩
  calc N = (Finset.Icc 1 N).card := by simp
       _ ≤ _ := Finset.card_le_card hs
       _ ≤ (A ×ˢ A).card := Finset.card_image_le
       _ = _ := by simp [pow_two]

theorem ends {N : ℕ} {A : Finset ℕ} (hn : 0 < N) (ha : Full N A) : 0∈A ∧ N∈A := by
  obtain ⟨x,hx,hxn⟩ := ha.2 N hn le_rfl
  have he := ha.1 (x+N) hxn
  have : x=0 := by omega
  subst x
  exact ⟨hx,by simpa using hxn⟩

theorem all_gaps {N : ℕ} {A : Finset ℕ} (hn : 0 < N) (ha : Full N A) :
    ∀ d ≤ N, ∃ x∈A, x+d∈A := by
  intro d hd
  by_cases h : d=0
  · subst d
    exact ⟨0,(ends hn ha).1,by simpa using (ends hn ha).1⟩
  · exact ha.2 d (by omega) hd

theorem separation {N m : ℕ} (hN : 1000000 < N) (hcover : N ≤ m^2) (hsmall : 25*m^2 ≤ 73*N) :
    1000 < m ∧ m^2+3*m < 3*N := by
  have hsize : 1000 < m := by
    by_contra! hh
    have hp := Nat.pow_le_pow_left hh 2
    omega
  have hm : 1000*m ≤ m^2 := by
    simpa [pow_two] using Nat.mul_le_mul_right m hsize.le
  omega

end RulerBasics

namespace ClassRefute
open OMA.S_oeis_a395909
/- The extremal-capacity lemmas are by vidvudsc, from LeftToSolve PR 138267. -/
namespace Capacity
theorem length_bound {L : ℕ} {M : Finset ℕ} (h : IsComplete L M) : L ≤ M.card * M.card := by
  have sub : Finset.Icc 1 L ⊆ (M ×ˢ M).image (fun p : ℕ × ℕ => p.2 - p.1) := by
    intro d hd
    obtain ⟨a, ha, b, hb, hab⟩ := h.2.2.2 d hd
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, by simp; omega⟩
  have hh := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa using hh

theorem extend {L : ℕ} {M : Finset ℕ} (h : IsComplete L M) :
    IsComplete (L + 1) (insert (L + 1) M) ∧ (insert (L+1) M).card = M.card + 1 := by
  have fresh : L+1 ∉ M := fun hh => by have := h.2.2.1 _ hh; omega
  refine ⟨⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_self _ _, ?_, ?_⟩,
    Finset.card_insert_of_notMem fresh⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h'
    · exact le_rfl
    · exact (h.2.2.1 x h').trans (by omega)
  · intro d hd
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hd
    by_cases eq : d = L+1
    · exact ⟨0, Finset.mem_insert_of_mem h.1, L+1, Finset.mem_insert_self _ _, by omega⟩
    · obtain ⟨a,ha,b,hb,h'⟩ := h.2.2.2 d (Finset.mem_Icc.mpr ⟨hlo, by omega⟩)
      exact ⟨a,Finset.mem_insert_of_mem ha,b,Finset.mem_insert_of_mem hb,h'⟩

/-- From any feasible length, find a weakly longer optimal ruler which uses the whole budget. -/
theorem optimal_above {L k : ℕ} {M : Finset ℕ} (h : IsComplete L M) (hc : M.card ≤ k) :
    ∃ D ≥ L, ∃ N : Finset ℕ, N.card = k ∧ IsOptimal D N := by
  classical
  let good := (Finset.range (k*k+1)).filter (fun d => ∃ N : Finset ℕ, IsComplete d N ∧ N.card ≤ k)
  have mem {d : ℕ} {N : Finset ℕ} (hd : IsComplete d N) (hb : N.card ≤ k) : d ∈ good := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((length_bound hd).trans (Nat.mul_le_mul hb hb))), N, hd, hb⟩
  have hg : good.Nonempty := ⟨L, mem h hc⟩
  let D := good.max' hg
  have hD : D ∈ good := Finset.max'_mem _ _
  obtain ⟨N, hn, hnk⟩ := (Finset.mem_filter.mp hD).2
  have leD {d : ℕ} {P : Finset ℕ} (hp : IsComplete d P) (ht : P.card ≤ k) : d ≤ D :=
    Finset.le_max' _ _ (mem hp ht)
  have need (P : Finset ℕ) (hp : IsComplete D P) : k ≤ P.card := by
    by_contra! hl
    obtain ⟨he, hec⟩ := extend hp
    have hb := leD he (by omega)
    omega
  have exactk := le_antisymm hnk (need N hn)
  refine ⟨D, leD h hc, N, exactk, ⟨hn, fun P hp => exactk ▸ need P hp⟩, ?_⟩
  intro d hd P hp eq
  have hb := leD hp.1 (by omega)
  omega

end Capacity
end ClassRefute

namespace ClassRefute
open OMA.S_oeis_a395909 RulerGaps

theorem mem_scan_take (l : List ℕ) (x t : ℕ) :
    t ∈ l.scanl (·+·) x ↔ ∃ i ≤ l.length, t=x+(l.take i).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.scanl_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i,hi,ht⟩)
      · exact ⟨0,by simp,by simp⟩
      · exact ⟨i+1,by simpa using hi,by simpa [Nat.add_assoc] using ht⟩
    · rintro ⟨i,hi,ht⟩
      cases i with
      | zero => left; simpa using ht
      | succ i =>
        right
        exact ⟨i,by simpa using hi,by simpa [Nat.add_assoc] using ht⟩

theorem registry_marks (r s : ℕ) : marksOf (wichSegs r s) = marks r s := by
  ext t
  simp only [marksOf,marks,List.mem_toFinset,List.mem_map,List.mem_range,mem_scan_take,
    Nat.zero_add]
  change (∃ i, i < (gaps r s).length+1 ∧ ((gaps r s).take i).sum = t) ↔ _
  constructor
  · rintro ⟨i,hi,ht⟩; exact ⟨i,by omega,ht.symm⟩
  · rintro ⟨i,hi,ht⟩; exact ⟨i,by omega,ht.symm⟩

private theorem start_mem (l : List ℕ) (x : ℕ) : x ∈ l.scanl (·+·) x := by
  cases l <;> simp

private theorem split_scan (a b : List ℕ) (x t : ℕ) :
    t ∈ (a++b).scanl (·+·) x ↔
    t ∈ a.scanl (·+·) x ∨ t ∈ b.scanl (·+·) (x+a.sum) := by
  induction a generalizing x with
  | nil => simp only [List.nil_append,List.scanl_nil,List.mem_singleton,List.sum_nil,Nat.add_zero];
           exact ⟨Or.inr,fun h => h.elim (fun e => e ▸ start_mem b _) id⟩
  | cons a l ih =>
    simp only [List.cons_append,List.scanl_cons,List.mem_cons,ih,List.sum_cons,Nat.add_assoc,or_assoc]

private theorem ones (n x t : ℕ) : t ∈ (List.replicate n 1).scanl (·+·) x ↔ x ≤ t ∧ t ≤ x+n := by
  induction n generalizing x with
  | zero => simp; omega
  | succ n ih =>
    rw [List.replicate_succ,List.scanl_cons,List.mem_cons,ih]
    omega

private theorem separated (l : List ℕ) (hl : ∀ a ∈ l, 2 ≤ a) (x t : ℕ) :
    t ∈ l.scanl (·+·) x → t+1 ∉ l.scanl (·+·) x := by
  induction l generalizing x with
  | nil => simp; omega
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have hrest : ∀ b ∈ l, 2 ≤ b := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    simp only [List.scanl_cons,List.mem_cons]
    rintro (rfl|ht) (he|ht')
    · omega
    · have := (scan_bounds l (t+a) (t+1) ht').1; omega
    · have := (scan_bounds l (x+a) t ht).1; omega
    · exact ih hrest _ ht ht'

def middle (r s : ℕ) : List ℕ := [r+1] ++ List.replicate r (2*r+1) ++
  List.replicate s (4*r+3) ++ List.replicate (r+1) (2*r+2)

theorem decompose (r s : ℕ) :
    gaps r s = (List.replicate r 1 ++ middle r s) ++ List.replicate r 1 := by
  simp [gaps,middle,List.append_assoc]

theorem parts {t r s : ℕ} : t ∈ marks r s ↔
    t ≤ r ∨ t ∈ (middle r s).scanl (·+·) r ∨
    (r+(middle r s).sum ≤ t ∧ t ≤ r+(middle r s).sum+r) := by
  simp [marks,decompose,split_scan,ones,or_assoc]

theorem initial {t r s : ℕ} (h : t ≤ r) : t ∈ marks r s := parts.mpr (Or.inl h)

theorem adjacent {t r s : ℕ} (hr : 1 ≤ r) (ht : r < t)
    (ha : t ∈ marks r s) (hb : t+1 ∈ marks r s) :
    (gaps r s).sum ≤ t+r := by
  have hsep : ∀ v ∈ middle r s, 2 ≤ v := by intro v hv; simp [middle] at hv; omega
  have hend : r+(middle r s).sum ∈ (middle r s).scanl (·+·) r := by
    apply (mem_scan_take ..).mpr
    exact ⟨_,le_rfl,by simp⟩
  have h : r+(middle r s).sum ≤ t := by
    by_contra! h
    have hmid : t ∈ (middle r s).scanl (·+·) r := by rcases parts.mp ha with h'|h'|h' <;> first | exact h' | omega
    apply separated _ hsep _ _ hmid
    rcases parts.mp hb with h'|h'|h'
    · omega
    · exact h'
    · rwa [show t+1 = r+(middle r s).sum by omega]
  simp [decompose]
  omega

theorem finish_mem (r s : ℕ) : (gaps r s).sum ∈ marks r s := by
  apply parts.mpr
  right; right
  simp [decompose,Nat.add_assoc]

end ClassRefute

namespace ClassRefute
open OMA.S_oeis_a395909 RulerGaps

def rev (L : ℕ) (A : Finset ℕ) := A.image (fun x => L-x)

theorem rev_card {L : ℕ} {A : Finset ℕ} (h : ∀ x ∈ A, x ≤ L) : (rev L A).card=A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  have := h a ha
  have := h b hb
  change L-a=L-b at he
  omega

theorem mem_rev {L t : ℕ} {A : Finset ℕ} (h : ∀ x ∈ A, x ≤ L) (ht : t ≤ L) :
    t ∈ rev L A ↔ L-t ∈ A := by
  constructor
  · rintro ht'
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht'
    have := h x hx
    change L-x=t at he
    rwa [show L-t=x by omega]
  · intro hx
    exact Finset.mem_image.mpr ⟨L-t,hx,by omega⟩

theorem involution {L : ℕ} {A : Finset ℕ} (h : ∀ x ∈ A, x ≤ L) : rev L (rev L A)=A := by
  ext t
  constructor
  · intro ht
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
    obtain ⟨y,hy,hf⟩ := Finset.mem_image.mp hx
    change L-x=t at he
    change L-y=x at hf
    have := h y hy
    rwa [show t=y by omega]
  · intro ht
    have := h t ht
    exact Finset.mem_image.mpr ⟨L-t,Finset.mem_image.mpr ⟨t,ht,rfl⟩,by omega⟩

theorem complete_rev {L : ℕ} {A : Finset ℕ} (hc : IsComplete L A) : IsComplete L (rev L A) := by
  obtain ⟨hz,hL,hbd,hd⟩ := hc
  refine ⟨Finset.mem_image.mpr ⟨L,hL,by simp⟩,Finset.mem_image.mpr ⟨0,hz,by simp⟩,?_,?_⟩
  · intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    exact Nat.sub_le .. 
  · intro d h
    obtain ⟨a,ha,b,hb,hab⟩ := hd d h
    have := hbd a ha
    have := hbd b hb
    exact ⟨L-b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,L-a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,by omega⟩

theorem optimal_rev {L : ℕ} {A : Finset ℕ} (ha : IsOptimal L A) : IsOptimal L (rev L A) := by
  have he := rev_card ha.1.1.2.2.1
  exact ⟨⟨complete_rev ha.1.1,fun T ht => he ▸ ha.1.2 T ht⟩,fun n hn T ht => he ▸ ha.2 n hn T ht⟩

theorem small_step (l : List ℕ) (x L : ℕ) (h : ∀ a ∈ l, 0 < a ∧ a ≤ 7) (he : L ≤ x+l.sum) :
    L-x ≤ 7*(rev L (l.scanl (·+·) x).toFinset).card := by
  induction l generalizing x with
  | nil => simp at he; omega
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have ht : ∀ b ∈ l, 0 < b ∧ b ≤ 7 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hsum : L ≤ x+a+l.sum := by simpa [Nat.add_assoc] using he
    have hind := ih (x+a) ht hsum
    by_cases hx : L ≤ x
    · omega
    have fresh : L-x ∉ rev L (l.scanl (·+·) (x+a)).toFinset := by
      intro hin
      obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp hin
      have := (scan_bounds l (x+a) y (List.mem_toFinset.mp hy)).1
      change L-y=L-x at hy'
      omega
    change L-x ≤ 7*((((a::l).scanl (·+·) x).toFinset).image (fun z => L-z)).card
    rw [List.scanl_cons,List.toFinset_cons,Finset.image_insert]
    change L-x ≤ 7*(insert (L-x) (rev L (l.scanl (·+·) (x+a)).toFinset)).card
    rw [Finset.card_insert_of_notMem fresh]
    change L-x ≤ 7*((rev L (l.scanl (·+·) (x+a)).toFinset).card+1)
    omega

theorem reached {L r s : ℕ} {A : Finset ℕ} (hz : 0 ∈ A) (he : A = rev L (marks r s)) :
    L ≤ (gaps r s).sum := by
  rw [he] at hz
  obtain ⟨x,hx,h⟩ := Finset.mem_image.mp hz
  have hx' := (scan_bounds (gaps r s) 0 x (List.mem_toFinset.mp hx)).2
  change L-x=0 at h
  omega

theorem uncut_bound {L r s : ℕ} {A : Finset ℕ} (h : IsComplete L A)
    (he : A=rev L (marks r s)) (hs : (gaps r s).sum ≤ L) :
    3*L ≤ A.card^2+3*A.card := by
  have hL := reached h.1 he
  have eq : L=(gaps r s).sum := by omega
  have card : A.card=(marks r s).card := by
    rw [he]; apply rev_card
    intro x hx
    exact (by simpa using (scan_bounds (gaps r s) 0 x (List.mem_toFinset.mp hx)).2 : x ≤ (gaps r s).sum) |>.trans hs
  rw [eq,card,card_marks,gap_sum]
  exact span_bound r s

theorem straight_bound {L r s : ℕ} {A : Finset ℕ} (h : IsComplete L A)
    (he : A=marks r s) : 3*L ≤ A.card^2+3*A.card := by
  have hmem := h.2.1
  rw [he] at hmem
  have hs := le_span hmem
  rw [he,card_marks]
  exact (Nat.mul_le_mul_left 3 hs).trans (span_bound r s)

end ClassRefute

namespace ClassRefute
open OMA.S_oeis_a395909 RulerGaps

theorem both_clipped {L r s u v : ℕ} {A : Finset ℕ}
    (h : IsComplete L A) (hrev : A=rev L (marks r s))
    (hopp : rev L A=rev L (marks u v))
    (hru : r ≤ u) (hbulk : 7*A.card < L) : 3*L ≤ A.card^2+3*A.card := by
  have hs := reached h.1 hrev
  have hr : 2 ≤ r := by
    by_contra! hsmall
    have hstep : ∀ a ∈ gaps r s, 0 < a ∧ a ≤ 7 := by
      intro a ha
      simp [gaps] at ha
      omega
    have hb := small_step (gaps r s) 0 L hstep (by simpa using hs)
    change L-0 ≤ 7*(rev L (marks r s)).card at hb
    rw [←hrev] at hb
    omega
  have lower (t : ℕ) (ht : t ≤ r) (htL : t ≤ L) : t ∈ A := by
    have hmem : L-t ∈ rev L (marks u v) := Finset.mem_image.mpr ⟨t,initial (ht.trans hru),rfl⟩
    rw [←hopp] at hmem
    have ht' := (mem_rev h.2.2.1 (Nat.sub_le L t)).mp hmem
    rwa [show L-(L-t)=t by omega] at ht'
  have count : min r L ≤ A.card := by
    have sub : Finset.Icc 0 (min r L) ⊆ A := by
      intro t ht
      have ht' := (Finset.mem_Icc.mp ht).2
      exact lower t (ht'.trans (min_le_left ..)) (ht'.trans (min_le_right ..))
    have hh := Finset.card_le_card sub
    simp at hh
    omega
  have hrl : 2*r < L := by omega
  have from_A (k : ℕ) (hk : 0 < k) (hk' : k ≤ r) : L-k ∈ marks r s := by
    have ha := lower k hk' (by omega)
    rw [hrev] at ha
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ha
    change L-x=k at he
    rwa [show L-k=x by omega]
  have h₁ := from_A r (by omega) le_rfl
  have h₂ := from_A (r-1) (by omega) (Nat.sub_le ..)
  rw [show L-(r-1)=L-r+1 by omega] at h₂
  have ha := adjacent (by omega : 1 ≤ r) (by omega : r < L-r) h₁ h₂
  exact uncut_bound h hrev (by omega)

theorem either_bound {L : ℕ} {A : Finset ℕ} (hc : IsComplete L A)
    (hbulk : 7*A.card < L)
    (hp : ∃ r s, A=marks r s ∨ A=rev L (marks r s))
    (hq : ∃ r s, rev L A=marks r s ∨ rev L A=rev L (marks r s)) :
    3*L ≤ A.card^2+3*A.card := by
  obtain ⟨r,s,hp|hp⟩ := hp
  · exact straight_bound hc hp
  obtain ⟨u,v,hq|hq⟩ := hq
  · simpa only [rev_card hc.2.2.1] using straight_bound (complete_rev hc) hq
  by_cases hru : r ≤ u
  · exact both_clipped hc hp hq hru hbulk
  · have hinv := involution hc.2.2.1
    have hh := both_clipped (complete_rev hc) hq (hinv.trans hp) (by omega)
      (by rwa [rev_card hc.2.2.1])
    simpa only [rev_card hc.2.2.1] using hh

theorem refute
    (hex : ∀ K : ℕ, ∃ n > K, ∃ R : Finset ℕ, RulerBasics.Full n R ∧ 25*R.card^2 ≤ 73*n) :
    ¬ (∀ (L : ℕ) (A : Finset ℕ), IsOptimal L A → 13 < A.card-1 →
      ∃ r s : ℕ, A = marksOf (wichSegs r s) ∨ A = (marksOf (wichSegs r s)).image (fun x => L-x)) := by
  intro hall
  obtain ⟨n,hn,R,hR,hs⟩ := hex 1000000
  obtain ⟨hz,he⟩ := RulerBasics.ends (by omega : 0 < n) hR
  have hcomp : IsComplete n R := by
    refine ⟨hz,he,hR.1,?_⟩
    intro d hd
    obtain ⟨x,hx,hxd⟩ := hR.2 d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
    exact ⟨x,hx,x+d,hxd,rfl⟩
  obtain ⟨L,hL,A,hcard,hopt⟩ := Capacity.optimal_above hcomp (le_refl R.card)
  obtain ⟨hlarge,hsep⟩ := RulerBasics.separation hn (RulerBasics.span_le_card_sq hR) hs
  have hmass : 1000*R.card ≤ R.card^2 := by
    simpa [pow_two] using Nat.mul_le_mul_right R.card hlarge.le
  have hbulk : 7*A.card < L := by omega
  have eqrev := rev_card hopt.1.1.2.2.1
  have hp := hall L A hopt (by omega)
  have hq := hall L (rev L A) (optimal_rev hopt) (by omega)
  simp only [registry_marks] at hp hq
  have lim := either_bound hopt.1.1 hbulk hp hq
  rw [hcard] at lim
  omega
end ClassRefute

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395909.main) := ClassRefute.refute SparseRulers.restricted_rulers_73_25
