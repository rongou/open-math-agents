import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3_H2_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem 542 (`only_two`, `R3.H2.R1.H2`): uniform periodic divisor-weight proof for `8 ≤ a ≤ 28`

Proves `OMA.R_Erdos542_erdos_542_variants_only_two_R3_H2_R1.H2`: for every `n > 250000` and every
LCM-free `A ⊆ {1, …, n}` containing some `a` with `8 ≤ a ≤ 28`,
```
∑ b ∈ A, (1 : ℝ) / b ≤ 1.
```

## Proof Architecture
1. **Universal `M = 2, P = 6` Divisor-Weight Certificate:**
   For `m ∈ {1, …, n}`, assign weight `W(m) = w(⌊2n/m⌋, gcd(m, 6)) / (1000 * m)` where `w(t, d)`
   is supported on `t ∈ {2, …, 55}` and `d ∈ {1, 2, 3, 6}`.
2. **Exact Coverage & Disjointness (`A \ {a}`):**
   Since `a ∈ A` with `a ≤ 28`, every `b ∈ A.erase a` satisfies `n < lcm(a, b) ≤ 28 * b`, so
   `2 ≤ u := ⌊2n/b⌋ ≤ 55`, `q := ⌊n/b⌋ = ⌊u/2⌋ ≤ 27`, and no multiple `k * b ≤ n` (`1 ≤ k ≤ q`)
   is divisible by `a` or shared with any other `b' ∈ A.erase a`. Using `⌊2n/(k*b)⌋ = ⌊u/k⌋`,
   exact kernel-verified integer inequalities (`cov_ok`, scaled by `lcm(1..27)`) show
   `∑_{k=1}^q W(k * b) ≥ 1 / b` for every `b ∈ A.erase a`.
3. **Period-6 Telescoping Upper/Lower Bounds:**
   On each band `Ioc L_t U_t` (`L_t = ⌊2n/(t+1)⌋`, `U_t = ⌊2n/t⌋`), writing
   `∑_{gcd(m,6)=d, a ∤ m} 1/m = ∑_{gcd(m,6)=d} 1/m - (1/a) ∑_{gcd(a*k,6)=d} 1/k` keeps the
   period strictly `6` (independent of `a`), yielding uniform `O((t+1)/n)` boundary error.
4. **Elementary Rational Log Bound & Kernel Check:**
   Subdividing `log((t+1)/t)` into `B = 30` steps gives `log((t+1)/t) ≤ logUB(t) / 100000`,
   closing all 21 cases `8 ≤ a ≤ 28` simultaneously via `total_ok` (`decide +kernel`, worst
   rigorous upper bound `0.995736 < 1`).
-/

open Finset

namespace OMA.OnlyTwoSmall8To28

-- ============================================================================
-- Section 1: Explicit rational certificate (M = 2, P = 6, DEN = 1000)
-- ============================================================================

private def w1 : Array Nat :=
  #[0, 0, 1001, 1001, 0, 0, 18, 18, 18, 167, 0, 0, 143, 143, 0, 73, 73, 73, 0, 0, 74, 74, 0, 0,
    106, 106, 29, 29, 31, 31, 87, 87, 87, 87, 28, 28, 30, 30, 0, 0, 16, 16, 25, 25, 31, 56, 12,
    12, 73, 73, 67, 67, 67, 67, 44, 44]

private def w2 : Array Nat :=
  #[0, 0, 2001, 1001, 0, 0, 0, 0, 0, 155, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def w3 : Array Nat :=
  #[0, 0, 1447, 1001, 222, 4, 0, 0, 0, 149, 0, 0, 45, 45, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 19, 63,
    0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def w6 : Array Nat :=
  #[0, 0, 2001, 1037, 36, 0, 0, 0, 0, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def wInt (t d : ℕ) : ℕ :=
  if d = 1 then w1.getD t 0
  else if d = 2 then w2.getD t 0
  else if d = 3 then w3.getD t 0
  else if d = 6 then w6.getD t 0
  else 0

private def divs6 : Finset ℕ := {1, 2, 3, 6}

private def cnt6 (d : ℕ) : ℕ :=
  ((range 6).filter fun r => Nat.gcd r 6 = d).card

private def multCnt6 (a d : ℕ) : ℕ :=
  ((range 6).filter fun r => Nat.gcd (a * r) 6 = d).card

private def L27 : ℕ := 80313433200

private def logUB (t : ℕ) : ℕ :=
  ∑ j ∈ range 30, (100000 + (30 * t + j) - 1) / (30 * t + j)

private theorem dvd_L27 : ∀ k ∈ Icc 1 27, k ∣ L27 := by
  decide +kernel

private theorem cov_ok :
    ∀ g ∈ divs6, ∀ u ∈ Icc 2 55,
      1000 * L27 ≤ ∑ k ∈ Icc 1 (u / 2), wInt (u / k) (Nat.gcd (k * g) 6) * (L27 / k) := by
  decide +kernel

private theorem total_ok :
    ∀ a ∈ Icc 8 28,
      24 * 1000 * 100000 +
        ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
          (wInt t d * 4 * (cnt6 d * a - multCnt6 a d) * logUB t +
           wInt t d * 6 * a * (2 * cnt6 d + multCnt6 a d) * (t + 1)) ≤
        24 * a * 1000 * 100000 := by
  decide +kernel

private theorem cnt6_mul_ge :
    ∀ a ∈ Icc 8 28, ∀ d ∈ divs6, multCnt6 a d ≤ cnt6 d * a := by
  decide +kernel

private theorem gcd6_mod (m : ℕ) : Nat.gcd m 6 = Nat.gcd (m % 6) 6 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]

private theorem gcd6_mem (m : ℕ) : Nat.gcd m 6 ∈ divs6 := by
  rw [gcd6_mod]
  have h : ∀ r < 6, Nat.gcd r 6 ∈ divs6 := by decide
  exact h (m % 6) (Nat.mod_lt m (by decide))

private theorem gcd6_mul (k b : ℕ) :
    Nat.gcd (k * b) 6 = Nat.gcd (k * Nat.gcd b 6) 6 := by
  have hmul : ∀ x y : ℕ, Nat.gcd (x * y) 6 = Nat.gcd ((x % 6) * (y % 6)) 6 := fun x y => by
    rw [gcd6_mod (x * y), Nat.mul_mod, ← gcd6_mod ((x % 6) * (y % 6))]
  rw [hmul k b, hmul k (Nat.gcd b 6), gcd6_mod b]
  have h : ∀ r1 < 6, ∀ r2 < 6,
      Nat.gcd (r1 * r2) 6 = Nat.gcd (r1 * (Nat.gcd r2 6 % 6)) 6 := by decide
  exact h (k % 6) (Nat.mod_lt k (by decide)) (b % 6) (Nat.mod_lt b (by decide))

private theorem wInt_zero_of_not_mem {t d : ℕ} (ht : t ∉ Icc 2 55) : wInt t d = 0 := by
  have hcase : t = 0 ∨ t = 1 ∨ 56 ≤ t := by
    simp only [mem_Icc] at ht; omega
  rcases hcase with rfl | rfl | h56
  · unfold wInt; split_ifs <;> rfl
  · unfold wInt; split_ifs <;> rfl
  · have hget : ∀ (arr : Array Nat), arr.size = 56 → arr.getD t 0 = 0 := by
      intro arr hsize
      simp only [Array.getD, hsize, show ¬ t < 56 by omega, ↓reduceDIte]
    unfold wInt
    split_ifs <;> first | rfl | exact hget _ rfl

-- ============================================================================
-- Section 2: Elementary log & period-6 telescoping bounds
-- ============================================================================

private lemma inv_le_log_sub_step {x s : ℝ} (hs : 0 < s) (hxs : s < x) :
    1 / x ≤ (1 / s) * (Real.log x - Real.log (x - s)) := by
  have hx : 0 < x := by linarith
  have hxm : 0 < x - s := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (x - s) / x by positivity)
  rw [Real.log_div hxm.ne' hx.ne'] at h
  have heq : (x - s) / x - 1 = -(s / x) := by field_simp; ring
  rw [heq] at h
  have h1 : s / x ≤ Real.log x - Real.log (x - s) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / s by positivity)
  have h3 : (1 / s) * (s / x) = 1 / x := by field_simp
  linarith

private lemma log_add_sub_le_inv_step {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    (1 / s) * (Real.log (x + s) - Real.log x) ≤ 1 / x := by
  have hxs : 0 < x + s := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (x + s) / x by positivity)
  rw [Real.log_div hxs.ne' hx.ne'] at h
  have heq : (x + s) / x - 1 = s / x := by field_simp; ring
  rw [heq] at h
  have h2 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 / s by positivity)
  have h3 : (1 / s) * (s / x) = 1 / x := by field_simp
  linarith

private lemma log_ratio_le_logUB {t : ℕ} (ht : 1 ≤ t) :
    Real.log (((t : ℝ) + 1) / (t : ℝ)) ≤ (logUB t : ℝ) / 100000 := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hdiv : ((t : ℝ) + 1) / (t : ℝ) = ((30 * t + 30 : ℕ) : ℝ) / ((30 * t : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hdiv, Real.log_div (by positivity) (by positivity)]
  have htele : Real.log ((30 * t + 30 : ℕ) : ℝ) - Real.log ((30 * t : ℕ) : ℝ) =
      ∑ j ∈ range 30, (Real.log ((30 * t + j + 1 : ℕ) : ℝ) - Real.log ((30 * t + j : ℕ) : ℝ)) := by
    have hgen : ∀ m : ℕ,
        ∑ j ∈ range m, (Real.log ((30 * t + j + 1 : ℕ) : ℝ) - Real.log ((30 * t + j : ℕ) : ℝ)) =
          Real.log ((30 * t + m : ℕ) : ℝ) - Real.log ((30 * t : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have : 30 * t + (m + 1) = 30 * t + m + 1 := by omega
        rw [this]; ring
    exact (hgen 30).symm
  rw [htele]
  unfold logUB
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hmpos : 0 < 30 * t + j := by omega
  have hmR : (0 : ℝ) < ((30 * t + j : ℕ) : ℝ) := by exact_mod_cast hmpos
  have h1 := log_add_sub_le_inv_step hmR (show (0 : ℝ) < 1 by norm_num)
  have hcast : ((30 * t + j + 1 : ℕ) : ℝ) = ((30 * t + j : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hceil : (1 : ℝ) / ((30 * t + j : ℕ) : ℝ) ≤
      (((100000 + (30 * t + j) - 1) / (30 * t + j) : ℕ) : ℝ) / 100000 := by
    rw [div_le_div_iff₀ hmR (by norm_num)]
    have hnat : 100000 ≤ ((100000 + (30 * t + j) - 1) / (30 * t + j)) * (30 * t + j) := by
      have hdiv_mod := Nat.div_add_mod (100000 + (30 * t + j) - 1) (30 * t + j)
      have hmod_lt := Nat.mod_lt (100000 + (30 * t + j) - 1) hmpos
      rw [Nat.mul_comm] at hdiv_mod
      omega
    have hnatR : (100000 : ℝ) ≤
        (((100000 + (30 * t + j) - 1) / (30 * t + j) : ℕ) : ℝ) * ((30 * t + j : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  linarith

private lemma sum_mod6_upper (L U r : ℕ) (hL : 1 ≤ L) (hLU : L ≤ U) (hr : r < 6) :
    ∑ m ∈ (Ioc L U).filter (fun m => m % 6 = r), (1 : ℝ) / (m : ℝ) ≤
      (1 / 6 : ℝ) * (Real.log (U : ℝ) - Real.log (L : ℝ)) + 1 / ((L : ℝ) + 1) := by
  let S := (range (U + 1)).filter (fun k => L < 6 * k + r ∧ 6 * k + r ≤ U)
  have hImg : (Ioc L U).filter (fun m => m % 6 = r) = S.image (fun k => 6 * k + r) := by
    ext m
    simp only [S, mem_filter, mem_Ioc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨hmL, hmU⟩, hmr⟩
      refine ⟨m / 6, ⟨by omega, ?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨k, ⟨_, hkL, hkU⟩, rfl⟩
      refine ⟨⟨hkL, hkU⟩, by omega⟩
  rw [hImg, Finset.sum_image (fun a _ b _ hab => by omega)]
  by_cases hne : S.Nonempty
  · let k0 := S.min' hne
    let k1 := S.max' hne
    have hk0S : k0 ∈ S := Finset.min'_mem S hne
    have hk1S : k1 ∈ S := Finset.max'_mem S hne
    have hk0_le_k1 : k0 ≤ k1 := Finset.min'_le S k1 hk1S
    have hSeq : S = Icc k0 k1 := by
      ext k
      simp only [mem_Icc]
      constructor
      · intro hk; exact ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
      · rintro ⟨h1, h2⟩
        have h0 := (mem_filter.mp hk0S).2
        have h1' := (mem_filter.mp hk1S).2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
    have hIcc_eq : Icc k0 k1 = insert k0 (Ioc k0 k1) := by
      ext k; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
    rw [hSeq, hIcc_eq, Finset.sum_insert (by simp)]
    have hk0L : L < 6 * k0 + r := (mem_filter.mp hk0S).2.1
    have hk1U : 6 * k1 + r ≤ U := (mem_filter.mp hk1S).2.2
    have hfirst : (1 : ℝ) / ((6 * k0 + r : ℕ) : ℝ) ≤ 1 / ((L : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (by omega : L + 1 ≤ 6 * k0 + r)
    have hrest_gen : ∀ m, k0 ≤ m →
        ∑ k ∈ Ioc k0 m, (1 : ℝ) / ((6 * k + r : ℕ) : ℝ) ≤
          (1 / 6 : ℝ) * (Real.log ((6 * m + r : ℕ) : ℝ) - Real.log ((6 * k0 + r : ℕ) : ℝ)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hkj ih =>
        rw [Finset.sum_Ioc_succ_top hkj]
        have hstep := inv_le_log_sub_step (x := ((6 * (j + 1) + r : ℕ) : ℝ)) (s := 6)
          (by norm_num) (by exact_mod_cast (by omega : 6 < 6 * (j + 1) + r))
        have hsub : ((6 * (j + 1) + r : ℕ) : ℝ) - 6 = ((6 * j + r : ℕ) : ℝ) := by
          push_cast; ring
        rw [hsub] at hstep
        linarith
    have hrest := hrest_gen k1 hk0_le_k1
    have hlogU : Real.log ((6 * k1 + r : ℕ) : ℝ) ≤ Real.log (U : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 6 * k1 + r)) (by exact_mod_cast hk1U)
    have hlogL : Real.log (L : ℝ) ≤ Real.log ((6 * k0 + r : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by exact_mod_cast (by omega : L ≤ 6 * k0 + r))
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hlog : Real.log (L : ℝ) ≤ Real.log (U : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by exact_mod_cast hLU)
    have hpos : (0 : ℝ) ≤ 1 / ((L : ℝ) + 1) := by positivity
    linarith

private lemma sum_mod6_lower (L U r : ℕ) (hL : 1 ≤ L) (hr : r < 6) :
    (1 / 6 : ℝ) * (Real.log ((U : ℝ) + 1) - Real.log ((L : ℝ) + 6)) ≤
      ∑ m ∈ (Ioc L U).filter (fun m => m % 6 = r), (1 : ℝ) / (m : ℝ) := by
  by_cases hsmall : U + 1 ≤ L + 6
  · have hlog : Real.log ((U : ℝ) + 1) ≤ Real.log ((L : ℝ) + 6) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hsmall)
    have hnonneg : (0 : ℝ) ≤ ∑ m ∈ (Ioc L U).filter (fun m => m % 6 = r), (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  · let S := (range (U + 1)).filter (fun k => L < 6 * k + r ∧ 6 * k + r ≤ U)
    have hImg : (Ioc L U).filter (fun m => m % 6 = r) = S.image (fun k => 6 * k + r) := by
      ext m
      simp only [S, mem_filter, mem_Ioc, mem_image, mem_range]
      constructor
      · rintro ⟨⟨hmL, hmU⟩, hmr⟩
        refine ⟨m / 6, ⟨by omega, ?_, ?_⟩, ?_⟩ <;> omega
      · rintro ⟨k, ⟨_, hkL, hkU⟩, rfl⟩
        refine ⟨⟨hkL, hkU⟩, by omega⟩
    rw [hImg, Finset.sum_image (fun a _ b _ hab => by omega)]
    have hne : S.Nonempty := by
      let k := (L + 6 - r) / 6
      refine ⟨k, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩⟩ <;> omega
    let k0 := S.min' hne
    let k1 := S.max' hne
    have hk0S : k0 ∈ S := Finset.min'_mem S hne
    have hk1S : k1 ∈ S := Finset.max'_mem S hne
    have hk0_le_k1 : k0 ≤ k1 := Finset.min'_le S k1 hk1S
    have hSeq : S = Icc k0 k1 := by
      ext k
      simp only [mem_Icc]
      constructor
      · intro hk; exact ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
      · rintro ⟨h1, h2⟩
        have h0 := (mem_filter.mp hk0S).2
        have h1' := (mem_filter.mp hk1S).2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
    have hk0_le : 6 * k0 + r ≤ L + 6 := by
      by_contra hgt
      have hprev : k0 - 1 ∈ S := by
        have hk0_pos : 1 ≤ k0 := by omega
        have hk0U := (mem_filter.mp hk0S).2.2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
      have := Finset.min'_le S (k0 - 1) hprev
      omega
    have hk1_ge : U + 1 ≤ 6 * (k1 + 1) + r := by
      by_contra hlt
      have hnext : k1 + 1 ∈ S := by
        have hk1L := (mem_filter.mp hk1S).2.1
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
      have := Finset.le_max' S (k1 + 1) hnext
      omega
    rw [hSeq]
    have htele_gen : ∀ m, k0 ≤ m →
        (1 / 6 : ℝ) * (Real.log ((6 * (m + 1) + r : ℕ) : ℝ) - Real.log ((6 * k0 + r : ℕ) : ℝ)) ≤
          ∑ k ∈ Icc k0 m, (1 : ℝ) / ((6 * k + r : ℕ) : ℝ) := by
      have hk0pos : 0 < 6 * k0 + r := by have := (mem_filter.mp hk0S).2.1; omega
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton]
        have hstep := log_add_sub_le_inv_step (x := ((6 * k0 + r : ℕ) : ℝ)) (s := 6)
          (by exact_mod_cast hk0pos) (by norm_num)
        have hadd : ((6 * k0 + r : ℕ) : ℝ) + 6 = ((6 * (k0 + 1) + r : ℕ) : ℝ) := by
          push_cast; ring
        rw [hadd] at hstep
        exact hstep
      | succ j hkj ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hstep := log_add_sub_le_inv_step (x := ((6 * (j + 1) + r : ℕ) : ℝ)) (s := 6)
          (by exact_mod_cast (by omega : 0 < 6 * (j + 1) + r)) (by norm_num)
        have hadd : ((6 * (j + 1) + r : ℕ) : ℝ) + 6 = ((6 * (j + 1 + 1) + r : ℕ) : ℝ) := by
          push_cast; ring
        rw [hadd] at hstep
        linarith
    have htele := htele_gen k1 hk0_le_k1
    have hlogU : Real.log ((U : ℝ) + 1) ≤ Real.log ((6 * (k1 + 1) + r : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hk1_ge)
    have hlogL : Real.log ((6 * k0 + r : ℕ) : ℝ) ≤ Real.log ((L : ℝ) + 6) :=
      Real.log_le_log (by have := (mem_filter.mp hk0S).2.1; exact_mod_cast (by omega : 0 < 6 * k0 + r))
        (by exact_mod_cast hk0_le)
    linarith

private lemma band_assemble {S1 S2 logUL logU'L' logRat invL1 t1 : ℝ}
    {a c m lb : ℕ} (ha : 0 < a) (ht1 : 0 ≤ t1) (hdiff_le : m ≤ c * a)
    (hub : S1 + S2 ≤ (c : ℝ) * ((1 / 6 : ℝ) * logUL + invL1))
    (hlb : ((m : ℝ) / (6 * (a : ℝ))) * logU'L' ≤ S2)
    (hlog_ub : logUL ≤ logRat + t1 / 499000)
    (hlog_lb : logRat - 3 * (a : ℝ) * t1 / 250000 ≤ logU'L')
    (hL1 : invL1 ≤ t1 / 500000)
    (hlog_rat : logRat ≤ (lb : ℝ) / 100000) :
    S1 ≤ (((c * a - m : ℕ) : ℝ) / (6 * (a : ℝ))) * ((lb : ℝ) / 100000) +
      ((2 * c + m : ℕ) : ℝ) * t1 / 400000 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have ha_ne : (a : ℝ) ≠ 0 := haR.ne'
  have hcoeff_cast : (((c * a - m : ℕ) : ℝ) / (6 * (a : ℝ))) =
      (c : ℝ) / 6 - (m : ℝ) / (6 * (a : ℝ)) := by
    rw [Nat.cast_sub hdiff_le, Nat.cast_mul, sub_div]
    congr 1
    calc
      (c : ℝ) * (a : ℝ) / (6 * (a : ℝ))
          = ((c : ℝ) / 6) * ((a : ℝ) / (a : ℝ)) := by ring
      _ = (c : ℝ) / 6 := by rw [div_self ha_ne, mul_one]
  have hmain_mul :
      ((c : ℝ) / 6 - (m : ℝ) / (6 * (a : ℝ))) * logRat ≤
        (((c * a - m : ℕ) : ℝ) / (6 * (a : ℝ))) * ((lb : ℝ) / 100000) := by
    rw [← hcoeff_cast]
    exact mul_le_mul_of_nonneg_left hlog_rat (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hc_nonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hma_nonneg : (0 : ℝ) ≤ (m : ℝ) / (6 * (a : ℝ)) := by positivity
  have hub1 : (c : ℝ) * ((1 / 6 : ℝ) * logUL + invL1) ≤
      (c : ℝ) / 6 * logRat + (c : ℝ) * ((1 / 6 : ℝ) * (t1 / 499000) + t1 / 500000) := by
    have h1 := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hlog_ub (by norm_num : (0 : ℝ) ≤ 1 / 6)) hL1) hc_nonneg
    have h2 : (c : ℝ) * ((1 / 6 : ℝ) * (logRat + t1 / 499000) + t1 / 500000) =
        (c : ℝ) / 6 * logRat + (c : ℝ) * ((1 / 6 : ℝ) * (t1 / 499000) + t1 / 500000) := by ring
    linarith
  have hma_simp : ((m : ℝ) / (6 * (a : ℝ))) * (3 * (a : ℝ) * t1 / 250000) =
      (m : ℝ) * t1 / 500000 := by
    calc
      ((m : ℝ) / (6 * (a : ℝ))) * (3 * (a : ℝ) * t1 / 250000)
          = ((m : ℝ) * t1 / 500000) * ((a : ℝ) / (a : ℝ)) := by ring
      _ = (m : ℝ) * t1 / 500000 := by rw [div_self ha_ne, mul_one]
  have hlb1 : ((m : ℝ) / (6 * (a : ℝ))) * logRat - (m : ℝ) * t1 / 500000 ≤
      ((m : ℝ) / (6 * (a : ℝ))) * logU'L' := by
    have h1 := mul_le_mul_of_nonneg_left hlog_lb hma_nonneg
    rw [mul_sub, hma_simp] at h1
    exact h1
  have herr : (c : ℝ) * ((1 / 6 : ℝ) * (t1 / 499000) + t1 / 500000) + (m : ℝ) * t1 / 500000 ≤
      ((2 * c + m : ℕ) : ℝ) * t1 / 400000 := by
    push_cast
    nlinarith
  have hdist : ((c : ℝ) / 6 - (m : ℝ) / (6 * (a : ℝ))) * logRat =
      (c : ℝ) / 6 * logRat - ((m : ℝ) / (6 * (a : ℝ))) * logRat := by ring
  linarith

private lemma band_class_bound {n a t d : ℕ} (hn : 250000 < n)
    (ha8 : 8 ≤ a) (ha28 : a ≤ 28) (ht2 : 2 ≤ t) (ht55 : t ≤ 55) (hd : d ∈ divs6) :
    let L := 2 * n / (t + 1)
    let U := 2 * n / t
    ∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ ¬ a ∣ m), (1 : ℝ) / (m : ℝ) ≤
      (((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) / (6 * (a : ℝ))) * ((logUB t : ℝ) / 100000) +
        ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1) / 400000 := by
  intro L U
  have hL_ge : 8900 ≤ L := by
    dsimp [L]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hLU : L ≤ U := Nat.div_le_div_left (by omega) (by omega)
  have hsplit :
      (∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ ¬ a ∣ m), (1 : ℝ) / (m : ℝ)) +
        (∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ a ∣ m), (1 : ℝ) / (m : ℝ)) =
        ∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d), (1 : ℝ) / (m : ℝ) := by
    have hdisj : Disjoint
        ((Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ ¬ a ∣ m))
        ((Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ a ∣ m)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    rw [← Finset.sum_union hdisj]
    congr 1; ext m; simp only [mem_union, mem_filter]; tauto
  -- Upper bound on ∑_{gcd(m, 6) = d} 1/m
  have hub_all :
      ∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d), (1 : ℝ) / (m : ℝ) ≤
        (cnt6 d : ℝ) * ((1 / 6 : ℝ) * (Real.log (U : ℝ) - Real.log (L : ℝ)) + 1 / ((L : ℝ) + 1)) := by
    have hpart :
        ∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d), (1 : ℝ) / (m : ℝ) =
          ∑ r ∈ (range 6).filter (fun r => Nat.gcd r 6 = d),
            ∑ m ∈ (Ioc L U).filter (fun m => m % 6 = r), (1 : ℝ) / (m : ℝ) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext m
        simp only [mem_filter, mem_biUnion, mem_range]
        constructor
        · intro ⟨hm, hgd⟩
          refine ⟨m % 6, ⟨Nat.mod_lt m (by decide), (gcd6_mod m).symm.trans hgd⟩, hm, rfl⟩
        · rintro ⟨r, ⟨_, hrd⟩, hm, rfl⟩
          exact ⟨hm, (gcd6_mod m).trans hrd⟩
      · intro r1 _ r2 _ hne
        exact Finset.disjoint_left.mpr fun m h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart]
    calc
      _ ≤ ∑ _r ∈ (range 6).filter (fun r => Nat.gcd r 6 = d),
            ((1 / 6 : ℝ) * (Real.log (U : ℝ) - Real.log (L : ℝ)) + 1 / ((L : ℝ) + 1)) :=
          Finset.sum_le_sum fun r hr =>
            sum_mod6_upper L U r (by omega) hLU (mem_range.mp (mem_filter.mp hr).1)
      _ = (cnt6 d : ℝ) * ((1 / 6 : ℝ) * (Real.log (U : ℝ) - Real.log (L : ℝ)) + 1 / ((L : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
  -- Lower bound on ∑_{gcd(m, 6) = d, a | m} 1/m
  let L' := 2 * n / (a * (t + 1))
  let U' := 2 * n / (a * t)
  have hL'_eq : L / a = L' := by
    dsimp [L, L']; rw [Nat.div_div_eq_div_mul, Nat.mul_comm (t + 1) a]
  have hU'_eq : U / a = U' := by
    dsimp [U, U']; rw [Nat.div_div_eq_div_mul, Nat.mul_comm t a]
  have hL'_ge : 300 ≤ L' := by
    dsimp [L']
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have hlb_mult :
      ((multCnt6 a d : ℝ) / (6 * (a : ℝ))) * (Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6)) ≤
        ∑ m ∈ (Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ a ∣ m), (1 : ℝ) / (m : ℝ) := by
    have hImg : (Ioc L U).filter (fun m => Nat.gcd m 6 = d ∧ a ∣ m) =
        ((Ioc L' U').filter (fun k => Nat.gcd (a * k) 6 = d)).image (fun k => a * k) := by
      ext m
      simp only [mem_filter, mem_Ioc, mem_image]
      constructor
      · rintro ⟨⟨hmL, hmU⟩, hgd, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨⟨?_, ?_⟩, hgd⟩, rfl⟩
        · rw [← hL'_eq]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hmL)
        · rw [← hU'_eq]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmU)
      · rintro ⟨k, ⟨⟨hkL, hkU⟩, hgd⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, hgd, ⟨k, rfl⟩⟩
        · rw [← hL'_eq] at hkL
          rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul (by omega)).mp hkL
        · rw [← hU'_eq] at hkU
          rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hkU
    rw [hImg, Finset.sum_image (fun k1 _ k2 _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    have hpull : ∑ k ∈ (Ioc L' U').filter (fun k => Nat.gcd (a * k) 6 = d),
        (1 : ℝ) / ((a * k : ℕ) : ℝ) =
        (1 / (a : ℝ)) * ∑ k ∈ (Ioc L' U').filter (fun k => Nat.gcd (a * k) 6 = d),
          (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      push_cast; ring
    rw [hpull]
    have hpart' :
        ∑ k ∈ (Ioc L' U').filter (fun k => Nat.gcd (a * k) 6 = d), (1 : ℝ) / (k : ℝ) =
          ∑ r ∈ (range 6).filter (fun r => Nat.gcd (a * r) 6 = d),
            ∑ k ∈ (Ioc L' U').filter (fun k => k % 6 = r), (1 : ℝ) / (k : ℝ) := by
      have hgcd_mod : ∀ k : ℕ, Nat.gcd (a * (k % 6)) 6 = Nat.gcd (a * k) 6 := fun k => by
        rw [gcd6_mod (a * (k % 6)), gcd6_mod (a * k), Nat.mul_mod a (k % 6) 6, Nat.mul_mod a k 6, Nat.mod_mod]
      rw [← Finset.sum_biUnion]
      · congr 1; ext k
        simp only [mem_filter, mem_biUnion, mem_range]
        constructor
        · intro ⟨hk, hgd⟩
          exact ⟨k % 6, ⟨Nat.mod_lt k (by decide), (hgcd_mod k).trans hgd⟩, hk, rfl⟩
        · rintro ⟨r, ⟨_, hrd⟩, hk, rfl⟩
          exact ⟨hk, (hgcd_mod k).symm.trans hrd⟩
      · intro r1 _ r2 _ hne
        exact Finset.disjoint_left.mpr fun k h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart']
    have hsum_lb :
        (multCnt6 a d : ℝ) * ((1 / 6 : ℝ) * (Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6))) ≤
          ∑ r ∈ (range 6).filter (fun r => Nat.gcd (a * r) 6 = d),
            ∑ k ∈ (Ioc L' U').filter (fun k => k % 6 = r), (1 : ℝ) / (k : ℝ) := by
      calc
        _ = ∑ _r ∈ (range 6).filter (fun r => Nat.gcd (a * r) 6 = d),
              ((1 / 6 : ℝ) * (Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ _ := Finset.sum_le_sum fun r hr =>
            sum_mod6_lower L' U' r (by omega) (mem_range.mp (mem_filter.mp hr).1)
    have hmul := mul_le_mul_of_nonneg_left hsum_lb (show (0 : ℝ) ≤ 1 / (a : ℝ) by positivity)
    have hrew : (1 / (a : ℝ)) * ((multCnt6 a d : ℝ) * ((1 / 6 : ℝ) *
        (Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6)))) =
        ((multCnt6 a d : ℝ) / (6 * (a : ℝ))) *
          (Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6)) := by ring
    linarith
  -- Bound log(U) - log(L) ≤ log((t+1)/t) + (t+1) / 499000
  have hlog_ub : Real.log (U : ℝ) - Real.log (L : ℝ) ≤
      Real.log (((t : ℝ) + 1) / (t : ℝ)) + ((t : ℝ) + 1) / 499000 := by
    have hU_le : (U : ℝ) ≤ 2 * (n : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2 * n) t
    have hL_ge' : (2 * (n : ℝ) - ((t : ℝ) + 1)) / ((t : ℝ) + 1) ≤ (L : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : 2 * n < (L + 1) * (t + 1) := by
        dsimp [L]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
      have hnatR : (2 : ℝ) * n < ((L : ℝ) + 1) * ((t : ℝ) + 1) := by exact_mod_cast hnat
      linarith
    have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - ((t : ℝ) + 1) := by
      have : (250000 : ℝ) < n := by exact_mod_cast hn
      have : (t : ℝ) ≤ 55 := by exact_mod_cast ht55
      linarith
    have hratio : (U : ℝ) / (L : ℝ) ≤
        (((t : ℝ) + 1) / (t : ℝ)) * (2 * (n : ℝ) / (2 * (n : ℝ) - ((t : ℝ) + 1))) := by
      have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      have h1 : (U : ℝ) / (L : ℝ) ≤ (2 * (n : ℝ) / (t : ℝ)) /
          ((2 * (n : ℝ) - ((t : ℝ) + 1)) / ((t : ℝ) + 1)) :=
        div_le_div₀ (by positivity) hU_le (by positivity) hL_ge'
      have h2 : (2 * (n : ℝ) / (t : ℝ)) / ((2 * (n : ℝ) - ((t : ℝ) + 1)) / ((t : ℝ) + 1)) =
          (((t : ℝ) + 1) / (t : ℝ)) * (2 * (n : ℝ) / (2 * (n : ℝ) - ((t : ℝ) + 1))) := by
        field_simp
      linarith
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    have hLpos' : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [← Real.log_div hUpos.ne' hLpos'.ne']
    have hlog1 := Real.log_le_log (div_pos hUpos hLpos') hratio
    rw [Real.log_mul (by positivity) (by positivity)] at hlog1
    have hlog2 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 2 * (n : ℝ) / (2 * (n : ℝ) - ((t : ℝ) + 1)) by positivity)
    have hsub2 : 2 * (n : ℝ) / (2 * (n : ℝ) - ((t : ℝ) + 1)) - 1 =
        ((t : ℝ) + 1) / (2 * (n : ℝ) - ((t : ℝ) + 1)) := by field_simp; ring
    rw [hsub2] at hlog2
    have h499 : ((t : ℝ) + 1) / (2 * (n : ℝ) - ((t : ℝ) + 1)) ≤ ((t : ℝ) + 1) / 499000 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      have : (250000 : ℝ) < n := by exact_mod_cast hn
      have : (t : ℝ) ≤ 55 := by exact_mod_cast ht55
      linarith
    linarith
  -- Bound log(U' + 1) - log(L' + 6) ≥ log((t+1)/t) - 3 * a * (t+1) / 250000
  have hlog_lb : Real.log (((t : ℝ) + 1) / (t : ℝ)) - 3 * (a : ℝ) * ((t : ℝ) + 1) / 250000 ≤
      Real.log ((U' : ℝ) + 1) - Real.log ((L' : ℝ) + 6) := by
    have hU'_gt : 2 * (n : ℝ) / ((a : ℝ) * (t : ℝ)) ≤ (U' : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : 2 * n < (U' + 1) * (a * t) := by
        dsimp [U']; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
      have hnatR : (2 : ℝ) * n < ((U' : ℝ) + 1) * ((a : ℝ) * (t : ℝ)) := by exact_mod_cast hnat
      linarith
    have hL'_le : (L' : ℝ) + 6 ≤ (2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) /
        ((a : ℝ) * ((t : ℝ) + 1)) := by
      have h1 : (L' : ℝ) ≤ 2 * (n : ℝ) / ((a : ℝ) * ((t : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2 * n) (a * (t + 1))
      have h2 : 2 * (n : ℝ) / ((a : ℝ) * ((t : ℝ) + 1)) + 6 =
          (2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / ((a : ℝ) * ((t : ℝ) + 1)) := by
        field_simp
      linarith
    have hratio : (((t : ℝ) + 1) / (t : ℝ)) /
        ((2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / (2 * (n : ℝ))) ≤
        ((U' : ℝ) + 1) / ((L' : ℝ) + 6) := by
      have h1 : (2 * (n : ℝ) / ((a : ℝ) * (t : ℝ))) /
          ((2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / ((a : ℝ) * ((t : ℝ) + 1))) ≤
          ((U' : ℝ) + 1) / ((L' : ℝ) + 6) :=
        div_le_div₀ (by positivity) hU'_gt (by positivity) hL'_le
      have h2 : (2 * (n : ℝ) / ((a : ℝ) * (t : ℝ))) /
          ((2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / ((a : ℝ) * ((t : ℝ) + 1))) =
          (((t : ℝ) + 1) / (t : ℝ)) /
            ((2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / (2 * (n : ℝ))) := by
        field_simp
      linarith
    rw [← Real.log_div (by positivity) (by positivity)]
    have hlog1 := Real.log_le_log (by positivity) hratio
    rw [Real.log_div (by positivity) (by positivity)] at hlog1
    have hlog2 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / (2 * (n : ℝ)) by positivity)
    have hsub2 : (2 * (n : ℝ) + 6 * (a : ℝ) * ((t : ℝ) + 1)) / (2 * (n : ℝ)) - 1 =
        3 * (a : ℝ) * ((t : ℝ) + 1) / (n : ℝ) := by field_simp; ring
    rw [hsub2] at hlog2
    have h250 : 3 * (a : ℝ) * ((t : ℝ) + 1) / (n : ℝ) ≤
        3 * (a : ℝ) * ((t : ℝ) + 1) / 250000 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      exact_mod_cast (by omega : 250000 ≤ n)
    linarith
  -- Bound 1 / (L + 1) ≤ (t + 1) / 500000
  have hL1 : 1 / ((L : ℝ) + 1) ≤ ((t : ℝ) + 1) / 500000 := by
    have hnat : 2 * n < (L + 1) * (t + 1) := by
      dsimp [L]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
    have hnatR : (500000 : ℝ) ≤ ((L : ℝ) + 1) * ((t : ℝ) + 1) := by
      exact_mod_cast (by omega : 500000 ≤ (L + 1) * (t + 1))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Assemble the main term and error term cleanly (keeping cnt6 / multCnt6 / logUB opaque)
  exact band_assemble (by omega) (by positivity)
    (cnt6_mul_ge a (mem_Icc.mpr ⟨ha8, ha28⟩) d hd)
    (by rw [hsplit]; exact hub_all) hlb_mult hlog_ub hlog_lb hL1
    (log_ratio_le_logUB (t := t) (by omega))

-- ============================================================================
-- Section 3: Disjoint multiples & main proof of R3.H2.R1.H2
-- ============================================================================

private theorem small_8_to_28 (n : ℕ) (A : Finset ℕ) (hn : 250000 < n)
    (hA : Erdos542.IsLcmFree n A) (hex : ∃ a ∈ A, 8 ≤ a ∧ a ≤ 28) :
    (∑ b ∈ A, (1 : ℝ) / b) ≤ 1 := by
  classical
  obtain ⟨a, haA, ha8, ha28⟩ := hex
  let W : ℕ → ℝ := fun m => (wInt (2 * n / m) (Nat.gcd m 6) : ℝ) / (1000 * (m : ℝ))
  let pool := (Icc 1 n).filter (fun m => ¬ a ∣ m)
  let mults : ℕ → Finset ℕ := fun b => (Icc 1 (n / b)).image (fun k => k * b)
  have hcov : ∀ b ∈ A.erase a, (1 : ℝ) / (b : ℝ) ≤ ∑ m ∈ mults b, W m := by
    intro b hb
    have hbA : b ∈ A := mem_of_mem_erase hb
    have hba : b ≠ a := (mem_erase.mp hb).1
    have hb_icc := mem_Icc.mp (hA.1 hbA)
    have hb_pos : 0 < b := by omega
    have hlcm : n < Nat.lcm a b := hA.2 haA hbA hba.symm
    have hle_mul : Nat.lcm a b ≤ a * b := Nat.lcm_le_mul (by omega) hb_pos
    have hlt28 : n < 28 * b := by nlinarith
    let u := 2 * n / b
    have hu_mem : u ∈ Icc 2 55 := mem_Icc.mpr ⟨
      (Nat.le_div_iff_mul_le hb_pos).mpr (by omega),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb_pos).mpr (by omega))⟩
    have hq_eq : n / b = u / 2 := by
      dsimp [u]; rw [Nat.div_div_eq_div_mul, Nat.mul_comm b 2, Nat.mul_div_mul_left n b (by omega : 0 < 2)]
    rw [show mults b = (Icc 1 (u / 2)).image (fun k => k * b) by dsimp [mults]; rw [hq_eq]]
    rw [Finset.sum_image (fun k1 _ k2 _ h => Nat.eq_of_mul_eq_mul_right hb_pos h)]
    have hnat := cov_ok (Nat.gcd b 6) (gcd6_mem b) u hu_mem
    have hreal : (1000 * L27 : ℝ) ≤
        ∑ k ∈ Icc 1 (u / 2),
          ((wInt (u / k) (Nat.gcd (k * Nat.gcd b 6) 6) : ℝ) * ((L27 / k : ℕ) : ℝ)) := by
      exact_mod_cast hnat
    have hdiv_step : ∀ k ∈ Icc 1 (u / 2),
        ((L27 / k : ℕ) : ℝ) = (L27 : ℝ) / (k : ℝ) := by
      intro k hk
      have hk27 : k ∈ Icc 1 27 := mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by have := (mem_Icc.mp hu_mem).2; have := (mem_Icc.mp hk).2; omega⟩
      have hdvd := dvd_L27 k hk27
      have hkpos : (k : ℝ) ≠ 0 := by have := (mem_Icc.mp hk).1; positivity
      rw [eq_div_iff hkpos]
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hsum_eq :
        ∑ k ∈ Icc 1 (u / 2), W (k * b) =
          (1 / (1000 * (L27 : ℝ) * (b : ℝ))) *
            ∑ k ∈ Icc 1 (u / 2),
              ((wInt (u / k) (Nat.gcd (k * Nat.gcd b 6) 6) : ℝ) * ((L27 / k : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkpos : 0 < k := (mem_Icc.mp hk).1
      have hdiv_eq : 2 * n / (k * b) = u / k := by
        dsimp [u]; rw [Nat.div_div_eq_div_mul, Nat.mul_comm b k]
      have hgcd_eq : Nat.gcd (k * b) 6 = Nat.gcd (k * Nat.gcd b 6) 6 := gcd6_mul k b
      dsimp [W]
      rw [hdiv_eq, hgcd_eq, hdiv_step k hk]
      have hL27pos : (L27 : ℝ) ≠ 0 := by norm_num [L27]
      have hbR : (b : ℝ) ≠ 0 := by positivity
      have hkR : (k : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hsum_eq]
    have hmul := mul_le_mul_of_nonneg_left hreal (show (0 : ℝ) ≤ 1 / (1000 * (L27 : ℝ) * (b : ℝ)) by
      have : (0 : ℝ) < L27 := by norm_num [L27]
      positivity)
    have hleft : (1 / (1000 * (L27 : ℝ) * (b : ℝ))) * (1000 * (L27 : ℝ)) = 1 / (b : ℝ) := by
      have : (L27 : ℝ) ≠ 0 := by norm_num [L27]
      have : (b : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hsub_pool : ∀ b ∈ A.erase a, mults b ⊆ pool := by
    intro b hb m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    have hbA := mem_of_mem_erase hb
    have hba := (mem_erase.mp hb).1
    have hb_icc := mem_Icc.mp (hA.1 hbA)
    have hk_icc := mem_Icc.mp hk
    have hmn : k * b ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hk_icc.2
    have hkb_pos : 0 < k * b := Nat.mul_pos (by omega) (by omega)
    have hnot_dvd : ¬ a ∣ k * b := by
      intro hdvd
      have hlcm : n < Nat.lcm a b := hA.2 haA hbA hba.symm
      have hle := Nat.le_of_dvd hkb_pos (Nat.lcm_dvd hdvd (dvd_mul_left b k))
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hkb_pos, hmn⟩, hnot_dvd⟩
  have hdisj : Set.PairwiseDisjoint (A.erase a : Set ℕ) mults := by
    intro b1 hb1 b2 hb2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    obtain ⟨k1, hk1, rfl⟩ := mem_image.mp hm1
    obtain ⟨k2, hk2, heq⟩ := mem_image.mp hm2
    have hb1A := mem_of_mem_erase (mem_coe.mp hb1)
    have hb2A := mem_of_mem_erase (mem_coe.mp hb2)
    have hb1pos : 0 < b1 := (mem_Icc.mp (hA.1 hb1A)).1
    have hk1_icc := mem_Icc.mp hk1
    have hmn : k1 * b1 ≤ n := (Nat.le_div_iff_mul_le hb1pos).mp hk1_icc.2
    have hlcm : n < Nat.lcm b1 b2 := hA.2 hb1A hb2A hne
    have hkb1_pos : 0 < k1 * b1 := Nat.mul_pos (by omega) hb1pos
    have hle := Nat.le_of_dvd hkb1_pos (Nat.lcm_dvd (dvd_mul_left b1 k1) (heq ▸ dvd_mul_left b2 k2))
    omega
  have hsum_erase : ∑ b ∈ A.erase a, (1 : ℝ) / (b : ℝ) ≤ ∑ m ∈ pool, W m := by
    calc
      ∑ b ∈ A.erase a, (1 : ℝ) / (b : ℝ)
          ≤ ∑ b ∈ A.erase a, ∑ m ∈ mults b, W m := Finset.sum_le_sum hcov
      _ = ∑ m ∈ (A.erase a).biUnion mults, W m := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ m ∈ pool, W m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub_pool)
              (fun _ _ _ => by dsimp [W]; positivity)
  -- Partition `pool` by `t = 2 * n / m ∈ Icc 2 55` and `d = gcd(m, 6) ∈ divs6`
  have hpool_decomp :
      ∑ m ∈ pool, W m =
        ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
          ((wInt t d : ℝ) / 1000) *
            ∑ m ∈ (Ioc (2 * n / (t + 1)) (2 * n / t)).filter (fun m => Nat.gcd m 6 = d ∧ ¬ a ∣ m),
              (1 : ℝ) / (m : ℝ) := by
    let P2 := (Icc 2 55) ×ˢ divs6
    have hfib : ∑ m ∈ pool.filter (fun m => 2 * n / m ∈ Icc 2 55), W m =
        ∑ p ∈ P2, ∑ m ∈ (pool.filter (fun m => 2 * n / m ∈ Icc 2 55)).filter
          (fun m => (2 * n / m, Nat.gcd m 6) = p), W m := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun m hm => mem_product.mpr ⟨(mem_filter.mp hm).2, gcd6_mem m⟩) W
    have hdrop : ∑ m ∈ pool, W m = ∑ m ∈ pool.filter (fun m => 2 * n / m ∈ Icc 2 55), W m := by
      symm
      apply Finset.sum_subset (filter_subset _ pool)
      intro m hm hnm
      have hnt : 2 * n / m ∉ Icc 2 55 := fun ht => hnm (mem_filter.mpr ⟨hm, ht⟩)
      dsimp [W]; rw [wInt_zero_of_not_mem hnt]; simp
    rw [hdrop, hfib, Finset.sum_product]
    apply Finset.sum_congr rfl; intro t ht
    apply Finset.sum_congr rfl; intro d hd
    have hset : (pool.filter (fun m => 2 * n / m ∈ Icc 2 55)).filter
        (fun m => (2 * n / m, Nat.gcd m 6) = (t, d)) =
        (Ioc (2 * n / (t + 1)) (2 * n / t)).filter (fun m => Nat.gcd m 6 = d ∧ ¬ a ∣ m) := by
      have ht2 := (mem_Icc.mp ht).1
      ext m
      simp only [pool, mem_filter, mem_Icc, mem_Ioc, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨hm1, _⟩, hna⟩, _⟩, htm, hdm⟩
        have h1 : 2 * n / (t + 1) < m := by
          apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          have := Nat.lt_mul_of_div_lt (show 2 * n / m < t + 1 by omega) (by omega)
          linarith
        have h2 : m ≤ 2 * n / t := by
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          have := Nat.div_mul_le_self (2 * n) m
          rw [htm] at this; linarith
        exact ⟨⟨h1, h2⟩, hdm, hna⟩
      · rintro ⟨⟨h1, h2⟩, hdm, hna⟩
        have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h1)
        have hmn : m ≤ n := by
          have : 2 * n / t ≤ n := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
          omega
        have htm : 2 * n / m = t := by
          apply Nat.div_eq_of_lt_le
          · have := (Nat.le_div_iff_mul_le (by omega)).mp h2; linarith
          · have := (Nat.div_lt_iff_lt_mul (by omega)).mp h1; linarith
        have ht55 := (mem_Icc.mp ht).2
        exact ⟨⟨⟨⟨hm1, hmn⟩, hna⟩, ⟨by omega, by omega⟩⟩, htm, hdm⟩
    rw [hset, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m hm
    have ht2 := (mem_Icc.mp ht).1
    have ⟨hm_ioc, hdm, _⟩ := mem_filter.mp hm
    have ⟨h1, h2⟩ := mem_Ioc.mp hm_ioc
    have htm : 2 * n / m = t := by
      apply Nat.div_eq_of_lt_le
      · have := (Nat.le_div_iff_mul_le (by omega)).mp h2; linarith
      · have := (Nat.div_lt_iff_lt_mul (by omega)).mp h1; linarith
    dsimp [W]; rw [htm, hdm]; ring
  -- Apply band_class_bound on every (t, d) and close with total_ok!
  have hpool_le :
      ∑ m ∈ pool, W m ≤
        ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
          ((wInt t d : ℝ) / 1000) *
            ((((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) / (6 * (a : ℝ))) * ((logUB t : ℝ) / 100000) +
              ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1) / 400000) := by
    rw [hpool_decomp]
    apply Finset.sum_le_sum; intro t ht
    apply Finset.sum_le_sum; intro d hd
    exact mul_le_mul_of_nonneg_left
      (band_class_bound hn ha8 ha28 (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 hd)
      (by positivity)
  have htot_nat := total_ok a (mem_Icc.mpr ⟨ha8, ha28⟩)
  have htot_real :
      (24 * 1000 * 100000 : ℝ) +
        ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
          ((wInt t d : ℝ) * 4 * ((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) * (logUB t : ℝ) +
           (wInt t d : ℝ) * 6 * (a : ℝ) * ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1)) ≤
        24 * (a : ℝ) * 1000 * 100000 := by
    exact_mod_cast htot_nat
  have hscale :
      (1 : ℝ) / (a : ℝ) +
        ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
          ((wInt t d : ℝ) / 1000) *
            ((((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) / (6 * (a : ℝ))) * ((logUB t : ℝ) / 100000) +
              ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1) / 400000) =
        ((24 * 1000 * 100000 : ℝ) +
          ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
            ((wInt t d : ℝ) * 4 * ((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) * (logUB t : ℝ) +
             (wInt t d : ℝ) * 6 * (a : ℝ) * ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1))) /
          (24 * (a : ℝ) * 1000 * 100000) := by
    have ha_ne : (a : ℝ) ≠ 0 := by positivity
    rw [add_div, Finset.sum_div]
    congr 1
    · field_simp
    · apply Finset.sum_congr rfl; intro t _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro d _
      field_simp; ring
  have hbound :
      (1 : ℝ) / (a : ℝ) + ∑ m ∈ pool, W m ≤ 1 := by
    have hdiv1 :
        ((24 * 1000 * 100000 : ℝ) +
          ∑ t ∈ Icc 2 55, ∑ d ∈ divs6,
            ((wInt t d : ℝ) * 4 * ((cnt6 d * a - multCnt6 a d : ℕ) : ℝ) * (logUB t : ℝ) +
             (wInt t d : ℝ) * 6 * (a : ℝ) * ((2 * cnt6 d + multCnt6 a d : ℕ) : ℝ) * ((t : ℝ) + 1))) /
          (24 * (a : ℝ) * 1000 * 100000) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact htot_real
    linarith
  have hsplitA : ∑ b ∈ A, (1 : ℝ) / (b : ℝ) = 1 / (a : ℝ) + ∑ b ∈ A.erase a, (1 : ℝ) / (b : ℝ) :=
    (Finset.add_sum_erase A (fun b => (1 : ℝ) / (b : ℝ)) haA).symm
  linarith

end OMA.OnlyTwoSmall8To28

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R3_H2_R1.H2 :=
  fun n A hn hA hex => OMA.OnlyTwoSmall8To28.small_8_to_28 n A hn hA hex
