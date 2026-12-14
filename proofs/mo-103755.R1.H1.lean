import OMAReductions.R_mo_103755_R1

/-!
# Existence of the canonical Wiener measure on continuous real paths

We prove `OMA.R_mo_103755_R1.H1`: there exists a measure `W` on `Paths = C(ℝ≥0, ℝ)`
such that `wiener W`, i.e., `IsBrownianReal (fun t w => w t) W`.

We use the Lévy–Ciesielski (Haar/Schauder) construction on the infinite product space
`Ω = Idx → ℝ` with `μ = Measure.infinitePi (fun _ => gaussianReal 0 1)`, where
`Idx = ℕ × Option (Σ n : ℕ, Fin (2 ^ n))` indexes independent standard normal variables
for each unit interval `[m, m + 1]` and each dyadic level `(n, k)`.

1. **Exact finite covariance telescoping**: Defining the clamped ramp
   `g n j t = max 0 (min t ((j + 1) / 2^n) - j / 2^n)` and Schauder tent
   `schauder n k t = (√2)^n * (g (n+1) (2k) t - g (n+1) (2k+1) t)`, the parallelogram law gives
   `K_N(x, y) = g 0 0 x * g 0 0 y + ∑_{n < N} ∑_k schauder n k x * schauder n k y = 2^N * ∑_{j < 2^N} g N j x * g N j y`,
   which converges to `max 0 (min (min x y) 1)` as `N → ∞`.
2. **Almost-sure locally uniform convergence**: A 4th-moment Markov bound and Borel–Cantelli
   give a measurable full-measure event `Good` on which `|ω (m, some ⟨n, k⟩)| ≤ (4 / 3)^n`
   eventually for every `m`, so the partial sums converge uniformly on every compact subset
   of `ℝ≥0` to a continuous path `Φ ω ∈ C(ℝ≥0, ℝ)`. Measurability of `Φ : Ω → C(ℝ≥0, ℝ)`
   follows from `measurable_of_tendsto_metrizable`.
3. **Finite-dimensional laws**: For any finset `I : Finset ℝ≥0`, independence of coordinates
   computes `charFun` of the `N`-th partial sum explicitly; dominated convergence as `N → ∞`
   identifies the limit characteristic function with `charFun (multivariateGaussian 0 (covMatrix I))`,
   so `Measure.ext_of_charFun` shows `W = μ.map Φ` has finite-dimensional laws `projectiveFamily I`.
-/

namespace OMA.P_mo_103755_R1_H1

open MeasureTheory ProbabilityTheory TopologicalSpace Filter Set
open scoped ENNReal NNReal Topology BigOperators Classical
open OMA.S_mo_103755

noncomputable section

-- ### Part 1: Clamped dyadic ramps, Schauder tents, and exact covariance telescoping

private def g (n j : ℕ) (t : ℝ) : ℝ :=
  max 0 (min t (((j + 1 : ℕ) : ℝ) / 2 ^ n) - ((j : ℕ) : ℝ) / 2 ^ n)

private lemma continuous_g (n j : ℕ) : Continuous (g n j) := by
  unfold g
  fun_prop

private lemma g_nonneg (n j : ℕ) (t : ℝ) : 0 ≤ g n j t :=
  le_max_left _ _

private lemma g_le_inv_pow (n j : ℕ) (t : ℝ) : g n j t ≤ (1 : ℝ) / 2 ^ n := by
  unfold g
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  apply max_le (by positivity)
  have h1 : min t (((j + 1 : ℕ) : ℝ) / 2 ^ n) ≤ ((j + 1 : ℕ) : ℝ) / 2 ^ n := min_le_right _ _
  have h2 : ((j + 1 : ℕ) : ℝ) / 2 ^ n - ((j : ℕ) : ℝ) / 2 ^ n = (1 : ℝ) / 2 ^ n := by
    push_cast; ring
  linarith

private lemma g_eq_zero_of_le (n j : ℕ) {t : ℝ} (ht : t ≤ ((j : ℕ) : ℝ) / 2 ^ n) :
    g n j t = 0 := by
  unfold g
  have h1 : min t (((j + 1 : ℕ) : ℝ) / 2 ^ n) ≤ ((j : ℕ) : ℝ) / 2 ^ n :=
    (min_le_left _ _).trans ht
  exact max_eq_left (by linarith)

private lemma g_eq_inv_pow_of_ge (n j : ℕ) {t : ℝ} (ht : ((j + 1 : ℕ) : ℝ) / 2 ^ n ≤ t) :
    g n j t = (1 : ℝ) / 2 ^ n := by
  unfold g
  have hmin : min t (((j + 1 : ℕ) : ℝ) / 2 ^ n) = ((j + 1 : ℕ) : ℝ) / 2 ^ n := min_eq_right ht
  rw [hmin]
  have h2 : ((j + 1 : ℕ) : ℝ) / 2 ^ n - ((j : ℕ) : ℝ) / 2 ^ n = (1 : ℝ) / 2 ^ n := by
    push_cast; ring
  rw [h2]
  exact max_eq_right (by positivity)

private lemma g_split (n k : ℕ) (t : ℝ) :
    g n k t = g (n + 1) (2 * k) t + g (n + 1) (2 * k + 1) t := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  set a : ℝ := ((k : ℕ) : ℝ) / 2 ^ n
  set m : ℝ := ((2 * k + 1 : ℕ) : ℝ) / 2 ^ (n + 1)
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / 2 ^ n
  have ha : a = ((2 * k : ℕ) : ℝ) / 2 ^ (n + 1) := by
    dsimp [a]; push_cast; rw [pow_succ]; field_simp
  have hm : m = a + (1 : ℝ) / 2 ^ (n + 1) := by
    dsimp [a, m]; push_cast; rw [pow_succ]; field_simp
  have hb : b = ((2 * k + 1 + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := by
    dsimp [b]; push_cast; rw [pow_succ]; field_simp; ring
  have ham : a ≤ m := by rw [hm]; linarith [show (0 : ℝ) < 1 / 2 ^ (n + 1) by positivity]
  have hmb : m ≤ b := by
    have : b - m = 1 / 2 ^ (n + 1) := by
      dsimp [b, m]; push_cast; rw [pow_succ]; field_simp; ring
    linarith [show (0 : ℝ) < 1 / 2 ^ (n + 1) by positivity]
  unfold g
  rw [← ha, ← hb]
  change max 0 (min t b - a) = max 0 (min t m - a) + max 0 (min t b - m)
  by_cases h1 : t ≤ a
  · rw [min_eq_left (h1.trans (ham.trans hmb)), min_eq_left (h1.trans ham),
      max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
  · push_neg at h1
    by_cases h2 : t ≤ m
    · rw [min_eq_left (h2.trans hmb), min_eq_left h2,
        max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
    · push_neg at h2
      by_cases h3 : t ≤ b
      · rw [min_eq_left h3, min_eq_right h2.le,
          max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · push_neg at h3
        rw [min_eq_right h3.le, min_eq_right (hmb.trans h3.le),
          max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring

private def schauder0 (t : ℝ) : ℝ := g 0 0 t

private lemma continuous_schauder0 : Continuous schauder0 := continuous_g 0 0

private lemma schauder0_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : schauder0 t = 0 := by
  simpa [schauder0] using g_eq_zero_of_le 0 0 (by simpa using ht)

private lemma schauder0_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : schauder0 t = 1 := by
  simpa [schauder0] using g_eq_inv_pow_of_ge 0 0 (by simpa using ht)

private def schauder (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) : ℝ :=
  (Real.sqrt 2) ^ n * (g (n + 1) (2 * k.val) t - g (n + 1) (2 * k.val + 1) t)

private lemma continuous_schauder (n : ℕ) (k : Fin (2 ^ n)) : Continuous (schauder n k) := by
  unfold schauder
  exact continuous_const.mul ((continuous_g _ _).sub (continuous_g _ _))

private lemma schauder_eq_zero_of_le (n : ℕ) (k : Fin (2 ^ n)) {t : ℝ}
    (ht : t ≤ ((k.val : ℕ) : ℝ) / 2 ^ n) : schauder n k t = 0 := by
  unfold schauder
  have h1 : t ≤ ((2 * k.val : ℕ) : ℝ) / 2 ^ (n + 1) := by
    have : ((k.val : ℕ) : ℝ) / 2 ^ n = ((2 * k.val : ℕ) : ℝ) / 2 ^ (n + 1) := by
      push_cast; rw [pow_succ]; field_simp
    linarith
  have h2 : t ≤ ((2 * k.val + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := by
    have : ((2 * k.val : ℕ) : ℝ) / 2 ^ (n + 1) ≤ ((2 * k.val + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := by
      gcongr; norm_cast; omega
    linarith
  rw [g_eq_zero_of_le _ _ h1, g_eq_zero_of_le _ _ h2, sub_self, mul_zero]

private lemma schauder_eq_zero_of_ge (n : ℕ) (k : Fin (2 ^ n)) {t : ℝ}
    (ht : ((k.val + 1 : ℕ) : ℝ) / 2 ^ n ≤ t) : schauder n k t = 0 := by
  unfold schauder
  have hb : ((k.val + 1 : ℕ) : ℝ) / 2 ^ n = ((2 * k.val + 1 + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := by
    push_cast; rw [pow_succ]; field_simp; ring
  have h2 : ((2 * k.val + 1 + 1 : ℕ) : ℝ) / 2 ^ (n + 1) ≤ t := by linarith
  have h1 : ((2 * k.val + 1 : ℕ) : ℝ) / 2 ^ (n + 1) ≤ t := by
    have : ((2 * k.val + 1 : ℕ) : ℝ) / 2 ^ (n + 1) ≤ ((2 * k.val + 1 + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := by
      gcongr; norm_cast; omega
    linarith
  rw [g_eq_inv_pow_of_ge _ _ h1, g_eq_inv_pow_of_ge _ _ h2, sub_self, mul_zero]

private lemma schauder_eq_zero_of_le_zero (n : ℕ) (k : Fin (2 ^ n)) {t : ℝ} (ht : t ≤ 0) :
    schauder n k t = 0 :=
  schauder_eq_zero_of_le n k (ht.trans (by positivity))

private lemma schauder_eq_zero_of_one_le (n : ℕ) (k : Fin (2 ^ n)) {t : ℝ} (ht : 1 ≤ t) :
    schauder n k t = 0 := by
  apply schauder_eq_zero_of_ge n k
  have hle : ((k.val + 1 : ℕ) : ℝ) / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (Nat.succ_le_of_lt k.isLt)
  exact hle.trans ht

private lemma abs_schauder_le (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) :
    |schauder n k t| ≤ (1 / Real.sqrt 2) ^ n := by
  unfold schauder
  have hsq : 0 ≤ (Real.sqrt 2) ^ n := by positivity
  rw [abs_mul, abs_of_nonneg hsq]
  have hdiff : |g (n + 1) (2 * k.val) t - g (n + 1) (2 * k.val + 1) t| ≤ (1 : ℝ) / 2 ^ (n + 1) := by
    have ha0 := g_nonneg (n + 1) (2 * k.val) t
    have ha1 := g_le_inv_pow (n + 1) (2 * k.val) t
    have hb0 := g_nonneg (n + 1) (2 * k.val + 1) t
    have hb1 := g_le_inv_pow (n + 1) (2 * k.val + 1) t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc (Real.sqrt 2) ^ n * |g (n + 1) (2 * k.val) t - g (n + 1) (2 * k.val + 1) t|
      ≤ (Real.sqrt 2) ^ n * (1 / 2 ^ (n + 1)) := by gcongr
    _ ≤ (Real.sqrt 2) ^ n * (1 / 2 ^ n) := by
        have h1 : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 / 2 ^ n :=
          one_div_le_one_div_of_le (by positivity) (by rw [pow_succ]; linarith [show (0 : ℝ) < 2 ^ n by positivity])
        exact mul_le_mul_of_nonneg_left h1 hsq
    _ = (1 / Real.sqrt 2) ^ n := by
        have h2 : (2 : ℝ) ^ n = (Real.sqrt 2) ^ n * (Real.sqrt 2) ^ n := by
          rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
        have hs : (Real.sqrt 2) ^ n ≠ 0 := by positivity
        rw [one_div_pow, h2]
        field_simp [hs]

/-- At each level `n` and point `t`, at most one `k : Fin (2 ^ n)` has `schauder n k t ≠ 0`. -/
private lemma schauder_disjoint (n : ℕ) (t : ℝ) {k₁ k₂ : Fin (2 ^ n)} (hne : k₁ ≠ k₂) :
    schauder n k₁ t = 0 ∨ schauder n k₂ t = 0 := by
  have hval : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hle : ((k₁.val + 1 : ℕ) : ℝ) / 2 ^ n ≤ ((k₂.val : ℕ) : ℝ) / 2 ^ n := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
    rcases le_total t (((k₁.val + 1 : ℕ) : ℝ) / 2 ^ n) with ht | ht
    · exact Or.inr (schauder_eq_zero_of_le n k₂ (ht.trans hle))
    · exact Or.inl (schauder_eq_zero_of_ge n k₁ ht)
  · have hle : ((k₂.val + 1 : ℕ) : ℝ) / 2 ^ n ≤ ((k₁.val : ℕ) : ℝ) / 2 ^ n := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
    rcases le_total t (((k₂.val + 1 : ℕ) : ℝ) / 2 ^ n) with ht | ht
    · exact Or.inl (schauder_eq_zero_of_le n k₁ (ht.trans hle))
    · exact Or.inr (schauder_eq_zero_of_ge n k₂ ht)

private lemma abs_sum_schauder_le (n : ℕ) (c : Fin (2 ^ n) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ k, |c k| ≤ B) (t : ℝ) :
    |∑ k : Fin (2 ^ n), c k * schauder n k t| ≤ B * (1 / Real.sqrt 2) ^ n := by
  by_cases hex : ∃ k₀ : Fin (2 ^ n), schauder n k₀ t ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hex
    have hsum : ∑ k : Fin (2 ^ n), c k * schauder n k t = c k₀ * schauder n k₀ t := by
      rw [Finset.sum_eq_single k₀]
      · intro k _ hk
        rcases schauder_disjoint n t hk with h0 | h0
        · rw [h0, mul_zero]
        · exact absurd h0 hk₀
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hsum, abs_mul]
    exact mul_le_mul (hc k₀) (abs_schauder_le n k₀ t) (abs_nonneg _) hB
  · push_neg at hex
    have hsum : ∑ k : Fin (2 ^ n), c k * schauder n k t = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hex k, mul_zero]
    rw [hsum, abs_zero]
    positivity

/-- Finite covariance kernel at level `N` on `[0, 1]`. -/
private def K_ker (N : ℕ) (x y : ℝ) : ℝ :=
  schauder0 x * schauder0 y +
    ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), schauder n k x * schauder n k y

/-- Exact telescoping identity for the Schauder covariance kernel. -/
private lemma K_ker_eq (N : ℕ) (x y : ℝ) :
    K_ker N x y = (2 : ℝ) ^ N * ∑ j : Fin (2 ^ N), g N j.val x * g N j.val y := by
  induction N with
  | zero =>
    unfold K_ker schauder0
    simp
  | succ N ih =>
    unfold K_ker
    rw [Finset.sum_range_succ, ← add_assoc]
    change K_ker N x y + ∑ k : Fin (2 ^ N), schauder N k x * schauder N k y = _
    rw [ih]
    have hstep : (2 : ℝ) ^ N * ∑ k : Fin (2 ^ N), g N k.val x * g N k.val y +
        ∑ k : Fin (2 ^ N), schauder N k x * schauder N k y =
        (2 : ℝ) ^ (N + 1) * ∑ k : Fin (2 ^ N),
          (g (N + 1) (2 * k.val) x * g (N + 1) (2 * k.val) y +
            g (N + 1) (2 * k.val + 1) x * g (N + 1) (2 * k.val + 1) y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold schauder
      rw [g_split N k.val x, g_split N k.val y]
      have hsq : (Real.sqrt 2) ^ N * (Real.sqrt 2) ^ N = (2 : ℝ) ^ N := by
        rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
      have hpow : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
      rw [hpow]
      set a := g (N + 1) (2 * k.val) x
      set b := g (N + 1) (2 * k.val + 1) x
      set c := g (N + 1) (2 * k.val) y
      set d := g (N + 1) (2 * k.val + 1) y
      calc (2 : ℝ) ^ N * ((a + b) * (c + d)) +
            (Real.sqrt 2) ^ N * (a - b) * ((Real.sqrt 2) ^ N * (c - d))
          = (2 : ℝ) ^ N * ((a + b) * (c + d)) +
            ((Real.sqrt 2) ^ N * (Real.sqrt 2) ^ N) * ((a - b) * (c - d)) := by ring
        _ = (2 : ℝ) ^ N * ((a + b) * (c + d) + (a - b) * (c - d)) := by rw [hsq]; ring
        _ = 2 * (2 : ℝ) ^ N * (a * c + b * d) := by ring
    rw [hstep]
    congr 1
    -- Reindex ∑ j : Fin (2^(N+1)) into pairs (2k, 2k+1) for k : Fin (2^N)
    rw [Fin.sum_univ_eq_sum_range (fun j => g (N + 1) j x * g (N + 1) j y),
      Fin.sum_univ_eq_sum_range (fun k =>
        g (N + 1) (2 * k) x * g (N + 1) (2 * k) y +
          g (N + 1) (2 * k + 1) x * g (N + 1) (2 * k + 1) y)]
    rw [pow_succ, mul_comm (2 ^ N) 2]
    clear ih hstep
    induction (2 ^ N) with
    | zero => simp
    | succ m ihm =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ihm, add_assoc]

private lemma tendsto_K_ker (x y : ℝ) :
    Tendsto (fun N => K_ker N x y) atTop (𝓝 (max 0 (min (min x y) 1))) := by
  -- WLOG x ≤ y by symmetry
  suffices hsym : ∀ a b : ℝ, a ≤ b →
      Tendsto (fun N => K_ker N a b) atTop (𝓝 (max 0 (min a 1))) by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy]; exact hsym x y hxy
    · rw [min_eq_right hyx]
      have hcomm : (fun N => K_ker N x y) = (fun N => K_ker N y x) := by
        ext N; unfold K_ker
        rw [mul_comm (schauder0 x)]
        congr 1
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hcomm]; exact hsym y x hyx
  intro a b hab
  have hbound : ∀ N : ℕ, |K_ker N a b - max 0 (min a 1)| ≤ (1 : ℝ) / 2 ^ N := by
    intro N
    rw [K_ker_eq N a b]
    -- Compare 2^N * ∑_{j < 2^N} g N j a * g N j b with ∑_{j < 2^N} g N j a = max 0 (min a 1)
    have hsum_g : ∑ j : Fin (2 ^ N), g N j.val a = max 0 (min a 1) := by
      have hrec : ∀ n : ℕ, ∑ j : Fin (2 ^ n), g n j.val a = g 0 0 a := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [← ihn]
          rw [Fin.sum_univ_eq_sum_range (fun j => g (n + 1) j a),
            Fin.sum_univ_eq_sum_range (fun k => g n k a)]
          have hpair : ∀ m : ℕ, ∑ j ∈ Finset.range (2 * m), g (n + 1) j a =
              ∑ k ∈ Finset.range m, g n k a := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, ← ihm, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
                Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, ← g_split n m a]
          rw [pow_succ, mul_comm (2 ^ n) 2]
          exact hpair (2 ^ n)
      rw [hrec N]
      unfold g
      simp
    rw [← hsum_g, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm_nonpos : ∀ j : Fin (2 ^ N),
        (2 : ℝ) ^ N * (g N j.val a * g N j.val b) - g N j.val a ≤ 0 := by
      intro j
      have hg0 := g_nonneg N j.val a
      have hgb := g_le_inv_pow N j.val b
      have hmul : (2 : ℝ) ^ N * g N j.val b ≤ 1 := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        calc (2 : ℝ) ^ N * g N j.val b ≤ (2 : ℝ) ^ N * (1 / 2 ^ N) := by gcongr
          _ = 1 := by field_simp [hpos.ne']
      nlinarith
    -- Every term except at most ONE j₀ (where j₀/2^N < a < (j₀+1)/2^N) is ZERO!
    have hterm_eq : ∀ j : Fin (2 ^ N),
        ¬ (((j.val : ℕ) : ℝ) / 2 ^ N < a ∧ a < ((j.val + 1 : ℕ) : ℝ) / 2 ^ N) →
        (2 : ℝ) ^ N * (g N j.val a * g N j.val b) - g N j.val a = 0 := by
      intro j hj
      by_cases h1 : a ≤ ((j.val : ℕ) : ℝ) / 2 ^ N
      · rw [g_eq_zero_of_le N j.val h1]; ring
      · push_neg at h1
        have h2 : ((j.val + 1 : ℕ) : ℝ) / 2 ^ N ≤ a := by
          by_contra hlt; push_neg at hlt; exact hj ⟨h1, hlt⟩
        have h2b : ((j.val + 1 : ℕ) : ℝ) / 2 ^ N ≤ b := h2.trans hab
        rw [g_eq_inv_pow_of_ge N j.val h2b]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        field_simp [hpos.ne']; ring
    have huniq : ∀ j₁ j₂ : Fin (2 ^ N),
        (((j₁.val : ℕ) : ℝ) / 2 ^ N < a ∧ a < ((j₁.val + 1 : ℕ) : ℝ) / 2 ^ N) →
        (((j₂.val : ℕ) : ℝ) / 2 ^ N < a ∧ a < ((j₂.val + 1 : ℕ) : ℝ) / 2 ^ N) → j₁ = j₂ := by
      intro j₁ j₂ h₁ h₂
      apply Fin.ext
      have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have h12 : ((j₁.val : ℕ) : ℝ) < ((j₂.val + 1 : ℕ) : ℝ) := by
        have := h₁.1.trans h₂.2
        rwa [div_lt_div_iff_of_pos_right hpos] at this
      have h21 : ((j₂.val : ℕ) : ℝ) < ((j₁.val + 1 : ℕ) : ℝ) := by
        have := h₂.1.trans h₁.2
        rwa [div_lt_div_iff_of_pos_right hpos] at this
      have h12' : j₁.val < j₂.val + 1 := by exact_mod_cast h12
      have h21' : j₂.val < j₁.val + 1 := by exact_mod_cast h21
      omega
    by_cases hex : ∃ j₀ : Fin (2 ^ N),
        ((j₀.val : ℕ) : ℝ) / 2 ^ N < a ∧ a < ((j₀.val + 1 : ℕ) : ℝ) / 2 ^ N
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsum_eq : ∑ j : Fin (2 ^ N), ((2 : ℝ) ^ N * (g N j.val a * g N j.val b) - g N j.val a) =
          (2 : ℝ) ^ N * (g N j₀.val a * g N j₀.val b) - g N j₀.val a := by
        rw [Finset.sum_eq_single j₀]
        · intro j _ hne
          exact hterm_eq j fun hj => hne (huniq j j₀ hj hj₀)
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hsum_eq]
      have hle0 := hterm_nonpos j₀
      have hga0 := g_nonneg N j₀.val a
      have hgb0 := g_nonneg N j₀.val b
      have hga1 := g_le_inv_pow N j₀.val a
      have hge : -(1 / (2 : ℝ) ^ N) ≤ (2 : ℝ) ^ N * (g N j₀.val a * g N j₀.val b) - g N j₀.val a := by
        have hmul0 : 0 ≤ (2 : ℝ) ^ N * (g N j₀.val a * g N j₀.val b) := by positivity
        linarith
      exact abs_le.mpr ⟨hge, hle0.trans (by positivity)⟩
    · push_neg at hex
      have hsum0 : ∑ j : Fin (2 ^ N), ((2 : ℝ) ^ N * (g N j.val a * g N j.val b) - g N j.val a) = 0 :=
        Finset.sum_eq_zero fun j _ => hterm_eq j (fun hj => (hex j hj.1).not_gt hj.2)
      rw [hsum0, abs_zero]
      positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgeom : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), one_div_pow] at h1
  rw [Real.dist_eq]
  exact (hbound N).trans_lt h1

private lemma sum_clamped_eq (M : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hzM : z ≤ M) :
    ∑ m ∈ Finset.range M, max 0 (min (z - (m : ℝ)) 1) = z := by
  induction M generalizing z with
  | zero =>
    simp only [Nat.cast_zero] at hzM
    simp [le_antisymm hzM hz0]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases hle : z ≤ (M : ℝ)
    · have hlast : max 0 (min (z - (M : ℝ)) 1) = 0 := by
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [hlast, add_zero]
      exact ih hz0 hle
    · push_neg at hle
      have hsum : ∑ m ∈ Finset.range M, max 0 (min (z - (m : ℝ)) 1) = (M : ℝ) := by
        have hterm : ∀ m ∈ Finset.range M, max 0 (min (z - (m : ℝ)) 1) = 1 := fun m hm => by
          have hm' : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm)
          rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hlast : max 0 (min (z - (M : ℝ)) 1) = z - (M : ℝ) := by
        have hzM' : z ≤ (M : ℝ) + 1 := by simpa using hzM
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [hsum, hlast]
      ring

-- ### Part 2: Probability space of i.i.d. standard Gaussians and Borel–Cantelli

private abbrev Idx := ℕ × Option (Σ n : ℕ, Fin (2 ^ n))
private abbrev Ω := Idx → ℝ

private def μ : Measure Ω :=
  Measure.infinitePi (fun _ : Idx => gaussianReal 0 1)

private instance : IsProbabilityMeasure μ := by
  unfold μ; infer_instance

private lemma mp_eval (i : Idx) : MeasurePreserving (fun ω : Ω => ω i) μ (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ : Idx => gaussianReal 0 1) i

private def Bad (m n : ℕ) : Set Ω :=
  ⋃ k : Fin (2 ^ n), {ω : Ω | (4 / 3 : ℝ) ^ n < |ω (m, some ⟨n, k⟩)|}

private lemma measurableSet_Bad (m n : ℕ) : MeasurableSet (Bad m n) :=
  MeasurableSet.iUnion fun k =>
    measurableSet_lt measurable_const ((measurable_pi_apply _).norm)

private def GoodBlock (m : ℕ) : Set Ω :=
  ⋃ N₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : N₀ ≤ n), (Bad m n)ᶜ

private def Good : Set Ω := ⋂ m : ℕ, GoodBlock m

private lemma measurableSet_GoodBlock (m : ℕ) : MeasurableSet (GoodBlock m) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => (measurableSet_Bad m n).compl

private lemma measurableSet_Good : MeasurableSet Good :=
  MeasurableSet.iInter measurableSet_GoodBlock

private lemma gaussianReal_fourth_moment_lt_top :
    ∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂(gaussianReal 0 1) < ∞ := by
  have hmem : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) :=
    IsGaussian.memLp_id (gaussianReal 0 1) 4 (by norm_num)
  have hlt := hmem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hlt
  simp only [ENNReal.toReal_ofNat, one_div, id_eq] at hlt
  have hpow : (∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1)) ^ (4⁻¹ : ℝ) < ∞ := hlt
  have h4 : (∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1)) < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)] at hpow
    exact lt_irrefl ∞ hpow
  have h4' : (fun x : ℝ => ‖x‖ₑ ^ (4 : ℕ)) = (fun x : ℝ => ‖x‖ₑ ^ (4 : ℝ)) := by
    ext x; exact (ENNReal.rpow_natCast _ 4).symm
  rwa [h4']

private lemma measure_Good_compl : μ Goodᶜ = 0 := by
  rw [Good, compl_iInter]
  refine measure_iUnion_null fun m => ?_
  have hsub : (GoodBlock m)ᶜ ⊆ Filter.limsup (Bad m) atTop := by
    intro ω hω
    rw [GoodBlock, mem_compl_iff, mem_iUnion] at hω
    simp only [mem_iInter, mem_compl_iff] at hω
    push_neg at hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion]
    intro N₀
    obtain ⟨n, hn, hmem⟩ := hω N₀
    exact ⟨n, hn, hmem⟩
  refine measure_mono_null hsub (measure_limsup_atTop_eq_zero ?_)
  set C₄ : ℝ≥0∞ := ∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂(gaussianReal 0 1)
  have hC₄_ne : C₄ ≠ ∞ := gaussianReal_fourth_moment_lt_top.ne
  have hbad_le : ∀ n : ℕ, μ (Bad m n) ≤ C₄ * ((162 : ℝ≥0∞) / 256) ^ n := by
    intro n
    have h1 : μ (Bad m n) ≤ ∑ k : Fin (2 ^ n), μ {ω : Ω | (4 / 3 : ℝ) ^ n < |ω (m, some ⟨n, k⟩)|} :=
      measure_iUnion_fintype_le μ _
    have h2 : ∀ k : Fin (2 ^ n),
        μ {ω : Ω | (4 / 3 : ℝ) ^ n < |ω (m, some ⟨n, k⟩)|} ≤ C₄ * ((81 : ℝ≥0∞) / 256) ^ n := by
      intro k
      have hmp := mp_eval (m, some ⟨n, k⟩)
      have hpre : {ω : Ω | (4 / 3 : ℝ) ^ n < |ω (m, some ⟨n, k⟩)|} =
          (fun ω : Ω => ω (m, some ⟨n, k⟩)) ⁻¹' {x : ℝ | (4 / 3 : ℝ) ^ n < |x|} := rfl
      rw [hpre, hmp.measure_preimage (measurableSet_lt measurable_const measurable_abs).nullMeasurableSet]
      set t : ℝ := ((4 / 3 : ℝ) ^ n) ^ (4 : ℕ)
      have ht_pos : 0 < t := by positivity
      have hinc : {x : ℝ | (4 / 3 : ℝ) ^ n < |x|} ⊆ {x : ℝ | ENNReal.ofReal t ≤ ‖x‖ₑ ^ (4 : ℕ)} := by
        intro x hx
        simp only [mem_setOf_eq] at hx ⊢
        have hx4 : t ≤ |x| ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) hx.le 4
        have hnorm : ENNReal.ofReal (|x| ^ (4 : ℕ)) = ‖x‖ₑ ^ (4 : ℕ) := by
          rw [ENNReal.ofReal_pow (abs_nonneg x), Real.enorm_eq_ofReal_abs]
        rw [← hnorm]
        exact ENNReal.ofReal_le_ofReal hx4
      have hmark : gaussianReal 0 1 {x : ℝ | ENNReal.ofReal t ≤ ‖x‖ₑ ^ (4 : ℕ)} ≤
          C₄ / ENNReal.ofReal t :=
        meas_ge_le_lintegral_div (by fun_prop) (ENNReal.ofReal_pos.mpr ht_pos).ne' ENNReal.ofReal_ne_top
      have hdiv : C₄ / ENNReal.ofReal t = C₄ * ((81 : ℝ≥0∞) / 256) ^ n := by
        have ht_eq : ENNReal.ofReal t = ((256 : ℝ≥0∞) / 81) ^ n := by
          have : t = (256 / 81 : ℝ) ^ n := by
            dsimp [t]; rw [← pow_mul, mul_comm n 4, pow_mul]; norm_num
          rw [this, ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_div_of_pos (by norm_num)]
          norm_num
        rw [ht_eq, div_eq_mul_inv, ENNReal.inv_pow, ENNReal.inv_div (by simp) (by simp)]
      exact (measure_mono hinc).trans (hmark.trans hdiv.le)
    calc μ (Bad m n) ≤ ∑ _k : Fin (2 ^ n), C₄ * ((81 : ℝ≥0∞) / 256) ^ n :=
          h1.trans (Finset.sum_le_sum fun k _ => h2 k)
      _ = (2 ^ n : ℕ) * (C₄ * ((81 : ℝ≥0∞) / 256) ^ n) := by simp
      _ = C₄ * ((162 : ℝ≥0∞) / 256) ^ n := by
          rw [Nat.cast_pow, Nat.cast_ofNat, mul_left_comm, ← mul_pow]
          congr 2
          rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
          norm_num
  have htsum_lt : (∑' n : ℕ, μ (Bad m n)) < ∞ := by
    calc ∑' n : ℕ, μ (Bad m n) ≤ ∑' n : ℕ, C₄ * ((162 : ℝ≥0∞) / 256) ^ n :=
          ENNReal.tsum_le_tsum hbad_le
      _ = C₄ * ∑' n : ℕ, ((162 : ℝ≥0∞) / 256) ^ n := ENNReal.tsum_mul_left
      _ = C₄ * (1 - (162 : ℝ≥0∞) / 256)⁻¹ := by rw [ENNReal.tsum_geometric]
      _ < ∞ := by
          apply ENNReal.mul_lt_top hC₄_ne.lt_top
          rw [ENNReal.inv_lt_top]
          have hlt1 : (162 : ℝ≥0∞) / 256 < 1 :=
            (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)
          exact tsub_pos_of_lt hlt1
  exact htsum_lt.ne

-- ### Part 3: Continuous partial sums and locally uniform limit Φ : Ω → Paths

private def levelTerm (m n : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ∑ k : Fin (2 ^ n), ω (m, some ⟨n, k⟩) * schauder n k ((t : ℝ) - m)

private def blockSum (m N : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ω (m, none) * schauder0 ((t : ℝ) - m) + ∑ n ∈ Finset.range N, levelTerm m n ω t

private def partialSum (N : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range N, blockSum m N ω t

private def partialPath (N : ℕ) (ω : Ω) : Paths :=
  ⟨partialSum N ω, by
    unfold partialSum blockSum levelTerm
    refine continuous_finset_sum _ fun m _ => Continuous.add ?_ ?_
    · exact continuous_const.mul (continuous_schauder0.comp (NNReal.continuous_coe.sub continuous_const))
    · refine continuous_finset_sum _ fun n _ => continuous_finset_sum _ fun k _ => ?_
      exact continuous_const.mul ((continuous_schauder n k).comp (NNReal.continuous_coe.sub continuous_const))⟩

private lemma continuous_partialPath (N : ℕ) : Continuous (partialPath N) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Ω × ℝ≥0 => partialSum N p.1 p.2)
  unfold partialSum blockSum levelTerm
  refine continuous_finset_sum _ fun m _ => Continuous.add ?_ ?_
  · exact ((continuous_apply _).comp continuous_fst).mul
      (continuous_schauder0.comp ((NNReal.continuous_coe.comp continuous_snd).sub continuous_const))
  · refine continuous_finset_sum _ fun n _ => continuous_finset_sum _ fun k _ => ?_
    exact ((continuous_apply _).comp continuous_fst).mul
      ((continuous_schauder n k).comp ((NNReal.continuous_coe.comp continuous_snd).sub continuous_const))

private def blockLimit (m : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ω (m, none) * schauder0 ((t : ℝ) - m) + ∑' n : ℕ, levelTerm m n ω t

private lemma blockSum_eq_zero_of_le (m N : ℕ) (ω : Ω) {t : ℝ≥0} (ht : (t : ℝ) ≤ m) :
    blockSum m N ω t = 0 := by
  unfold blockSum levelTerm
  rw [schauder0_eq_zero_of_le_zero (by linarith), mul_zero, zero_add]
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun k _ => ?_
  rw [schauder_eq_zero_of_le_zero n k (by linarith), mul_zero]

private lemma blockLimit_eq_zero_of_le (m : ℕ) (ω : Ω) {t : ℝ≥0} (ht : (t : ℝ) ≤ m) :
    blockLimit m ω t = 0 := by
  unfold blockLimit levelTerm
  rw [schauder0_eq_zero_of_le_zero (by linarith), mul_zero, zero_add]
  have h0 : (fun n : ℕ => ∑ k : Fin (2 ^ n), ω (m, some ⟨n, k⟩) * schauder n k ((t : ℝ) - m)) = 0 := by
    ext n
    exact Finset.sum_eq_zero fun k _ => by rw [schauder_eq_zero_of_le_zero n k (by linarith), mul_zero]
  rw [h0]
  exact tsum_zero

private lemma ratio_lt_one : (4 / 3 : ℝ) * (1 / Real.sqrt 2) < 1 := by
  have h1 : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [mul_one_div, div_lt_one h2]
  exact h1

private lemma blockSum_tendstoUniformly (m : ℕ) {ω : Ω} (hω : ω ∈ GoodBlock m) :
    TendstoUniformly (fun N t => blockSum m N ω t) (blockLimit m ω) atTop := by
  rw [GoodBlock, mem_iUnion] at hω
  obtain ⟨N₀, hN₀⟩ := hω
  have hbound : ∀ n : ℕ, ∀ t : ℝ≥0,
      ‖levelTerm m n ω t‖ ≤
        if n < N₀ then (∑ k : Fin (2 ^ n), |ω (m, some ⟨n, k⟩)|) * (1 / Real.sqrt 2) ^ n
        else ((4 / 3 : ℝ) * (1 / Real.sqrt 2)) ^ n := by
    intro n t
    rw [Real.norm_eq_abs]
    split_ifs with hlt
    · unfold levelTerm
      calc |∑ k : Fin (2 ^ n), ω (m, some ⟨n, k⟩) * schauder n k ((t : ℝ) - m)|
          ≤ ∑ k : Fin (2 ^ n), |ω (m, some ⟨n, k⟩) * schauder n k ((t : ℝ) - m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (2 ^ n), |ω (m, some ⟨n, k⟩)| * (1 / Real.sqrt 2) ^ n :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_schauder_le n k _) (abs_nonneg _)
        _ = (∑ k : Fin (2 ^ n), |ω (m, some ⟨n, k⟩)|) * (1 / Real.sqrt 2) ^ n := by
            rw [Finset.sum_mul]
    · push_neg at hlt
      have hnotbad : ω ∉ Bad m n := by
        have hmem := mem_iInter.mp (mem_iInter.mp hN₀ n) hlt
        exact hmem
      have hkc : ∀ k : Fin (2 ^ n), |ω (m, some ⟨n, k⟩)| ≤ (4 / 3 : ℝ) ^ n := by
        intro k
        by_contra hgt
        push_neg at hgt
        exact hnotbad (mem_iUnion.mpr ⟨k, hgt⟩)
      rw [mul_pow]
      exact abs_sum_schauder_le n (fun k => ω (m, some ⟨n, k⟩)) ((4 / 3 : ℝ) ^ n) (by positivity) hkc _
  have hsumm : Summable (fun n : ℕ =>
      if n < N₀ then (∑ k : Fin (2 ^ n), |ω (m, some ⟨n, k⟩)|) * (1 / Real.sqrt 2) ^ n
      else ((4 / 3 : ℝ) * (1 / Real.sqrt 2)) ^ n) := by
    have hgeom : Summable (fun n : ℕ => ((4 / 3 : ℝ) * (1 / Real.sqrt 2)) ^ n) :=
      summable_geometric_of_lt_one (by positivity) ratio_lt_one
    rw [← summable_nat_add_iff N₀] at hgeom ⊢
    refine hgeom.congr fun n => ?_
    simp [show ¬ n + N₀ < N₀ by omega]
  have hts := tendstoUniformlyOn_tsum_nat hsumm (s := Set.univ) (fun n t _ => hbound n t)
  rw [tendstoUniformlyOn_univ] at hts
  have hconst : TendstoUniformly (fun (_ : ℕ) (t : ℝ≥0) => ω (m, none) * schauder0 ((t : ℝ) - m))
      (fun t => ω (m, none) * schauder0 ((t : ℝ) - m)) atTop :=
    Metric.tendstoUniformly_iff.mpr fun ε hε => Filter.Eventually.of_forall fun _ _ => by simpa using hε
  exact hconst.add hts

private def limitFun (ω : Ω) (t : ℝ≥0) : ℝ :=
  if ω ∈ Good then ∑ m ∈ Finset.range (Nat.floor (t : ℝ) + 1), blockLimit m ω t else 0

private lemma limitFun_eq_sum_range {ω : Ω} (hω : ω ∈ Good) {M : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ M) :
    limitFun ω t = ∑ m ∈ Finset.range M, blockLimit m ω t := by
  unfold limitFun
  rw [if_pos hω]
  set K := Nat.floor (t : ℝ) + 1
  have hK : ∀ m : ℕ, K ≤ m → blockLimit m ω t = 0 := fun m hm =>
    blockLimit_eq_zero_of_le m ω ((Nat.lt_floor_add_one (t : ℝ)).le.trans (by exact_mod_cast hm))
  have hM : ∀ m : ℕ, M ≤ m → blockLimit m ω t = 0 := fun m hm =>
    blockLimit_eq_zero_of_le m ω (ht.trans (by exact_mod_cast hm))
  rcases le_total K M with hKM | hMK
  · refine Finset.sum_subset (Finset.range_mono hKM) fun m _ hnot => ?_
    exact hK m (by rw [Finset.mem_range] at hnot; omega)
  · refine (Finset.sum_subset (Finset.range_mono hMK) fun m _ hnot => ?_).symm
    exact hM m (by rw [Finset.mem_range] at hnot; omega)

private lemma partialSum_tendstoUniformlyOn_Iic {ω : Ω} (hω : ω ∈ Good) (M : ℕ) :
    TendstoUniformlyOn (fun N t => partialSum N ω t) (limitFun ω) atTop (Set.Iic (M : ℝ≥0)) := by
  have hsum_unif : TendstoUniformlyOn
      (fun N t => ∑ m ∈ Finset.range M, blockSum m N ω t)
      (fun t => ∑ m ∈ Finset.range M, blockLimit m ω t) atTop (Set.Iic (M : ℝ≥0)) := by
    have hfin : ∀ s : Finset ℕ,
        TendstoUniformlyOn (fun N t => ∑ m ∈ s, blockSum m N ω t)
          (fun t => ∑ m ∈ s, blockLimit m ω t) atTop (Set.Iic (M : ℝ≥0)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simpa using (Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
          Filter.Eventually.of_forall fun _ _ _ => by simpa using hε :
          TendstoUniformlyOn (fun (_ : ℕ) (_ : ℝ≥0) => (0 : ℝ)) (fun _ => 0) atTop (Set.Iic (M : ℝ≥0)))
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ha_unif := (blockSum_tendstoUniformly a (mem_iInter.mp hω a)).tendstoUniformlyOn
          (s := Set.Iic (M : ℝ≥0))
        exact ha_unif.add ih
    exact hfin (Finset.range M)
  have hcongr : TendstoUniformlyOn (fun N t => partialSum N ω t)
      (fun t => ∑ m ∈ Finset.range M, blockLimit m ω t) atTop (Set.Iic (M : ℝ≥0)) := by
    refine hsum_unif.congr ?_
    filter_upwards [eventually_ge_atTop M] with N hN t ht
    have ht' : (t : ℝ) ≤ M := by exact_mod_cast ht
    unfold partialSum
    refine Finset.sum_subset (Finset.range_mono hN) fun m _ hnot => ?_
    have hm : M ≤ m := by rw [Finset.mem_range] at hnot; omega
    exact blockSum_eq_zero_of_le m N ω (ht'.trans (by exact_mod_cast hm))
  exact hcongr.congr_right fun t ht => (limitFun_eq_sum_range hω (by exact_mod_cast ht)).symm

private lemma continuous_limitFun (ω : Ω) : Continuous (limitFun ω) := by
  by_cases hω : ω ∈ Good
  · rw [continuous_iff_continuousAt]
    intro t
    set M : ℕ := Nat.floor (t : ℝ) + 1
    have hmem : Set.Iic (M : ℝ≥0) ∈ 𝓝 t := by
      have hlt : t < (M : ℝ≥0) := by
        exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
      exact Filter.mem_of_superset (Iio_mem_nhds hlt) Iio_subset_Iic_self
    have hcontOn : ContinuousOn (limitFun ω) (Set.Iic (M : ℝ≥0)) :=
      (partialSum_tendstoUniformlyOn_Iic hω M).continuousOn
        (Filter.Eventually.frequently (Filter.Eventually.of_forall fun N =>
          (partialPath N ω).continuous.continuousOn))
    exact hcontOn.continuousAt hmem
  · have h0 : limitFun ω = 0 := by ext t; unfold limitFun; rw [if_neg hω]; rfl
    rw [h0]; exact continuous_const

private def Φ (ω : Ω) : Paths :=
  ⟨limitFun ω, continuous_limitFun ω⟩

private def Φ_approx (N : ℕ) (ω : Ω) : Paths :=
  if ω ∈ Good then partialPath N ω else 0

private lemma measurable_Φ_approx (N : ℕ) : Measurable (Φ_approx N) :=
  (continuous_partialPath N).measurable.ite measurableSet_Good measurable_const

private lemma tendsto_Φ_approx (ω : Ω) : Tendsto (fun N => Φ_approx N ω) atTop (𝓝 (Φ ω)) := by
  by_cases hω : ω ∈ Good
  · simp only [Φ_approx, if_pos hω]
    rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
    refine tendstoLocallyUniformly_of_forall_exists_nhds fun t => ?_
    set M : ℕ := Nat.floor (t : ℝ) + 1
    have hlt : t < (M : ℝ≥0) := by exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
    refine ⟨Set.Iic (M : ℝ≥0), Filter.mem_of_superset (Iio_mem_nhds hlt) Iio_subset_Iic_self, ?_⟩
    exact partialSum_tendstoUniformlyOn_Iic hω M
  · have hΦ0 : Φ ω = 0 := by
      ext t; change limitFun ω t = 0; unfold limitFun; rw [if_neg hω]
    simp only [Φ_approx, if_neg hω, hΦ0]
    exact tendsto_const_nhds

private lemma measurable_Φ : Measurable Φ :=
  measurable_of_tendsto_metrizable measurable_Φ_approx (tendsto_pi_nhds.mpr tendsto_Φ_approx)

-- ### Part 4: Characteristic function identification of finite-dimensional marginals

private lemma integral_exp_linear_comb (s : Finset Idx) (c : Idx → ℝ) :
    ∫ ω : Ω, Complex.exp (↑(∑ i ∈ s, c i * ω i) * Complex.I) ∂μ =
      Complex.exp (-(↑(∑ i ∈ s, (c i) ^ 2) : ℂ) / 2) := by
  have hres : MeasurePreserving (fun ω : Ω => s.restrict ω) μ
      (Measure.pi (fun _ : s => gaussianReal 0 1)) :=
    ⟨Finset.measurable_restrict s, Measure.infinitePi_map_restrict _⟩
  have hprod : ∀ x : s → ℝ, Complex.exp (↑(∑ i : s, c i.1 * x i) * Complex.I) =
      ∏ i : s, Complex.exp (↑(c i.1) * ↑(x i) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  let F : (s → ℝ) → ℂ := fun x => ∏ i : s, Complex.exp (↑(c i.1) * ↑(x i) * Complex.I)
  have h1 : ∀ ω : Ω, Complex.exp (↑(∑ i ∈ s, c i * ω i) * Complex.I) = F (s.restrict ω) := by
    intro ω
    dsimp only [F]
    rw [← hprod (s.restrict ω)]
    congr 3
    exact (Finset.sum_coe_sort s (fun i => c i * ω i)).symm
  simp_rw [h1]
  have hcont : Continuous F :=
    continuous_finsetProd _ fun i _ =>
      Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply i))).mul continuous_const))
  have hmap := integral_map (μ := μ) (φ := fun ω : Ω => s.restrict ω) (f := F)
    (Finset.measurable_restrict s).aemeasurable hcont.aestronglyMeasurable
  rw [← hmap, hres.map_eq]
  dsimp only [F]
  rw [integral_fintype_prod_eq_prod (f := fun (i : s) (x : ℝ) => Complex.exp (↑(c i.1) * ↑x * Complex.I))]
  have hfac : ∀ i : s,
      ∫ x : ℝ, Complex.exp (↑(c i.1) * ↑x * Complex.I) ∂(gaussianReal 0 1) =
        Complex.exp (-(↑((c i.1) ^ 2) : ℂ) / 2) := by
    intro i
    have hcf := charFun_gaussianReal (μ := 0) (v := 1) (c i.1)
    rw [charFun_apply_real] at hcf
    rw [hcf]
    simp [neg_div]
  simp_rw [hfac]
  rw [← Complex.exp_sum]
  congr 1
  have hsum : (∑ i : s, -(↑((c i.1) ^ 2) : ℂ) / 2) = ∑ i ∈ s, -(↑((c i) ^ 2) : ℂ) / 2 :=
    Finset.sum_coe_sort s (fun i => -(↑((c i) ^ 2) : ℂ) / 2)
  rw [hsum, ← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_sum]

private lemma finite_dim_law (I : Finset ℝ≥0) :
    HasLaw (fun ω : Ω => I.restrict (fun t => Φ ω t)) (BrownianReal.projectiveFamily I) μ := by
  -- Prove the EuclideanSpace pushforward equals multivariateGaussian 0 (covMatrix I) via charFun
  let Y : Ω → EuclideanSpace ℝ I := fun ω => WithLp.toLp 2 (I.restrict (fun t => Φ ω t))
  have hY_meas : Measurable Y := by
    have h1 : Measurable (fun ω : Ω => I.restrict (fun t => Φ ω t)) :=
      measurable_pi_lambda _ fun t => (continuous_eval_const t.1).measurable.comp measurable_Φ
    exact (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp h1
  have hmap_eq : μ.map Y = multivariateGaussian 0 (BrownianReal.covMatrix I) := by
    apply Measure.ext_of_charFun
    ext u
    rw [charFun_multivariateGaussian (BrownianReal.posSemidef_covMatrix I) u,
      inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [charFun_apply, integral_map hY_meas.aemeasurable (by fun_prop)]
    -- Pick M : ℕ larger than all elements of I
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ t : I, (t.1 : ℝ) ≤ M := by
      by_cases hne : I.Nonempty
      · refine ⟨Nat.floor ((I.max' hne : ℝ≥0) : ℝ) + 1, fun t => ?_⟩
        have hle : (t.1 : ℝ) ≤ (I.max' hne : ℝ≥0) := by exact_mod_cast Finset.le_max' I t.1 t.2
        exact hle.trans (by push_cast; exact (Nat.lt_floor_add_one _).le)
      · exact ⟨0, fun t => absurd ⟨t.1, t.2⟩ hne⟩
    -- Define N-th approximation f N ω = cexp (I * inner (Y_N ω) u)
    let YN (N : ℕ) (ω : Ω) : EuclideanSpace ℝ I :=
      WithLp.toLp 2 (I.restrict (fun t => partialSum N ω t))
    have hYN_meas (N : ℕ) : Measurable (YN N) := by
      have h1 : Measurable (fun ω : Ω => I.restrict (fun t => partialSum N ω t)) :=
        measurable_pi_lambda _ fun t =>
          (continuous_eval_const t.1).measurable.comp (continuous_partialPath N).measurable
      exact (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp h1
    -- For N ≥ M, compute ∫ cexp (inner (YN N ω) u * I) ∂μ explicitly
    have hcf_N : ∀ N : ℕ, M ≤ N →
        ∫ ω : Ω, Complex.exp (↑(inner ℝ (YN N ω) u) * Complex.I) ∂μ =
          Complex.exp (-(↑(∑ s : I, ∑ t : I,
            u.ofLp s * u.ofLp t * ∑ m ∈ Finset.range M, K_ker N ((s.1 : ℝ) - m) ((t.1 : ℝ) - m)) : ℂ) / 2) := by
      intro N hMN
      -- Build the finite index set S_N covering m < M and (none ∪ some ⟨n, k⟩ for n < N)
      let S_opt (N : ℕ) : Finset (Option (Σ n : ℕ, Fin (2 ^ n))) :=
        insert none ((Finset.range N).biUnion fun n =>
          Finset.univ.image fun k : Fin (2 ^ n) => some (⟨n, k⟩ : Σ n : ℕ, Fin (2 ^ n)))
      let S : Finset Idx := (Finset.range M) ×ˢ (S_opt N)
      let ψ : Idx → ℝ≥0 → ℝ := fun
        | (m, none) => fun t => schauder0 ((t : ℝ) - m)
        | (m, some ⟨n, k⟩) => fun t => schauder n k ((t : ℝ) - m)
      let c : Idx → ℝ := fun i => ∑ s : I, u.ofLp s * ψ i s.1
      have hinner_eq : ∀ ω : Ω, inner ℝ (YN N ω) u = ∑ i ∈ S, c i * ω i := by
        intro ω
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, YN, WithLp.ofLp_toLp]
        -- Expand partialSum N ω s.1 using M ≤ N and blockSum_eq_zero_of_le
        have hps : ∀ s : I, partialSum N ω s.1 = ∑ i ∈ S, ψ i s.1 * ω i := by
          intro s
          have htrunc : partialSum N ω s.1 = ∑ m ∈ Finset.range M, blockSum m N ω s.1 := by
            unfold partialSum
            refine (Finset.sum_subset (Finset.range_mono hMN) fun m _ hnot => ?_).symm
            have hm : M ≤ m := by rw [Finset.mem_range] at hnot; omega
            exact blockSum_eq_zero_of_le m N ω ((hM s).trans (by exact_mod_cast hm))
          rw [htrunc, Finset.sum_product]
          refine Finset.sum_congr rfl fun m _ => ?_
          unfold blockSum levelTerm
          have hnone : none ∉ (Finset.range N).biUnion (fun n =>
              Finset.univ.image fun k : Fin (2 ^ n) => some (⟨n, k⟩ : Σ n : ℕ, Fin (2 ^ n))) := by
            simp
          rw [Finset.sum_insert hnone]
          congr 1
          · dsimp [ψ]; ring
          · rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun k _ => ?_
                dsimp [ψ]; ring
              · intro k₁ _ k₂ _ heq
                simpa using heq
            · intro n₁ _ n₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
              obtain ⟨k₁, rfl⟩ := hx₁
              obtain ⟨k₂, hk₂⟩ := hx₂
              have hsig : (⟨n₂, k₂⟩ : Σ n : ℕ, Fin (2 ^ n)) = ⟨n₁, k₁⟩ := Option.some.inj hk₂
              exact hne (congrArg Sigma.fst hsig).symm
        change ∑ s : I, u.ofLp s * partialSum N ω s.1 = _
        calc ∑ s : I, u.ofLp s * partialSum N ω s.1
            = ∑ s : I, u.ofLp s * ∑ i ∈ S, ψ i s.1 * ω i := by
              refine Finset.sum_congr rfl fun s _ => by rw [hps s]
          _ = ∑ s : I, ∑ i ∈ S, (u.ofLp s * ψ i s.1) * ω i := by
              refine Finset.sum_congr rfl fun s _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i ∈ S, ∑ s : I, (u.ofLp s * ψ i s.1) * ω i := Finset.sum_comm
          _ = ∑ i ∈ S, c i * ω i := by
              refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]
      simp_rw [hinner_eq]
      rw [integral_exp_linear_comb S c]
      congr 2
      congr 1
      congr 1
      -- Show ∑ i ∈ S, (c i)^2 = ∑ s, ∑ t, u s * u t * ∑ m < M, K_ker N (s - m) (t - m)
      have hsq : ∑ i ∈ S, (c i) ^ 2 =
          ∑ s : I, ∑ t : I, u.ofLp s * u.ofLp t * ∑ i ∈ S, ψ i s.1 * ψ i t.1 := by
        calc ∑ i ∈ S, (c i) ^ 2
            = ∑ i ∈ S, (∑ s : I, u.ofLp s * ψ i s.1) * (∑ t : I, u.ofLp t * ψ i t.1) := by
              refine Finset.sum_congr rfl fun i _ => by dsimp [c]; ring
          _ = ∑ i ∈ S, ∑ s : I, ∑ t : I, (u.ofLp s * u.ofLp t) * (ψ i s.1 * ψ i t.1) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
          _ = ∑ s : I, ∑ i ∈ S, ∑ t : I, (u.ofLp s * u.ofLp t) * (ψ i s.1 * ψ i t.1) :=
              Finset.sum_comm
          _ = ∑ s : I, ∑ t : I, ∑ i ∈ S, (u.ofLp s * u.ofLp t) * (ψ i s.1 * ψ i t.1) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
          _ = ∑ s : I, ∑ t : I, u.ofLp s * u.ofLp t * ∑ i ∈ S, ψ i s.1 * ψ i t.1 := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
                rw [Finset.mul_sum]
      rw [hsq]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      congr 1
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hnone : none ∉ (Finset.range N).biUnion (fun n =>
          Finset.univ.image fun k : Fin (2 ^ n) => some (⟨n, k⟩ : Σ n : ℕ, Fin (2 ^ n))) := by simp
      rw [Finset.sum_insert hnone]
      unfold K_ker
      congr 1
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_image (fun k₁ _ k₂ _ heq => by simpa using heq)]
      · intro n₁ _ n₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
        obtain ⟨k₁, rfl⟩ := hx₁
        obtain ⟨k₂, hk₂⟩ := hx₂
        have hsig : (⟨n₂, k₂⟩ : Σ n : ℕ, Fin (2 ^ n)) = ⟨n₁, k₁⟩ := Option.some.inj hk₂
        exact hne (congrArg Sigma.fst hsig).symm
    -- LHS limit by DCT as N → ∞
    have hlhs : Tendsto (fun N => ∫ ω : Ω, Complex.exp (↑(inner ℝ (YN N ω) u) * Complex.I) ∂μ)
        atTop (𝓝 (∫ ω : Ω, Complex.exp (↑(inner ℝ (Y ω) u) * Complex.I) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
      · intro N
        exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (Continuous.inner continuous_id continuous_const)).mul continuous_const)).measurable.comp
          (hYN_meas N)).aestronglyMeasurable
      · intro N
        refine ae_of_all _ fun ω => ?_
        rw [Complex.norm_exp_ofReal_mul_I]
      · have hgood_ae : ∀ᵐ ω ∂μ, ω ∈ Good := by
          rw [ae_iff]; exact measure_Good_compl
        filter_upwards [hgood_ae] with ω hω
        have hY_tend : Tendsto (fun N => YN N ω) atTop (𝓝 (Y ω)) := by
          have hpi : Tendsto (fun N => I.restrict (fun t => partialSum N ω t)) atTop
              (𝓝 (I.restrict (fun t => Φ ω t))) := by
            rw [tendsto_pi_nhds]
            intro s
            exact (partialSum_tendstoUniformlyOn_Iic hω M).tendsto_at
              (show s.1 ∈ Set.Iic (M : ℝ≥0) from by exact_mod_cast hM s)
          exact ((PiLp.continuous_toLp 2 (fun _ : I => ℝ)).tendsto _).comp hpi
        have hcont : Continuous (fun z : EuclideanSpace ℝ I => Complex.exp (↑(inner ℝ z u) * Complex.I)) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (Continuous.inner continuous_id continuous_const)).mul continuous_const)
        exact (hcont.tendsto (Y ω)).comp hY_tend
    -- RHS limit as N → ∞
    have hrhs : Tendsto
        (fun N => Complex.exp (-(↑(∑ s : I, ∑ t : I,
          u.ofLp s * u.ofLp t * ∑ m ∈ Finset.range M, K_ker N ((s.1 : ℝ) - m) ((t.1 : ℝ) - m)) : ℂ) / 2))
        atTop
        (𝓝 (Complex.exp (-(↑(u.ofLp ⬝ᵥ (BrownianReal.covMatrix I).mulVec u.ofLp) : ℂ) / 2))) := by
      have hquad : Tendsto (fun N => ∑ s : I, ∑ t : I,
          u.ofLp s * u.ofLp t * ∑ m ∈ Finset.range M, K_ker N ((s.1 : ℝ) - m) ((t.1 : ℝ) - m))
          atTop (𝓝 (u.ofLp ⬝ᵥ (BrownianReal.covMatrix I).mulVec u.ofLp)) := by
        have hlim_eq : u.ofLp ⬝ᵥ (BrownianReal.covMatrix I).mulVec u.ofLp =
            ∑ s : I, ∑ t : I, u.ofLp s * u.ofLp t * min (s.1 : ℝ) (t.1 : ℝ) := by
          simp only [dotProduct, Matrix.mulVec, BrownianReal.covMatrix_apply]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by rw [NNReal.coe_min]; ring
        rw [hlim_eq]
        refine tendsto_finset_sum _ fun s _ => tendsto_finset_sum _ fun t _ => ?_
        refine Tendsto.const_mul _ ?_
        have hsum_lim : ∑ m ∈ Finset.range M, max 0 (min (min ((s.1 : ℝ) - m) ((t.1 : ℝ) - m)) 1) =
            min (s.1 : ℝ) (t.1 : ℝ) := by
          have hsub : ∀ m : ℕ, min ((s.1 : ℝ) - m) ((t.1 : ℝ) - m) = min (s.1 : ℝ) (t.1 : ℝ) - m :=
            fun m => min_sub_sub_right (s.1 : ℝ) (t.1 : ℝ) (m : ℝ)
          simp_rw [hsub]
          exact sum_clamped_eq M (le_min s.1.2 t.1.2) (min_le_of_left_le (hM s))
        rw [← hsum_lim]
        exact tendsto_finset_sum _ fun m _ => tendsto_K_ker _ _
      exact (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp hquad).neg.div_const 2)
    have hev : (fun N => ∫ ω : Ω, Complex.exp (↑(inner ℝ (YN N ω) u) * Complex.I) ∂μ) =ᶠ[atTop]
        (fun N => Complex.exp (-(↑(∑ s : I, ∑ t : I,
          u.ofLp s * u.ofLp t * ∑ m ∈ Finset.range M, K_ker N ((s.1 : ℝ) - m) ((t.1 : ℝ) - m)) : ℂ) / 2)) :=
      Filter.eventually_atTop.mpr ⟨M, hcf_N⟩
    have heq := tendsto_nhds_unique hlhs (hrhs.congr' hev.symm)
    simpa only [neg_div] using heq
  -- Transport back via MeasurableEquiv.toLp.symm
  have hrestrict_meas : Measurable (fun ω : Ω => I.restrict (fun t => Φ ω t)) :=
    measurable_pi_lambda _ fun t => (continuous_eval_const t.1).measurable.comp measurable_Φ
  refine ⟨hrestrict_meas.aemeasurable, ?_⟩
  rw [BrownianReal.projectiveFamily, ← hmap_eq, Measure.map_map
    (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable hY_meas]
  have hcomp : ((MeasurableEquiv.toLp 2 (I → ℝ)).symm ∘ Y) = fun ω => I.restrict (fun t => Φ ω t) := by
    ext ω t; rfl
  rw [hcomp]

theorem main : OMA.R_mo_103755_R1.H1 := by
  refine ⟨μ.map Φ, ?_⟩
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun w => w.continuous⟩
  have hlaw := finite_dim_law I
  have hmeas_eval : Measurable (fun w : Paths => I.restrict (fun t => w t)) :=
    measurable_pi_lambda _ fun t => (continuous_eval_const t.1).measurable
  refine ⟨hmeas_eval.aemeasurable, ?_⟩
  rw [Measure.map_map hmeas_eval measurable_Φ]
  exact hlaw.map_eq

end

end OMA.P_mo_103755_R1_H1

theorem OMA.solution : OMA.R_mo_103755_R1.H1 :=
  OMA.P_mo_103755_R1_H1.main
