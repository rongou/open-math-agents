import FormalConjectures.ErdosProblems.«218»

/-!
# A reduction of Erdős Problem 218 to two gap ranges

For a prefix of length N, put the cutoff one unit above the mean of its 2N
gap entries, counting both entries of every adjacent pair. Crossings contribute
at most one to the signed count. Pairs exceeding K times the cutoff contribute
at most 2N/K in absolute value, by the sum of those same gap entries.

Credit: @aptimass
-/

namespace OMA.R_Erdos218_erdos_218_variants_le_R2

open Filter Finset

/-- Balance of nondecreases and strict decreases with both gaps below the cutoff.
The cutoff is the average of the two gaps over all pairs, with a unit offset. -/
def H1 : Prop :=
  let g := fun n => (primeGap n : ℝ)
  let t := fun N : ℕ => 1 + (∑ n ∈ range N, (g n + g (n + 1))) / (2 * (N : ℝ))
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    |∑ n ∈ range N, if max (g n) (g (n + 1)) ≤ t N then
      (if g n ≤ g (n + 1) then (1 : ℝ) else -1) else 0| < ε * N

/-- The analogous balance above the cutoff only needs to hold in each fixed
multiplicative window. There is no uniformity requirement in K. -/
def H2 : Prop :=
  let g := fun n => (primeGap n : ℝ)
  let t := fun N : ℕ => 1 + (∑ n ∈ range N, (g n + g (n + 1))) / (2 * (N : ℝ))
  ∀ K : ℝ, 1 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    |∑ n ∈ range N, if t N < min (g n) (g (n + 1)) ∧ max (g n) (g (n + 1)) ≤ K * t N
      then (if g n ≤ g (n + 1) then (1 : ℝ) else -1) else 0| < ε * N

/-- Subtracting the change in the upper-half indicator removes every mixed pair. -/
lemma crossing (a b t : ℝ) :
    (if a ≤ b then (1 : ℝ) else -1) =
      (if max a b ≤ t then (if a ≤ b then (1 : ℝ) else -1) else 0) +
      (if t < min a b then (if a ≤ b then (1 : ℝ) else -1) else 0) +
      ((if t < b then (1 : ℝ) else 0) - (if t < a then (1 : ℝ) else 0)) := by
  rcases le_or_gt a t with ha | ha <;> rcases le_or_gt b t with hb | hb
  · simp [ha, hb, not_lt.mpr ha, not_lt.mpr hb]
  · simp [ha.trans hb.le, hb, not_lt.mpr ha, not_le.mpr hb]
  · simp [not_le.mpr (hb.trans_lt ha), ha, not_lt.mpr hb,
      not_le.mpr ha]
  · simp [ha, hb, not_le.mpr ha]

/-- The two truncated sums miss at most one net crossing and the large-gap tail. -/
lemma window_bound (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (N : ℕ) (t K : ℝ)
    (ht : 0 < t) (hK : 0 < K)
    (hmass : (∑ n ∈ range N, (g n + g (n + 1))) ≤ 2 * (N : ℝ) * t) :
    let s := fun n => if g n ≤ g (n + 1) then (1 : ℝ) else -1
    |∑ n ∈ range N, s n| ≤
      |∑ n ∈ range N, if max (g n) (g (n + 1)) ≤ t then s n else 0| +
      |∑ n ∈ range N, if t < min (g n) (g (n + 1)) ∧ max (g n) (g (n + 1)) ≤ K * t
        then s n else 0| + 1 + 2 * (N : ℝ) / K := by
  intro s
  let low := fun n => if max (g n) (g (n + 1)) ≤ t then s n else 0
  let band := fun n => if t < min (g n) (g (n + 1)) ∧ max (g n) (g (n + 1)) ≤ K * t
    then s n else 0
  let tail := fun n => if t < min (g n) (g (n + 1)) ∧ K * t < max (g n) (g (n + 1))
    then s n else 0
  let p := fun n => if t < g n then (1 : ℝ) else 0
  have hs (n : ℕ) : s n = low n + band n + (p (n + 1) - p n) + tail n := by
    have h := crossing (g n) (g (n + 1)) t
    change s n = low n + (if t < min (g n) (g (n + 1)) then s n else 0) +
      (p (n + 1) - p n) at h
    rw [h] at ⊢
    by_cases hm : t < min (g n) (g (n + 1))
    · rcases le_or_gt (max (g n) (g (n + 1))) (K * t) with hu | hu
      · simp only [band, tail, if_pos hm, if_pos (And.intro hm hu),
          if_neg (not_and_of_not_right _ (not_lt.mpr hu)), add_zero]
      · simp only [band, tail, if_pos hm, if_neg (not_and_of_not_right _ (not_le.mpr hu)),
          if_pos (And.intro hm hu), add_zero]
        ring
    · simp only [band, tail, if_neg hm, if_neg (not_and_of_not_left _ hm), add_zero]
  have hsum := sum_congr (s₁ := range N) rfl (fun n _ => hs n)
  simp only [sum_add_distrib, sum_range_sub] at hsum
  have hp : |p N - p 0| ≤ 1 := by
    dsimp [p]
    split <;> split <;> norm_num
  have htail : |∑ n ∈ range N, tail n| ≤ 2 * (N : ℝ) / K := by
    have hKt := mul_pos hK ht
    have hi (n : ℕ) : |tail n| ≤ (g n + g (n + 1)) / (K * t) := by
      apply (le_div_iff₀ hKt).2
      dsimp [tail]
      split
      · next h =>
          have hab : max (g n) (g (n + 1)) ≤ g n + g (n + 1) :=
            max_le (le_add_of_nonneg_right (hg _)) (le_add_of_nonneg_left (hg _))
          have hbig := h.2.le.trans hab
          dsimp [s]
          split <;> simpa using hbig
      · simpa using add_nonneg (hg n) (hg (n + 1))
    calc
      _ ≤ ∑ n ∈ range N, |tail n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ range N, (g n + g (n + 1)) / (K * t) := sum_le_sum fun n _ => hi n
      _ = (∑ n ∈ range N, (g n + g (n + 1))) / (K * t) := by rw [sum_div]
      _ ≤ (2 * (N : ℝ) * t) / (K * t) := div_le_div_of_nonneg_right hmass hKt.le
      _ = _ := by field_simp
  change |∑ n ∈ range N, s n| ≤ |∑ n ∈ range N, low n| + |∑ n ∈ range N, band n| + 1 + _
  rw [hsum]
  apply (abs_add_le _ _).trans
  have h₁ := abs_add_le (∑ n ∈ range N, low n) (∑ n ∈ range N, band n)
  have h₂ := abs_add_le ((∑ n ∈ range N, low n) + ∑ n ∈ range N, band n) (p N - p 0)
  linarith only [h₁, h₂, hp, htail]

lemma signed_count (N : ℕ) (hN : 0 < N) :
    let D := Set.partialDensity {n | primeGap n ≤ primeGap (n + 1)} Set.univ N
    (∑ n ∈ range N, if (primeGap n : ℝ) ≤ primeGap (n + 1) then (1 : ℝ) else -1) =
      2 * (N : ℝ) * (D - 1/2) := by
  intro D
  let P := fun n => primeGap n ≤ primeGap (n + 1)
  have hset : ({n | P n} ∩ Set.univ) ∩ Set.Iio N = ↑((range N).filter P) := by
    ext x
    simp [and_comm]
  have hd : D = (((range N).filter P).card : ℝ) / N := by
    change Set.partialDensity {n | P n} Set.univ N = _
    simp only [Set.partialDensity, hset, Set.ncard_coe_finset, Set.univ_inter,
      Nat.ncard_Iio]
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ = ∑ n ∈ range N, (2 * (if P n then (1 : ℝ) else 0) - 1) := by
      apply sum_congr rfl
      intro n _
      simp only [Nat.cast_le]
      change (if P n then (1 : ℝ) else -1) = 2 * (if P n then 1 else 0) - 1
      by_cases h : P n <;> norm_num [h]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_range, nsmul_eq_mul, hd]
      field_simp

theorem main : H1 → H2 → type_of% @Erdos218.erdos_218.variants.le := by
  intro h1 h2
  let g := fun n => (primeGap n : ℝ)
  let m := fun N : ℕ => ∑ n ∈ range N, (g n + g (n + 1))
  let t := fun N : ℕ => 1 + m N / (2 * (N : ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let K := 1 + 4/ε
  have hK : 1 ≤ K := by exact le_add_of_nonneg_right (by positivity)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hlarge : 2/K < ε/2 := by
    apply (div_lt_iff₀ hKpos).2
    dsimp [K]
    field_simp
    nlinarith [sq_pos_of_pos he]
  obtain ⟨b, hb⟩ := exists_nat_gt (2/ε)
  filter_upwards [h1 (ε/2) (by positivity), h2 K hK (ε/2) (by positivity),
    eventually_ge_atTop b, eventually_gt_atTop 0] with N hl hu hNb hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hsmall : 1 < (ε/2) * N := by
    have h := (div_lt_iff₀ he).mp (hb.trans_le (Nat.cast_le.mpr hNb))
    linarith
  have hm : 0 ≤ m N := by dsimp [m, g]; positivity
  have ht : 0 < t N := by dsimp [t]; positivity
  have hmass : m N ≤ 2 * (N : ℝ) * t N := by
    change m N ≤ 2 * (N : ℝ) * (1 + m N / (2 * N))
    rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hn))]
    linarith
  have h := window_bound g (fun n => Nat.cast_nonneg _) N (t N) K ht hKpos hmass
  have htail : 2 * (N : ℝ) / K < (ε/2) * N := by
    calc
      2 * (N : ℝ) / K = (2 / K) * N := by ring
      _ < _ := mul_lt_mul_of_pos_right hlarge hn
  have htotal : |∑ n ∈ range N, if g n ≤ g (n + 1) then (1 : ℝ) else -1| < 2 * (N : ℝ) * ε := by
    dsimp only at h hl hu
    change |∑ n ∈ range N, if max (g n) (g (n + 1)) ≤ t N then
      (if g n ≤ g (n + 1) then (1 : ℝ) else -1) else 0| < _ at hl
    change |∑ n ∈ range N, if t N < min (g n) (g (n + 1)) ∧ max (g n) (g (n + 1)) ≤ K * t N
      then (if g n ≤ g (n + 1) then (1 : ℝ) else -1) else 0| < _ at hu
    linarith only [h, hl, hu, hsmall, htail]
  dsimp only [g] at htotal
  rw [signed_count N hN, abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hn)] at htotal
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left htotal (by positivity)

end OMA.R_Erdos218_erdos_218_variants_le_R2
