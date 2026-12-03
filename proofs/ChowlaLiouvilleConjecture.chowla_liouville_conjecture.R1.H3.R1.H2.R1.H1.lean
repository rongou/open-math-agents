import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H2.R1.H1`

We prove that for any sequence `f : ℕ → ℝ` bounded by `1` on `n ≥ 1`, vanishing of its L¹
short-interval averages implies `(1 / N) * ∑_{n=1}^N f(n) → 0`:
1. Telescoping one-step shift identity:
   `(∑_{n=1}^N f(n + h + 1)) - (∑_{n=1}^N f(n + h)) = f(N + h + 1) - f(1 + h)`.
2. Induction on `h` gives `|(∑_{n=1}^N f(n + h)) - (∑_{n=1}^N f(n))| ≤ 2 * h`.
3. Summing over `h ∈ Finset.range H` and exchanging summation order yields
   `H * |∑_{n=1}^N f(n)| ≤ (∑_{n=1}^N |∑_{h < H} f(n + h)|) + 2 * H ^ 2`,
   whence choosing `H` for `ε / 2` and `N ≥ max N₀ (⌈4 * H / ε⌉₊ + 1)` gives
   `|(∑_{n=1}^N f(n)) / N| < ε`.
-/

private lemma Icc_one_succ (N : ℕ) :
    Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_shift_step (f : ℕ → ℝ) (N h : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f (n + (h + 1))) - (∑ n ∈ Finset.Icc 1 N, f (n + h)) =
      f (N + h + 1) - f (1 + h) := by
  induction N with
  | zero =>
    have h0 : 0 + h + 1 = 1 + h := by omega
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [hempty, h0]
    simp
  | succ N ih =>
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by
      simp only [Finset.mem_Icc]
      omega
    rw [Icc_one_succ, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    have h1 : N + 1 + (h + 1) = N + 1 + h + 1 := by omega
    have h2 : N + 1 + h = N + h + 1 := by omega
    rw [h1, h2]
    linarith

private lemma abs_sum_shift_sub_le (f : ℕ → ℝ) (hf : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) (N h : ℕ) :
    |(∑ n ∈ Finset.Icc 1 N, f (n + h)) - (∑ n ∈ Finset.Icc 1 N, f n)| ≤ 2 * (h : ℝ) := by
  induction h with
  | zero =>
    simp
  | succ h ih =>
    have hstep : (∑ n ∈ Finset.Icc 1 N, f (n + (h + 1))) - (∑ n ∈ Finset.Icc 1 N, f n) =
        ((∑ n ∈ Finset.Icc 1 N, f (n + (h + 1))) - (∑ n ∈ Finset.Icc 1 N, f (n + h))) +
        ((∑ n ∈ Finset.Icc 1 N, f (n + h)) - (∑ n ∈ Finset.Icc 1 N, f n)) := by ring
    rw [hstep]
    have h1 : |f (N + h + 1) - f (1 + h)| ≤ 2 := by
      have ha : |f (N + h + 1)| ≤ 1 := hf (N + h + 1) (by omega)
      have hb : |f (1 + h)| ≤ 1 := hf (1 + h) (by omega)
      calc |f (N + h + 1) - f (1 + h)|
          ≤ |f (N + h + 1)| + |f (1 + h)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add ha hb
        _ = 2 := by norm_num
    calc |((∑ n ∈ Finset.Icc 1 N, f (n + (h + 1))) - (∑ n ∈ Finset.Icc 1 N, f (n + h))) +
          ((∑ n ∈ Finset.Icc 1 N, f (n + h)) - (∑ n ∈ Finset.Icc 1 N, f n))|
        ≤ |(∑ n ∈ Finset.Icc 1 N, f (n + (h + 1))) - (∑ n ∈ Finset.Icc 1 N, f (n + h))| +
          |(∑ n ∈ Finset.Icc 1 N, f (n + h)) - (∑ n ∈ Finset.Icc 1 N, f n)| := abs_add_le _ _
      _ = |f (N + h + 1) - f (1 + h)| +
          |(∑ n ∈ Finset.Icc 1 N, f (n + h)) - (∑ n ∈ Finset.Icc 1 N, f n)| := by
            rw [sum_shift_step]
      _ ≤ 2 + 2 * (h : ℝ) := add_le_add h1 ih
      _ = 2 * ((h + 1 : ℕ) : ℝ) := by push_cast; ring

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H2_R1.H1 := by
  intro f hf hshort
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨H, hH, N₀, hN₀⟩ := hshort (ε / 2) (by linarith)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  let N₁ : ℕ := max N₀ (Nat.ceil (4 * (H : ℝ) / ε) + 1)
  refine ⟨N₁, fun N hN => ?_⟩
  have hN_ge0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN_ge1 : Nat.ceil (4 * (H : ℝ) / ε) + 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt : 4 * (H : ℝ) / ε < (N : ℝ) := by
    have hceil : 4 * (H : ℝ) / ε ≤ (Nat.ceil (4 * (H : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (4 * (H : ℝ) / ε) : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 * (H : ℝ) / ε) < N)
    linarith
  have hshortN : (∑ n ∈ Finset.Icc 1 N, |∑ h ∈ Finset.range H, f (n + h)|) ≤
      (ε / 2) * (H : ℝ) * (N : ℝ) := hN₀ N hN_ge0
  have hdiff_le : |(H : ℝ) * (∑ n ∈ Finset.Icc 1 N, f n) -
      ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.range H, f (n + h)| ≤ 2 * (H : ℝ) ^ 2 := by
    have hrew : (H : ℝ) * (∑ n ∈ Finset.Icc 1 N, f n) -
        ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.range H, f (n + h) =
        ∑ h ∈ Finset.range H,
          ((∑ n ∈ Finset.Icc 1 N, f n) - (∑ n ∈ Finset.Icc 1 N, f (n + h))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_comm]
    rw [hrew]
    calc |∑ h ∈ Finset.range H,
            ((∑ n ∈ Finset.Icc 1 N, f n) - (∑ n ∈ Finset.Icc 1 N, f (n + h)))|
        ≤ ∑ h ∈ Finset.range H,
            |(∑ n ∈ Finset.Icc 1 N, f n) - (∑ n ∈ Finset.Icc 1 N, f (n + h))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ Finset.range H, (2 * (H : ℝ)) := by
          refine Finset.sum_le_sum fun h hh => ?_
          rw [abs_sub_comm]
          have hh_lt : h < H := Finset.mem_range.mp hh
          have hh_le : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh_lt.le
          exact (abs_sum_shift_sub_le f hf N h).trans (by linarith)
      _ = 2 * (H : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hHsum : (H : ℝ) * |∑ n ∈ Finset.Icc 1 N, f n| ≤
      (ε / 2) * (H : ℝ) * (N : ℝ) + 2 * (H : ℝ) ^ 2 := by
    have h1 : (H : ℝ) * |∑ n ∈ Finset.Icc 1 N, f n| =
        |(H : ℝ) * (∑ n ∈ Finset.Icc 1 N, f n)| := by
      rw [abs_mul, abs_of_pos hH_pos]
    rw [h1]
    have h2 : |(H : ℝ) * (∑ n ∈ Finset.Icc 1 N, f n)| ≤
        |(H : ℝ) * (∑ n ∈ Finset.Icc 1 N, f n) -
          ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.range H, f (n + h)| +
        |∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.range H, f (n + h)| := by
      have hsplit : (H : ℝ) * (∑ n ∈ Finset.Icc 1 N, f n) =
          ((H : ℝ) * (∑ n ∈ Finset.Icc 1 N, f n) -
            ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.range H, f (n + h)) +
          ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.range H, f (n + h) := by ring
      conv_lhs => rw [hsplit]
      exact abs_add_le _ _
    have h3 : |∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.range H, f (n + h)| ≤
        ∑ n ∈ Finset.Icc 1 N, |∑ h ∈ Finset.range H, f (n + h)| :=
      Finset.abs_sum_le_sum_abs _ _
    linarith
  have h2H2 : 2 * (H : ℝ) ^ 2 < (ε / 2) * (H : ℝ) * (N : ℝ) := by
    have h4H : 4 * (H : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    nlinarith
  have hH_strict : (H : ℝ) * |∑ n ∈ Finset.Icc 1 N, f n| < ε * (H : ℝ) * (N : ℝ) := by
    linarith
  have hsum_lt : |∑ n ∈ Finset.Icc 1 N, f n| < ε * (N : ℝ) := by
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hN_pos]
  exact (div_lt_iff₀ hN_pos).mpr hsum_lt
