import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4

/-!
Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point.R4.H2`:
Abel/Kronecker summation-by-parts transfer from Cesàro cancellation to logarithmic cancellation.

For any `f : ℕ → ℝ` with `(∑ n ∈ Icc 1 N, f n) / N → 0`, we write `S N = ∑ n ∈ Icc 1 N, f n`
and apply exact summation by parts for `1 ≤ N`:
  `∑ n ∈ Icc 1 N, f n / n = S N / N + ∑ n ∈ Icc 1 (N - 1), S n / (n * (n + 1))`.
Combining `|S n / n| < δ` for `n ≥ N₀` with the telescoping bound
`∑ n ∈ Icc 1 (N - 1), 1 / (n + 1) ≤ Real.log N` yields
`(∑ n ∈ Icc 1 N, f n / n) / Real.log N → 0`.
-/

open Finset Filter Topology

private lemma icc_one_succ (k : ℕ) :
    Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext n
  simp only [mem_Icc, mem_insert]
  omega

private lemma abel_harmonic (f : ℕ → ℝ) :
    ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, f n / (n : ℝ)) =
        (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ) +
          ∑ n ∈ Finset.Icc 1 (N - 1),
            (∑ j ∈ Finset.Icc 1 n, f j) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    have hnot' : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsum_succ :
        (∑ n ∈ Finset.Icc 1 (k + 1), f n) = (∑ n ∈ Finset.Icc 1 k, f n) + f (k + 1) := by
      rw [icc_one_succ, sum_insert hnot, add_comm]
    have hlhs :
        (∑ n ∈ Finset.Icc 1 (k + 1), f n / (n : ℝ)) =
          (∑ n ∈ Finset.Icc 1 k, f n / (n : ℝ)) + f (k + 1) / ((k : ℝ) + 1) := by
      rw [icc_one_succ, sum_insert hnot, add_comm]
      push_cast
      rfl
    have hsub : k + 1 - 1 = k := by omega
    have hrhs_tail :
        (∑ n ∈ Finset.Icc 1 k, (∑ j ∈ Finset.Icc 1 n, f j) / ((n : ℝ) * ((n : ℝ) + 1))) =
          (∑ n ∈ Finset.Icc 1 (k - 1),
              (∑ j ∈ Finset.Icc 1 n, f j) / ((n : ℝ) * ((n : ℝ) + 1))) +
            (∑ j ∈ Finset.Icc 1 k, f j) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      have heq : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext n
        simp only [mem_Icc, mem_insert]
        omega
      nth_rw 1 [heq]
      rw [sum_insert hnot', add_comm]
    rw [hlhs, ih, hsub, hrhs_tail, hsum_succ]
    push_cast
    field_simp [hk_ne, hk1_ne]
    ring

private lemma inv_succ_le_log_diff (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
  rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
  have hdiv : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((1 : ℝ) / ((n : ℝ) + 1)) := by
    field_simp [hn1_pos.ne']
    ring
  linarith

private lemma harmonic_tail_le_log :
    ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((n : ℝ) + 1)) ≤ Real.log (N : ℝ) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsub : k + 1 - 1 = k := by omega
    have heq : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    rw [hsub, heq, sum_insert hnot]
    have hstep := inv_succ_le_log_diff k hk
    push_cast
    linarith

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4.H2 := by
  intro f hces
  rw [Metric.tendsto_atTop] at hces ⊢
  intro ε hε
  set δ : ℝ := ε / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀', hN₀'⟩ := hces δ hδ
  let N₀ : ℕ := max 1 N₀'
  have hN₀_pos : 1 ≤ N₀ := le_max_left _ _
  have hS_small : ∀ n : ℕ, N₀ ≤ n →
      |(∑ j ∈ Finset.Icc 1 n, f j) / (n : ℝ)| < δ := by
    intro n hn
    have h := hN₀' n ((le_max_right 1 N₀').trans hn)
    rw [Real.dist_eq, sub_zero] at h
    exact h
  let S : ℕ → ℝ := fun n => ∑ j ∈ Finset.Icc 1 n, f j
  let C : ℝ := ∑ n ∈ Finset.Icc 1 (N₀ - 1), |S n / ((n : ℝ) * ((n : ℝ) + 1))|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let L : ℝ := max 1 ((C + δ) / δ)
  let M : ℕ := max (N₀ + 1) (Nat.ceil (Real.exp L) + 2)
  refine ⟨M, fun N hNM => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNN₀ : N₀ ≤ N := by omega
  have hN_gt_exp : Real.exp L < (N : ℝ) := by
    have h1 : (Nat.ceil (Real.exp L) + 2 : ℕ) ≤ N := (le_max_right _ _).trans hNM
    have h2 : (Real.exp L : ℝ) ≤ (Nat.ceil (Real.exp L) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (Real.exp L) : ℝ) + 2) ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hlog_gt_L : L < Real.log (N : ℝ) := by
    have hpos_exp : 0 < Real.exp L := Real.exp_pos L
    have h := Real.log_lt_log hpos_exp hN_gt_exp
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1)
    ((le_max_left 1 _).trans hlog_gt_L.le)
  have hlog_gt_ratio : (C + δ) / δ < Real.log (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hlog_gt_L
  have hCδ_lt : C + δ < δ * Real.log (N : ℝ) := by
    linarith [(div_lt_iff₀ hδ).mp hlog_gt_ratio]
  have habel := abel_harmonic f N hN1
  have hsplit :
      (∑ n ∈ Finset.Icc 1 (N - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))) =
        (∑ n ∈ Finset.Icc 1 (N₀ - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))) +
          ∑ n ∈ Finset.Icc N₀ (N - 1), S n / ((n : ℝ) * ((n : ℝ) + 1)) := by
    have hdisj : Disjoint (Finset.Icc 1 (N₀ - 1)) (Finset.Icc N₀ (N - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc 1 (N₀ - 1) ∪ Finset.Icc N₀ (N - 1) = Finset.Icc 1 (N - 1) := by
      ext x
      simp only [mem_union, mem_Icc]
      omega
    rw [← sum_union hdisj, hunion]
  have hhead :
      |∑ n ∈ Finset.Icc 1 (N₀ - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))| ≤ C :=
    abs_sum_le_sum_abs _ _
  have htail :
      |∑ n ∈ Finset.Icc N₀ (N - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))| ≤
        δ * Real.log (N : ℝ) := by
    calc
      |∑ n ∈ Finset.Icc N₀ (N - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))|
          ≤ ∑ n ∈ Finset.Icc N₀ (N - 1), |S n / ((n : ℝ) * ((n : ℝ) + 1))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc N₀ (N - 1), δ * ((1 : ℝ) / ((n : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_ge : N₀ ≤ n := (mem_Icc.mp hn).1
            have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hsm : |S n / (n : ℝ)| < δ := hS_small n hn_ge
            have hrew : S n / ((n : ℝ) * ((n : ℝ) + 1)) = (S n / (n : ℝ)) / ((n : ℝ) + 1) := by
              rw [div_div]
            rw [hrew, abs_div, abs_of_pos hn1_pos, mul_one_div]
            exact div_le_div_of_nonneg_right hsm.le hn1_pos.le
      _ = δ * ∑ n ∈ Finset.Icc N₀ (N - 1), (1 : ℝ) / ((n : ℝ) + 1) := by
            rw [Finset.mul_sum]
      _ ≤ δ * ∑ n ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((n : ℝ) + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hδ.le
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro x hx
            simp only [mem_Icc] at hx ⊢
            omega
      _ ≤ δ * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left (harmonic_tail_le_log N hN1) hδ.le
  have hbd : |S N / (N : ℝ)| < δ := hS_small N hNN₀
  have hnum : |∑ n ∈ Finset.Icc 1 N, f n / (n : ℝ)| < 2 * δ * Real.log (N : ℝ) := by
    have htri1 :
        |∑ n ∈ Finset.Icc 1 N, f n / (n : ℝ)| ≤
          |S N / (N : ℝ)| +
            |∑ n ∈ Finset.Icc 1 (N₀ - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))| +
            |∑ n ∈ Finset.Icc N₀ (N - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))| := by
      rw [habel]
      change |S N / (N : ℝ) + ∑ n ∈ Finset.Icc 1 (N - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))| ≤ _
      rw [hsplit]
      calc
        |S N / (N : ℝ) +
            ((∑ n ∈ Finset.Icc 1 (N₀ - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))) +
              ∑ n ∈ Finset.Icc N₀ (N - 1), S n / ((n : ℝ) * ((n : ℝ) + 1)))|
            ≤ |S N / (N : ℝ)| +
              |(∑ n ∈ Finset.Icc 1 (N₀ - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))) +
                ∑ n ∈ Finset.Icc N₀ (N - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))| := abs_add_le _ _
        _ ≤ |S N / (N : ℝ)| +
              (|∑ n ∈ Finset.Icc 1 (N₀ - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))| +
                |∑ n ∈ Finset.Icc N₀ (N - 1), S n / ((n : ℝ) * ((n : ℝ) + 1))|) :=
              add_le_add le_rfl (abs_add_le _ _)
        _ = _ := by ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog_pos]
  rw [div_lt_iff₀ hlog_pos]
  nlinarith [hδ, hlog_pos, hδ_def]
