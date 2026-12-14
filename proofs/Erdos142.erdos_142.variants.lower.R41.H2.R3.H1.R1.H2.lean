import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R41.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R41.H2.R3.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R41.H2.R3.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R41.H2.R3.H1.R2.H2.lean

/-! A dyadic estimate for the logarithmically weighted sum. -/

open Finset Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1.H2 := by
  classical
  intro D hD
  let K := 4 * D / log 2 ^ 2
  have hL : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, ?_⟩
  intro A hA
  let S (k : ℕ) := A ∩ Icc 1 (2 ^ k)
  let w (n : ℕ) := log (n : ℝ) / n
  have bound (k : ℕ) : ∑ n ∈ S k, w n ≤ K - K / (k + 1) := by
    induction k with
    | zero =>
      by_cases ha : 1 ∈ A <;> simp [S, w, ha]
    | succ k ih =>
      let T := S (k+1) \ S k
      have sub : S k ⊆ S (k+1) := by
        intro n hn
        simp only [S, mem_inter, mem_Icc] at hn ⊢
        exact ⟨hn.1, hn.2.1, hn.2.2.trans (by rw [pow_succ]; omega)⟩
      let x : ℝ := (k : ℝ) + 1
      have hx : 0 < x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hp : 0 < (2 : ℝ)^k := by positivity
      have hxl : 0 < x * log 2 := mul_pos hx hL
      have endpoint : log ((2 : ℝ)^(k+1)) = x * log 2 := by simp [Real.log_pow, x]
      have pointwise (n : ℕ) (hn : n ∈ T) : w n ≤ x * log 2 / 2^k := by
        obtain ⟨ht, hb⟩ := mem_sdiff.mp hn
        obtain ⟨ha, h1, h2⟩ := (show n ∈ A ∧ 1 ≤ n ∧ n ≤ 2^(k+1) by simpa [S] using ht)
        have hlo : 2^k < n := by
          by_contra! hh
          exact hb (mem_inter.mpr ⟨ha, mem_Icc.mpr ⟨h1, hh⟩⟩)
        have hr : (2 : ℝ)^k ≤ n := by exact_mod_cast hlo.le
        have hnpos := hp.trans_le hr
        have hlog := Real.log_le_log hnpos (show (n : ℝ) ≤ 2^(k+1) by exact_mod_cast h2)
        rw [endpoint] at hlog
        exact div_le_div₀ hxl.le hlog hp hr
      have count := hA (2^(k+1)) (by positivity)
      change ((S (k+1)).card : ℝ) * _ ≤ _ at count
      push_cast at count
      rw [endpoint, pow_succ (2 : ℝ) k] at count
      have ct : (T.card : ℝ) ≤ (S (k+1)).card := by
        exact_mod_cast card_le_card (sdiff_subset : T ⊆ S (k+1))
      have mass := (mul_le_mul_of_nonneg_right ct (pow_nonneg hxl.le 3)).trans count
      have shell : ∑ n ∈ T, w n ≤ 2 * D / (x * log 2)^2 := by
        calc
          _ ≤ ∑ _n ∈ T, x * log 2 / 2^k := sum_le_sum pointwise
          _ = (T.card : ℝ) * (x * log 2 / 2^k) := by simp
          _ ≤ _ := by
            apply (le_div_iff₀ (sq_pos_of_pos hxl)).mpr
            field_simp [hp.ne']
            linarith only [mass]
      have split := sum_sdiff sub (f := w)
      change ∑ n ∈ T, w n + _ = _ at split
      rw [← split]
      push_cast
      change _ ≤ K - K / (x + 1)
      have inc : 2 * D / (x * log 2)^2 ≤ K / x - K / (x+1) := by
        dsimp only [K]
        field_simp
        have hx1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [mul_nonneg (sub_nonneg.mpr hx1) hD.le]
      change _ ≤ K - K / x at ih
      linarith
  let k := A.sup id
  have eqsum : ∑ n ∈ A, w n = ∑ n ∈ S k, w n := by
    symm
    apply sum_subset_zero_on_sdiff (inter_subset_left)
    · intro n hn
      obtain ⟨ha, hb⟩ := mem_sdiff.mp hn
      have hu : n ≤ 2^k := (le_sup (f := id) ha : n ≤ k).trans (Nat.le_of_lt (Nat.lt_two_pow_self))
      have hz : n = 0 := by
        by_contra! hh
        exact hb (mem_inter.mpr ⟨ha, mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hh, hu⟩⟩)
      simp [hz, w]
    · intros
      rfl
  change ∑ n ∈ A, w n ≤ K
  rw [eqsum]
  exact (bound k).trans (sub_le_self _ (div_nonneg hK (by positivity)))
