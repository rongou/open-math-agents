import OMAStatements.S_oeis_a390596

open OMA.S_oeis_a390596

namespace OMA.P_oeis_a390596

lemma log_lo (x lo : ℝ) (n : ℕ) (h0 : 0 ≤ x) (h1 : x < 1)
    (h : lo ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x)) :
    lo ≤ Real.log (1 - x) := by
  have hb := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1) n
  rw [abs_of_nonneg h0] at hb
  have := (abs_le.mp hb).1
  linarith

lemma log_hi (x hi : ℝ) (n : ℕ) (h0 : 0 ≤ x) (h1 : x < 1)
    (h : -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) ≤ hi) :
    Real.log (1 - x) ≤ hi := by
  have hb := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1) n
  rw [abs_of_nonneg h0] at hb
  have := (abs_le.mp hb).2
  linarith

lemma exp_hi (x hi : ℝ) (n : ℕ) (hn : 0 < n) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : (∑ m ∈ Finset.range n, x ^ m / m.factorial) + x ^ n * (n + 1) / (n.factorial * n) ≤ hi) :
    Real.exp x ≤ hi := (Real.exp_bound' h0 h1 hn).trans h

lemma exp_lo (x lo : ℝ) (n : ℕ) (hn : 0 < n) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : lo ≤ (∑ m ∈ Finset.range n, x ^ m / m.factorial) - x ^ n * ((n + 1) / (n.factorial * n))) :
    lo ≤ Real.exp x := by
  have hb := Real.exp_bound (show |x| ≤ 1 by rw [abs_of_nonneg h0]; exact h1) hn
  rw [abs_of_nonneg h0] at hb
  have := (abs_le.mp hb).1
  push_cast at this
  linarith

lemma hA : (-0.2876820724517809274392190059938274315036 : ℝ) ≤ Real.log 3 - 2 * Real.log 2 ∧ Real.log 3 - 2 * Real.log 2 ≤ (-0.2876820724517809274392190059938274315034 : ℝ) := by
  have e : Real.log (1 - 1/4) = Real.log 3 - 2 * Real.log 2 := by
    rw [show (1:ℝ) - 1/4 = 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  rw [← e]
  exact ⟨log_lo _ _ 66 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]),
    log_hi _ _ 66 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])⟩

lemma hB : (-0.1177830356563834545387941094705217050685 : ℝ) ≤ 3 * Real.log 2 - 2 * Real.log 3 ∧ 3 * Real.log 2 - 2 * Real.log 3 ≤ (-0.1177830356563834545387941094705217050684 : ℝ) := by
  have e : Real.log (1 - 1/9) = 3 * Real.log 2 - 2 * Real.log 3 := by
    rw [show (1:ℝ) - 1/9 = 2 ^ 3 / 3 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [← e]
  exact ⟨log_lo _ _ 42 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]),
    log_hi _ _ 42 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])⟩

lemma hY1 : (-0.0550956400901989612087603748528143256684 : ℝ) ≤ Real.log (1 - (0.0536053696428138443507093284858587185513 : ℝ)) :=
  log_lo _ _ 34 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])

lemma hW1 : (-0.0159390303228527618517700525775229054850 : ℝ) ≤ Real.log (1 - (1/9 - 16/9 * (0.0536053696428138443507093284858587185513 : ℝ))) :=
  log_lo _ _ 24 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])

lemma hY2 : Real.log (1 - (0.0536053696428138443507093284858587185499 : ℝ)) ≤ (-0.0550956400901989612087603748528143256668 : ℝ) :=
  log_hi _ _ 34 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])

lemma hW2 : Real.log (1 - (1/9 - 16/9 * (0.0536053696428138443507093284858587185499 : ℝ))) ≤ (-0.0159390303228527618517700525775229054874 : ℝ) :=
  log_hi _ _ 24 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])

lemma logx (y : ℝ) (hy : y < 1) :
    Real.log (2/3 * (1 - y)) = Real.log 2 - Real.log 3 + Real.log (1 - y) := by
  rw [Real.log_mul (by norm_num) (by linarith), Real.log_div (by norm_num) (by norm_num)]

lemma log1x (y : ℝ) (hy : y > -1/2) :
    Real.log (1 - 2/3 * (1 - y)) = Real.log 3 - 3 * Real.log 2 + Real.log (1 - (1/9 - 16/9 * y)) := by
  rw [show (1:ℝ) - 2/3 * (1 - y) = 3 / 2 ^ 3 * (1 - (1/9 - 16/9 * y)) by ring,
    Real.log_mul (by norm_num) (by nlinarith), Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  push_cast; ring

lemma hent (p : ℝ) : h p = Real.binEntropy p := by
  simp only [h, Real.binEntropy, Real.log_inv]; ring

lemma hX1 : h (2/3 * (1 - (0.0536053696428138443507093284858587185513 : ℝ))) ≤ (0.6584589953279278500329446699123713078447 : ℝ) := by
  have a := hA; have b := hB; have c := hY1; have d := hW1
  rw [h, logx _ (by norm_num), log1x _ (by norm_num)]
  nlinarith [a.1, a.2, b.1, b.2]

lemma hX2 : (0.6584589953279278500329446699123713078423 : ℝ) ≤ h (2/3 * (1 - (0.0536053696428138443507093284858587185499 : ℝ))) := by
  have a := hA; have b := hB; have c := hY2; have d := hW2
  rw [h, logx _ (by norm_num), log1x _ (by norm_num)]
  nlinarith [a.1, a.2, b.1, b.2]

lemma hx : 2/3 * (1 - (0.0536053696428138443507093284858587185513 : ℝ)) ≤ Real.log 2 / Real.log 3 ∧
    Real.log 2 / Real.log 3 ≤ 2/3 * (1 - (0.0536053696428138443507093284858587185499 : ℝ)) := by
  have a := hA; have b := hB
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [le_div_iff₀ h3]; linarith [a.1, a.2, b.1, b.2]
  · rw [div_le_iff₀ h3]; linarith [a.1, a.2, b.1, b.2]

lemma hH : (0.6584589953279278500329446699123713078423 : ℝ) ≤ h (Real.log 2 / Real.log 3) ∧ h (Real.log 2 / Real.log 3) ≤ (0.6584589953279278500329446699123713078447 : ℝ) := by
  have hm := hx
  have m1 : (2/3 * (1 - (0.0536053696428138443507093284858587185513 : ℝ)) : ℝ) ∈ Set.Icc 2⁻¹ 1 := by norm_num
  have m2 : (2/3 * (1 - (0.0536053696428138443507093284858587185499 : ℝ)) : ℝ) ∈ Set.Icc 2⁻¹ 1 := by norm_num
  have mx : Real.log 2 / Real.log 3 ∈ Set.Icc 2⁻¹ 1 :=
    ⟨le_trans m1.1 hm.1, le_trans hm.2 m2.2⟩
  have anti := Real.binEntropy_strictAntiOn.antitoneOn
  constructor
  · have := anti mx m2 hm.2
    rw [← hent, ← hent] at this
    linarith [hX2]
  · have := anti m1 mx hm.1
    rw [← hent, ← hent] at this
    linarith [hX1]

end OMA.P_oeis_a390596

theorem OMA.solution : type_of% @OMA.S_oeis_a390596.main := by
  have H := OMA.P_oeis_a390596.hH
  have eu : Real.exp (0.6584589953279278500329446699123713078447 : ℝ) ≤ (1.9318131064668754472110758356067333136647 : ℝ) :=
    OMA.P_oeis_a390596.exp_hi _ _ 32 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have el : (1.9318131064668754472110758356067333136599 : ℝ) ≤ Real.exp (0.6584589953279278500329446699123713078423 : ℝ) :=
    OMA.P_oeis_a390596.exp_lo _ _ 32 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have u1 := Real.exp_le_exp.mpr H.2
  have l1 := Real.exp_le_exp.mpr H.1
  unfold v
  constructor
  · calc (1.931813106466875447211075835606 : ℝ) < (1.9318131064668754472110758356067333136599 : ℝ) := by norm_num
      _ ≤ _ := el
      _ ≤ _ := l1
  · calc _ ≤ _ := u1
      _ ≤ (1.9318131064668754472110758356067333136647 : ℝ) := eu
      _ < (1.931813106466875447211075835607 : ℝ) := by norm_num

