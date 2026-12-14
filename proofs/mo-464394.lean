import OMAStatements.S_mo_464394

open OMA.S_mo_464394

theorem OMA.solution : type_of% @OMA.S_mo_464394.main := by
  refine ⟨?_, ?_⟩
  · intro A F approx c x h K hh hyp
    have h1 := hyp h hh le_rfl
    have h2 := hyp (h / 2) (by positivity) (by linarith)
    have e2 : (h / 2) ^ 2 = h ^ 2 / 4 := by ring
    have e4 : (h / 2) ^ 4 = h ^ 4 / 16 := by ring
    rw [e2, e4] at h2
    rw [abs_le] at h1 h2
    show |(4 / 3 : ℝ) * approx (h / 2) x - (1 / 3) * approx h x - F x| ≤ (5 / 12) * K * h ^ 4
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · refine ⟨fun _ => 0, fun h x => if h < x.2.1 then x.1 * h ^ 2 else 0, fun x => x.1,
      ?_, ?_, ?_, ?_⟩
    · intro x
      exact Iff.rfl
    · intro x h hh
      show |(if h < x.2.1 then x.1 * h ^ 2 else 0) - 0| ≤ h ^ 2 * |x.1|
      split_ifs with hlt
      · rw [sub_zero, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2), mul_comm]
      · rw [sub_zero, abs_zero]
        positivity
    · intro x
      by_cases hx : 0 < x.2.1
      · refine ⟨x.1, 0, x.2.1, hx, ?_⟩
        intro h hh hlt
        show (if h < x.2.1 then x.1 * h ^ 2 else 0) = 0 + x.1 * h ^ 2 + 0 * h ^ 4
        rw [if_pos hlt]
        ring
      · refine ⟨0, 0, 1, one_pos, ?_⟩
        intro h hh _
        have hn : ¬ h < x.2.1 := not_lt.mpr (by linarith [not_lt.mp hx])
        show (if h < x.2.1 then x.1 * h ^ 2 else 0) = 0 + 0 * h ^ 2 + 0 * h ^ 4
        rw [if_neg hn]
        ring
    · rintro ⟨K, δ, hδ, H⟩
      have hM : (0 : ℝ) < 3 * (|K| + 1) := by positivity
      have hb : 0 < min (δ / 2) (1 / (3 * (|K| + 1))) := lt_min (by positivity) (by positivity)
      have hbδ : min (δ / 2) (1 / (3 * (|K| + 1))) < δ :=
        lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hb3 : min (δ / 2) (1 / (3 * (|K| + 1))) * (3 * (|K| + 1)) ≤ 1 :=
        (le_div_iff₀ hM).mp (min_le_right _ _)
      generalize min (δ / 2) (1 / (3 * (|K| + 1))) = b at hb hbδ hb3
      have hKb : 0 ≤ |K| * b := mul_nonneg (abs_nonneg K) hb.le
      have g1 : |K| * b ≤ 1 / 3 := by nlinarith
      have g2 : b ≤ 1 / 3 := by nlinarith
      have g3 : K * b ^ 2 ≤ |K| * b * b := by nlinarith [le_abs_self K, sq_nonneg b]
      have g4 : |K| * b * b ≤ 1 / 3 * (1 / 3) := mul_le_mul g1 g2 hb.le (by norm_num)
      have hK : K * b ^ 2 ≤ 1 / 9 := by linarith
      have e1 : b / 2 < b := by linarith
      have e2 : ¬ b < b := lt_irrefl b
      have key := H (1, b, 0) b hb hbδ
      change |(4 / 3 : ℝ) * (if b / 2 < b then (1 : ℝ) * (b / 2) ^ 2 else 0)
        - (1 / 3) * (if b < b then (1 : ℝ) * b ^ 2 else 0) - 0| ≤ K * b ^ 4 * |(1 : ℝ)| at key
      rw [if_pos e1, if_neg e2] at key
      have e : (4 / 3 : ℝ) * (1 * (b / 2) ^ 2) - 1 / 3 * 0 - 0 = b ^ 2 / 3 := by ring
      rw [e, abs_one, mul_one, abs_of_nonneg (by positivity)] at key
      nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg b), pow_pos hb 2]
