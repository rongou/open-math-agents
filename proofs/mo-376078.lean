import OMAStatements.S_mo_376078
import Mathlib

private lemma collapse (η ε : ℝ) (hp : 0 < η) (h1 : η < 1) (he : ε < 1) :
    ∃ (d : ℝ) (α : ℕ) (f : ℕ → ℝ) (v : ℝ),
        0 < d ∧ η ^ (2 * α + 2) < d ∧ d ≤ η ^ (2 * α) ∧
        Filter.Tendsto f Filter.atTop (nhds v) ∧
        (∀ k : ℕ, |v - f k| ≤ η ^ (4 + 2 * (k : ℝ) * (1 - η))) ∧
        (∀ k : ℕ, η ^ (2 * k + 2) < d → d ≤ η ^ (2 * k) →
          (1 - η ^ 3) / (1 + η ^ 2) ^ k ≤ |f k| / d ∧
          |f k| / d ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ k) ∧
        |v| / d < (1 - ε) * d ^ ε := by
  obtain ⟨a, ha⟩ := exists_nat_ge (2 / η)
  have hh := (div_le_iff₀ hp).mp ha
  let d := η ^ (2*a)
  have hd : 0 < d := pow_pos hp _
  refine ⟨d, a, fun k => if k = a then d else 0, 0, hd, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
  · exact pow_lt_pow_right_of_lt_one₀ hp h1 (by omega : 2*a < 2*a+2)
  · apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop a] with k hk
    simp [ne_of_gt hk]
  · intro k
    dsimp only
    split_ifs with hk
    · subst k
      simp only [zero_sub, abs_neg, abs_of_pos hd]
      dsimp [d]
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge hp h1.le
      push_cast
      nlinarith
    · simpa using (Real.rpow_nonneg hp.le (4 + 2 * (k : ℝ) * (1 - η)))
  · intro k hl hu
    have eq : k = a := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact (not_le.mpr hl) (pow_le_pow_of_le_one hp.le h1.le (by omega : 2*k+2 ≤ 2*a))
      · exact (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hp h1 (by omega : 2*a < 2*k))) hu
    subst k
    change (1-η^3)/(1+η^2)^a ≤ |if a=a then d else 0|/d ∧ |if a=a then d else 0|/d ≤ _
    simp [abs_of_pos hd, hd.ne']
    have H : 1 ≤ (1+η^2)^a := one_le_pow₀ (by nlinarith [sq_nonneg η])
    constructor
    · apply (div_le_iff₀ (by positivity : 0 < (1+η^2)^a)).mpr
      nlinarith [H, pow_nonneg hp.le 3]
    · have hthree : 0 ≤ η^3 := pow_nonneg hp.le 3
      have hprod : 0 ≤ η^3 * (1 + η^2)^a := mul_nonneg hthree (by positivity)
      nlinarith [H, hprod]
  · simp only [abs_zero, zero_div]
    exact mul_pos (sub_pos.mpr he) (Real.rpow_pos_of_pos hd _)

private lemma scaleBound (η ε d : ℝ) (a : ℕ) (hp : 0 < η) (hq : η ≤ 1/4) (hs : η ≤ ε/8) (hd : 0 < d) (hu : d ≤ η^(2*a)) :
    (1+η^2)^a ≤ Real.exp (-(Real.log d) * ε / 2) := by
  have hl := Real.log_le_sub_one_of_pos hp
  have he : 0 ≤ ε := by linarith
  have hbase : 1+η^2 ≤ Real.exp (-Real.log η * ε) := by
    have := Real.add_one_le_exp (-Real.log η * ε)
    nlinarith [mul_nonneg (show 0 ≤ -Real.log η - 1/2 by linarith) he, mul_nonneg hp.le (show 0 ≤ 1-η by linarith)]
  have hlog := Real.log_le_log hd hu
  rw [Real.log_pow] at hlog
  push_cast at hlog
  calc
    _ ≤ (Real.exp (-Real.log η * ε))^a := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((a : ℝ)*(-Real.log η * ε)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(Real.log d) * ε / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog) he]

 theorem OMA.solution : type_of% @OMA.S_mo_376078.main := by
  constructor
  · intro η ε hp h1 _ he
    exact collapse η ε hp h1 he
  intro E _ _ η ε d a T U x y x₀ y₀ hp hq hs he he1 hd hd2 hl hu hT hI hU h0 hx hy
  let A := (1+η^2)^a
  let b := Real.exp (-Real.log d * ε / 2)
  have hA : A ≤ b := scaleBound η ε d a hp hq hs hd hu
  have hAp : 0 < A := by dsimp [A]; positivity
  have hlog := Real.log_le_sub_one_of_pos hd
  have hb : 1+4*η^2 ≤ b := by
    dsimp [b]
    have := Real.add_one_le_exp (-Real.log d * ε / 2)
    nlinarith [mul_nonneg (show 0 ≤ -Real.log d - 1/2 by linarith) he.le, mul_nonneg hp.le (show 0 ≤ 1/4-η by linarith)]
  have hb1 : 1 ≤ b := by nlinarith [sq_nonneg η]
  have hb2 : b*b = d^(-ε) := by
    rw [Real.rpow_def_of_pos hd]; dsimp [b]; rw [← Real.exp_add]; congr 1 <;> ring
  have hb3 : d^ε * (b*b) = 1 := by rw [hb2, ← Real.rpow_add hd]; simp
  rw [pow_add] at hl
  have q := pow_pos hp (2*a)
  have err : η^6 * η^(2*a) + 3*(η^4 * η^(2*a)) ≤ 4*η^2*d := by
    have h4 : η^4 ≤ η^2 := pow_le_pow_of_le_one hp.le (by linarith) (by decide)
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (mul_nonneg (sq_nonneg η) q.le), mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hl.le)]
  have hy' := hU (y-y₀)
  have dist : |‖T (x-y)‖ - ‖T (x₀-y₀)‖| ≤ ‖T (x-x₀)‖ + ‖T (y-y₀)‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : T (x-y) - T (x₀-y₀) = T (x-x₀) - T (y-y₀) := by simp only [map_sub]; abel
    rw [e]; exact norm_sub_le _ _
  rcases abs_le.mp dist with ⟨dl, du⟩
  rcases abs_le.mp h0 with ⟨zl, zu⟩
  have lo : (1-4*η^2)*d ≤ ‖T (x-y)‖ := by linarith
  have hi : ‖T (x-y)‖ ≤ (1+4*η^2)*d := by linarith
  have hs' : 4*η^2 ≤ ε := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hq)]
  have hh : A * d^ε ≤ 1 := by
    calc
      _ ≤ (b*b)*d^ε := mul_le_mul_of_nonneg_right (hA.trans (by nlinarith [mul_nonneg (by linarith : 0 ≤ b) (sub_nonneg.mpr hb1)])) (Real.rpow_nonneg hd.le _)
      _ = 1 := by linarith
  constructor
  · apply (le_div_iff₀ hd).mpr
    apply le_of_mul_le_mul_left _ hAp
    calc
      A * ((1-ε)*d^ε*d) = (A*d^ε)*((1-ε)*d) := by ring
      _ ≤ 1*((1-ε)*d) := mul_le_mul_of_nonneg_right hh (mul_nonneg (sub_nonneg.mpr he1) hd.le)
      _ ≤ (1-4*η^2)*d := by nlinarith [mul_nonneg (sub_nonneg.mpr hs') hd.le]
      _ ≤ _ := lo.trans (hT _)
  · apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ A * ‖T (x-y)‖ := hI _
      _ ≤ A * ((1+4*η^2)*d) := mul_le_mul_of_nonneg_left hi hAp.le
      _ ≤ b * (b*d) := mul_le_mul hA (mul_le_mul_of_nonneg_right hb hd.le) (by positivity) (by linarith)
      _ = d^(-ε)*d := by rw [← hb2]; ring
