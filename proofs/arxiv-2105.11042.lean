import OMAStatements.S_arxiv_2105_11042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_11042.main := by
  refine ⟨?_, ?_⟩
  · refine Set.InvOn.bijOn (f' := fun y : ℝ × ℝ × ℝ × ℝ =>
        ((y.1 / (y.1 / (y.1 + y.2.1 * (1 - y.2.2.2))) ^ 2) -
            y.2.2.1 * (y.1 / (y.1 / (y.1 + y.2.1 * (1 - y.2.2.2))) ^ 2) ^ 2 /
              ((y.2.2.2 * y.2.1 / (y.1 / (y.1 + y.2.1 * (1 - y.2.2.2)))) ^ 2 +
                y.2.2.1 * (y.1 / (y.1 / (y.1 + y.2.1 * (1 - y.2.2.2))) ^ 2)),
          y.2.2.2 * y.2.1 / (y.1 / (y.1 + y.2.1 * (1 - y.2.2.2))),
          y.2.2.1 * (y.1 / (y.1 / (y.1 + y.2.1 * (1 - y.2.2.2))) ^ 2) ^ 2 /
              ((y.2.2.2 * y.2.1 / (y.1 / (y.1 + y.2.1 * (1 - y.2.2.2)))) ^ 2 +
                y.2.2.1 * (y.1 / (y.1 / (y.1 + y.2.1 * (1 - y.2.2.2))) ^ 2)),
          y.1 / (y.1 + y.2.1 * (1 - y.2.2.2)))) ⟨?_, ?_⟩ ?_ ?_
    · rintro ⟨t, r, q, u⟩ ⟨ht, hr, hq, hu, hu1⟩
      dsimp only
      have h1u : 0 < 1 - u := by linarith
      have hs : 0 < t + q := by linarith
      have hD : 0 < r + (1 - u) * (t + q) := by positivity
      have e0 : (u * (1 - u) * (t + q) + u * r) * (1 - r / (r + (1 - u) * (t + q)))
          = u * (1 - u) * (t + q) := by
        rw [one_sub_div hD.ne']
        field_simp
        ring
      have e1 : u ^ 2 * (t + q) / (u ^ 2 * (t + q) + u * (1 - u) * (t + q)) = u := by
        field_simp
        ring
      rw [e0, e1]
      have e2 : u ^ 2 * (t + q) / u ^ 2 = t + q := by field_simp
      have e3 : r / (r + (1 - u) * (t + q)) * (u * (1 - u) * (t + q) + u * r) / u = r := by
        field_simp
        try ring
      rw [e2, e3]
      have e4 : r ^ 2 * q / (t * (t + q)) * (t + q) ^ 2 /
          (r ^ 2 + r ^ 2 * q / (t * (t + q)) * (t + q)) = q := by
        field_simp
        try ring
      rw [e4]
      simp
    · rintro ⟨T, R, Q, U⟩ ⟨hT, hR, hQ, hU, hU1⟩
      dsimp only
      have h1U : 0 < 1 - U := by linarith
      have hW : 0 < T + R * (1 - U) := by positivity
      generalize hv : T / (T + R * (1 - U)) = v
      have hv0 : 0 < v := by rw [← hv]; positivity
      have hvW : v * (T + R * (1 - U)) = T := by rw [← hv]; field_simp
      generalize hs : T / v ^ 2 = s
      have hs0 : 0 < s := by rw [← hs]; positivity
      have hTs : T = v ^ 2 * s := by rw [← hs]; field_simp
      generalize hr : U * R / v = r
      have hr0 : 0 < r := by rw [← hr]; positivity
      have hrv : r * v = U * R := by rw [← hr]; field_simp
      generalize hq : Q * s ^ 2 / (r ^ 2 + Q * s) = q
      have hN : 0 < r ^ 2 + Q * s := by positivity
      have hq' : q * (r ^ 2 + Q * s) = Q * s ^ 2 := by rw [← hq]; field_simp
      have ht : s - q = s * r ^ 2 / (r ^ 2 + Q * s) := by
        rw [← hq]; field_simp; ring
      have ht0 : 0 < s - q := by rw [ht]; positivity
      have hRv : R * (1 - U) = v * (1 - v) * s := by
        have : v * (v ^ 2 * s + R * (1 - U)) = v ^ 2 * s := by rw [← hTs]; exact hvW
        have h3 : v * (v ^ 2 * s + R * (1 - U)) = v * (v * s) := by linear_combination this
        have h4 := mul_left_cancel₀ hv0.ne' h3
        linear_combination h4
      have hv1 : v < 1 := by
        rw [← hv, div_lt_one hW]
        nlinarith [mul_pos hR h1U]
      have hden : 0 < r + (1 - v) * (s - q + q) := by
        have : 0 < 1 - v := by linarith
        rw [sub_add_cancel]
        positivity
      simp only [Prod.mk.injEq]
      refine ⟨by rw [hTs]; ring, ?_, ?_, ?_⟩
      · linear_combination -hRv + hrv
      · have ht0 : 0 < s - q := by rw [ht]; positivity
        rw [div_eq_iff (mul_ne_zero ht0.ne' (by rw [sub_add_cancel]; exact hs0.ne'))]
        linear_combination hq'
      · rw [div_eq_iff hden.ne']
        apply mul_left_cancel₀ hv0.ne'
        linear_combination (1 - U) * hrv + U * hRv
    · rintro ⟨t, r, q, u⟩ ⟨ht, hr, hq, hu, hu1⟩
      dsimp only
      have h1u : 0 < 1 - u := by linarith
      have hs : 0 < t + q := by linarith
      refine ⟨by positivity, by positivity, by positivity, by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      nlinarith [mul_pos h1u hs]
    · rintro ⟨T, R, Q, U⟩ ⟨hT, hR, hQ, hU, hU1⟩
      dsimp only
      have h1U : 0 < 1 - U := by linarith
      have hW : 0 < T + R * (1 - U) := by positivity
      generalize hv : T / (T + R * (1 - U)) = v
      have hv0 : 0 < v := by rw [← hv]; positivity
      have hv1 : v < 1 := by
        rw [← hv, div_lt_one hW]
        nlinarith [mul_pos hR h1U]
      generalize hs : T / v ^ 2 = s
      have hs0 : 0 < s := by rw [← hs]; positivity
      generalize hr : U * R / v = r
      have hr0 : 0 < r := by rw [← hr]; positivity
      generalize hq : Q * s ^ 2 / (r ^ 2 + Q * s) = q
      have hq0 : 0 < q := by rw [← hq]; positivity
      have ht : s - q = s * r ^ 2 / (r ^ 2 + Q * s) := by
        rw [← hq]; field_simp; ring
      have ht0 : 0 < s - q := by rw [ht]; positivity
      exact ⟨ht0, hr0, hq0, hv0, hv1⟩
  · intro t r q u ht hr hq hu hu1
    dsimp only
    have key : ∀ a b c d e f g h i j w : ℝ,
        Matrix.det !![a, 0, a, b; c, w, c, d; e, f, g, 0; h, i, h, j] =
          (e - g) * (-a * (w * j - d * i) + b * (w * h - c * i)) := by
      intro a b c d e f g h i j w
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have e1 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
      have e2 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
      simp only [e1, e2]
      simp
      ring
    have hs : 0 < t + q := by linarith
    have h1u : 0 < 1 - u := by linarith
    have hD : 0 < r + (1 - u) * (t + q) := by positivity
    refine ⟨?_, by positivity, ?_⟩
    · rw [key]
      field_simp
      ring
    · have hT : 0 < u ^ 2 * (t + q) := by positivity
      have hQ : 0 < r ^ 2 * q / (t * (t + q)) := by positivity
      have hTQ : Real.sqrt (u ^ 2 * (t + q)) * Real.sqrt (r ^ 2 * q / (t * (t + q))) =
          u * r * Real.sqrt q / Real.sqrt t := by
        rw [← Real.sqrt_mul hT.le]
        have hsq : u ^ 2 * (t + q) * (r ^ 2 * q / (t * (t + q))) =
            (u * r) ^ 2 * (q / t) := by field_simp
        rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
          Real.sqrt_div hq.le]
        ring
      have hexp : -(u ^ 2 * (t + q) + (u * (1 - u) * (t + q) + u * r)) ^ 2
            / (2 * (u ^ 2 * (t + q))) - r ^ 2 * q / (t * (t + q)) / 2
          = -(t + r) ^ 2 / (2 * t) - q / 2 := by
        field_simp
        ring
      rw [hexp, mul_assoc (u ^ 2 * (t + q)), hTQ]
      obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ t = a ^ 2 :=
        ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, (Real.sq_sqrt ht.le).symm⟩
      have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
      rw [Real.sqrt_sq ha.le]
      field_simp
      ring
