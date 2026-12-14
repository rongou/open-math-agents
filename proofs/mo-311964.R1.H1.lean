import OMAReductions.R_mo_311964_R1

/-!
# Proof of mo-311964.R1.H1

We prove rigidity of far-maximum minimizers in dimension `n = 11` (`d = 5`).
Using the explicit regular 11-star matrix parameterized by the root `T ∈ (6/5, 5/4)` of
`T^5 + 3*T^4 - 3*T^3 - 4*T^2 + T + 1 = 0`, any minimizer `A` satisfies
`det (w i) (w (i+2)) = 1` and `t i := det (w i) (w (i+1)) ≥ T` in star coordinates
`w : Fin 11 → ℝ × ℝ`. Setting `p i = -det (w i) (w (i+3))` and `u i = -det (w i) (w (i+5))`,
Plucker identities yield `p i * t (i+1) = t i * t (i+2) - 1`, `u i > 0`,
`p i * p (i+2) + u i * t (i+2) = 1`, and `u (i+3) * u (i+6) = p i + p (i+3) * p (i+8)`.
Eliminating `u` and summing logarithms over `Fin 11` via elementary `Real.log` tangent bounds
forces `∑ log (p i / p0) ≤ 0`, while `∏ p i = ∏ (t (i+2) - (t i)⁻¹) ≥ p0^11` gives the reverse
inequality with equality if and only if every `t i = T`.
-/

namespace OMA.P_mo_311964_R1_H1

open OMA.S_mo_311964

private def det2 (a b : ℝ × ℝ) : ℝ :=
  a.1 * b.2 - a.2 * b.1

private lemma det2_quad (a b c d : ℝ × ℝ) :
    det2 a c * det2 b d = det2 a b * det2 c d + det2 a d * det2 b c := by
  unfold det2; ring

private lemma det2_flip (a b : ℝ × ℝ) : det2 a b = -det2 b a := by
  unfold det2; ring

private lemma log_weighted_am_gm {α β A B : ℝ} (hα : 0 < α) (hβ : 0 < β) (h1 : α + β = 1)
    (hA : 0 < A) (hB : 0 < B) :
    α * Real.log A + β * Real.log B ≤ Real.log (α * A + β * B) := by
  set S := α * A + β * B
  have hS : 0 < S := by positivity
  have hA' := Real.log_le_sub_one_of_pos (div_pos hA hS)
  have hB' := Real.log_le_sub_one_of_pos (div_pos hB hS)
  rw [Real.log_div hA.ne' hS.ne'] at hA'
  rw [Real.log_div hB.ne' hS.ne'] at hB'
  have hmulA := mul_le_mul_of_nonneg_left hA' hα.le
  have hmulB := mul_le_mul_of_nonneg_left hB' hβ.le
  have hcomb : α * (A / S - 1) + β * (B / S - 1) = 0 := by
    have : α * (A / S) + β * (B / S) = (α * A + β * B) / S := by ring
    rw [show α * (A / S - 1) + β * (B / S - 1) = (α * (A / S) + β * (B / S)) - (α + β) by ring,
      this, h1, div_self hS.ne', sub_self]
  have hlin : α * (Real.log A - Real.log S) + β * (Real.log B - Real.log S) =
      α * Real.log A + β * Real.log B - Real.log S := by
    linear_combination -Real.log S * h1
  linarith

private lemma log_one_sub_le {c z : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hz0 : 0 < z) (hcz : c * z < 1) :
    Real.log (1 - c * z) ≤ Real.log (1 - c) - (c / (1 - c)) * Real.log z := by
  have h1c : 0 < 1 - c := by linarith
  have h1cz : 0 < 1 - c * z := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos h1cz h1c)
  rw [Real.log_div h1cz.ne' h1c.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos hz0
  have hfrac : (1 - c * z) / (1 - c) - 1 = -(c / (1 - c)) * (z - 1) := by
    field_simp [h1c.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left h2 (div_pos hc0 h1c).le
  linarith

private lemma rigidity11 (T : ℝ) (hT1 : 6 / 5 ≤ T) (hT2 : T ≤ 5 / 4)
    (root : T ^ 5 + 3 * T ^ 4 - 3 * T ^ 3 - 4 * T ^ 2 + T + 1 = 0)
    (w : Fin 11 → ℝ × ℝ) (near : ∀ i : Fin 11, det2 (w i) (w (i + 2)) = 1)
    (lower : ∀ i : Fin 11, T ≤ det2 (w i) (w (i + 1))) :
    ∀ i : Fin 11, det2 (w i) (w (i + 1)) = T := by
  have hTpos : 0 < T := by linarith
  let t (i : Fin 11) : ℝ := det2 (w i) (w (i + 1))
  let p (i : Fin 11) : ℝ := -det2 (w i) (w (i + 3))
  let q (i : Fin 11) : ℝ := -det2 (w i) (w (i + 4))
  let u (i : Fin 11) : ℝ := -det2 (w i) (w (i + 5))
  have ht_ge (i : Fin 11) : T ≤ t i := lower i
  have ht_pos (i : Fin 11) : 0 < t i := lt_of_lt_of_le hTpos (ht_ge i)
  have hP1 (i : Fin 11) : p i * t (i + 1) = t i * t (i + 2) - 1 := by
    have e := det2_quad (w i) (w (i + 1)) (w (i + 2)) (w (i + 3))
    have h1 : det2 (w i) (w (i + 2)) = 1 := near i
    have h2 : det2 (w (i + 1)) (w (i + 3)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 1)
    have h3 : det2 (w (i + 2)) (w (i + 3)) = t (i + 2) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    have h4 : det2 (w (i + 1)) (w (i + 2)) = t (i + 1) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    rw [h1, h2, h3, h4] at e
    change -det2 (w i) (w (i + 3)) * t (i + 1) = det2 (w i) (w (i + 1)) * t (i + 2) - 1
    linarith
  have hp_pos (i : Fin 11) : 0 < p i := by
    have h1 := hP1 i
    have hprod : 1 < t i * t (i + 2) := by nlinarith [ht_ge i, ht_ge (i + 2)]
    nlinarith [ht_pos (i + 1)]
  have hP2 (i : Fin 11) : q i * t (i + 2) = t (i + 3) + p i := by
    have e := det2_quad (w i) (w (i + 2)) (w (i + 3)) (w (i + 4))
    have h1 : det2 (w i) (w (i + 2)) = 1 := near i
    have h2 : det2 (w (i + 2)) (w (i + 4)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 2)
    have h3 : det2 (w (i + 3)) (w (i + 4)) = t (i + 3) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    have h4 : det2 (w (i + 2)) (w (i + 3)) = t (i + 2) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    rw [h1, h2, h3, h4] at e
    change -det2 (w i) (w (i + 4)) * t (i + 2) = t (i + 3) + -det2 (w i) (w (i + 3))
    linarith
  have hq_pos (i : Fin 11) : 0 < q i := by
    have h1 := hP2 i
    nlinarith [ht_pos (i + 2), ht_pos (i + 3), hp_pos i]
  have hP3 (i : Fin 11) : q i * t (i + 5) = u i + u (i + 6) * t (i + 4) := by
    have e := det2_quad (w i) (w (i + 4)) (w (i + 5)) (w (i + 6))
    have h1 : det2 (w (i + 4)) (w (i + 6)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 4)
    have h2 : det2 (w (i + 5)) (w (i + 6)) = t (i + 5) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    have h3 : det2 (w (i + 4)) (w (i + 5)) = t (i + 4) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    have h4 : det2 (w i) (w (i + 6)) = u (i + 6) := by
      dsimp [u]
      have hwrap : i + 6 + 5 = i := by omega
      rw [hwrap, det2_flip]
    rw [h1, h2, h3, h4] at e
    change -det2 (w i) (w (i + 4)) * t (i + 5) = -det2 (w i) (w (i + 5)) + u (i + 6) * t (i + 4)
    linarith
  have hP4 (i : Fin 11) : u (i + 3) * u (i + 6) = p i + p (i + 3) * p (i + 8) := by
    have e := det2_quad (w i) (w (i + 3)) (w (i + 6)) (w (i + 8))
    have h1 : det2 (w (i + 6)) (w (i + 8)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 6)
    have h2 : det2 (w i) (w (i + 6)) = u (i + 6) := by
      dsimp [u]
      have hwrap : i + 6 + 5 = i := by omega
      rw [hwrap, det2_flip]
    have h3 : det2 (w (i + 3)) (w (i + 8)) = -u (i + 3) := by
      dsimp [u]; simp only [add_assoc, Fin.reduceAdd]; ring
    have h4 : det2 (w i) (w (i + 8)) = p (i + 8) := by
      dsimp [p]
      have hwrap : i + 8 + 3 = i := by omega
      rw [hwrap, det2_flip]
    have h5 : det2 (w (i + 3)) (w (i + 6)) = -p (i + 3) := by
      dsimp [p]; simp only [add_assoc, Fin.reduceAdd]; ring
    rw [h1, h2, h3, h4, h5] at e
    change u (i + 3) * u (i + 6) = -det2 (w i) (w (i + 3)) + p (i + 3) * p (i + 8)
    linarith
  have hu_pos (i : Fin 11) : 0 < u i := by
    have hstep (j : Fin 11) : 0 < u j * u (j + 3) := by
      have h := hP4 (j - 3)
      have h1 : j - 3 + 3 = j := sub_add_cancel j 3
      have h2 : j - 3 + 6 = j + 3 := by
        have h6 : (6 : Fin 11) = 3 + 3 := by decide
        rw [h6, ← add_assoc, sub_add_cancel]
      rw [h1, h2] at h
      have hpos : 0 < p (j - 3) + p j * p (j - 3 + 8) := by
        have := hp_pos (j - 3); have := hp_pos j; have := hp_pos (j - 3 + 8); positivity
      linarith
    have hsame_neg (j : Fin 11) : u j < 0 → u (j + 3) < 0 := fun hj => by
      have := hstep j; nlinarith
    have hne (j : Fin 11) : u j ≠ 0 := by
      intro h0; have := hstep j; rw [h0, zero_mul] at this; linarith
    by_contra hnot
    have hneg_i : u i < 0 := lt_of_le_of_ne (le_of_not_gt hnot) (hne i)
    have hneg_iter : ∀ k : ℕ, u ((fun x : Fin 11 => x + 3)^[k] i) < 0 := by
      intro k
      induction k with
      | zero => simpa using hneg_i
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hsame_neg _ ih
    have hneg_all : ∀ j : Fin 11, u j < 0 := by
      intro j
      fin_cases i <;> fin_cases j <;>
        first
        | exact hneg_iter 0 | exact hneg_iter 1 | exact hneg_iter 2
        | exact hneg_iter 3 | exact hneg_iter 4 | exact hneg_iter 5
        | exact hneg_iter 6 | exact hneg_iter 7 | exact hneg_iter 8
        | exact hneg_iter 9 | exact hneg_iter 10
    have h3 := hP3 0
    simp only [zero_add] at h3
    have hposL : 0 < q 0 * t 5 := mul_pos (hq_pos 0) (ht_pos 5)
    have hnegR : u 0 + u 6 * t 4 < 0 := by nlinarith [ht_pos 4, hneg_all 0, hneg_all 6]
    linarith
  have hP5 (i : Fin 11) : p i * p (i + 2) + u i * t (i + 2) = 1 := by
    have e := det2_quad (w i) (w (i + 2)) (w (i + 3)) (w (i + 5))
    have h1 : det2 (w i) (w (i + 2)) = 1 := near i
    have h2 : det2 (w (i + 3)) (w (i + 5)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 3)
    have h3 : det2 (w (i + 2)) (w (i + 5)) = -p (i + 2) := by
      dsimp [p]; simp only [add_assoc, Fin.reduceAdd]; ring
    have h4 : det2 (w (i + 2)) (w (i + 3)) = t (i + 2) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    rw [h1, h2, h3, h4] at e
    change (-det2 (w i) (w (i + 3))) * p (i + 2) + (-det2 (w i) (w (i + 5))) * t (i + 2) = 1
    linarith
  have hpp_lt (i : Fin 11) : p i * p (i + 2) < 1 := by
    have := hP5 i; nlinarith [hu_pos i, ht_pos (i + 2)]
  have hu_le (i : Fin 11) : u i ≤ (1 - p i * p (i + 2)) / T := by
    rw [le_div_iff₀ hTpos]
    have h1 := hP5 i
    have h2 := mul_le_mul_of_nonneg_left (ht_ge (i + 2)) (hu_pos i).le
    linarith
  have hmain_ineq (i : Fin 11) :
      T ^ 2 * (p i + p (i + 3) * p (i + 8)) ≤
        (1 - p (i + 3) * p (i + 5)) * (1 - p (i + 6) * p (i + 8)) := by
    have h3 := hu_le (i + 3)
    have h6 := hu_le (i + 6)
    have h3' : u (i + 3) * T ≤ 1 - p (i + 3) * p (i + 5) := by
      have := (le_div_iff₀ hTpos).mp h3
      simpa only [add_assoc, Fin.reduceAdd] using this
    have h6' : u (i + 6) * T ≤ 1 - p (i + 6) * p (i + 8) := by
      have := (le_div_iff₀ hTpos).mp h6
      simpa only [add_assoc, Fin.reduceAdd] using this
    have hpp3 : p (i + 3) * p (i + 5) < 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using hpp_lt (i + 3)
    have hmul := mul_le_mul h3' h6' (mul_pos (hu_pos (i + 6)) hTpos).le (by linarith)
    have heq := hP4 i
    nlinarith
  set p0 : ℝ := (T ^ 2 - 1) / T
  have hp0_pos : 0 < p0 := by
    dsimp [p0]; apply div_pos (by nlinarith) hTpos
  have hp0_lt1 : p0 < 1 := by
    dsimp [p0]; rw [div_lt_one hTpos]; nlinarith
  have hp0_sq_lt1 : p0 ^ 2 < 1 := by nlinarith
  have hp0_id : T ^ 2 * (p0 + p0 ^ 2) = (1 - p0 ^ 2) ^ 2 := by
    dsimp [p0]
    field_simp [hTpos.ne']
    linear_combination (T ^ 2 + T - 1) * root
  let y (i : Fin 11) : ℝ := p i / p0
  have hy_pos (i : Fin 11) : 0 < y i := div_pos (hp_pos i) hp0_pos
  have hp_eq (i : Fin 11) : p i = p0 * y i := by
    dsimp [y]; field_simp [hp0_pos.ne']
  -- Lower bound: ∑ log (y i) ≥ 0, with equality iff ∀ i, t i = T
  have hlog_y_lower (i : Fin 11) :
      Real.log (t i) + Real.log p0 ≤ Real.log (p i) + Real.log (t (i + 1)) := by
    have hEq : p i * t (i + 1) = t i * (t (i + 2) - (t i)⁻¹) := by
      rw [hP1 i]; field_simp [(ht_pos i).ne']
    have hsub : p0 ≤ t (i + 2) - (t i)⁻¹ := by
      have hinv : (t i)⁻¹ ≤ T⁻¹ := (inv_le_inv₀ (ht_pos i) hTpos).mpr (ht_ge i)
      have hp0_alt : p0 = T - T⁻¹ := by dsimp [p0]; field_simp [hTpos.ne']
      linarith [ht_ge (i + 2)]
    have hmul : t i * p0 ≤ p i * t (i + 1) := by
      rw [hEq]; exact mul_le_mul_of_nonneg_left hsub (ht_pos i).le
    have hlog := Real.log_le_log (mul_pos (ht_pos i) hp0_pos) hmul
    rw [Real.log_mul (ht_pos i).ne' hp0_pos.ne', Real.log_mul (hp_pos i).ne' (ht_pos (i + 1)).ne'] at hlog
    linarith
  have hsum_shift (f : Fin 11 → ℝ) (k : Fin 11) : ∑ i : Fin 11, f (i + k) = ∑ i : Fin 11, f i := by
    exact Fintype.sum_equiv (Equiv.addRight k) _ _ fun _ => rfl
  have hsum_log_y_nonneg : 0 ≤ ∑ i : Fin 11, Real.log (y i) := by
    have h1 : ∑ i : Fin 11, (Real.log (t i) + Real.log p0) ≤
        ∑ i : Fin 11, (Real.log (p i) + Real.log (t (i + 1))) :=
      Finset.sum_le_sum fun i _ => hlog_y_lower i
    simp only [Finset.sum_add_distrib] at h1
    rw [hsum_shift (fun i => Real.log (t i)) 1] at h1
    have hy_sum : ∑ i : Fin 11, Real.log (y i) =
        ∑ i : Fin 11, Real.log (p i) - ∑ _i : Fin 11, Real.log p0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [y]; exact Real.log_div (hp_pos i).ne' hp0_pos.ne'
    linarith
  -- Upper bound on ∑ log (y i) via log of hmain_ineq
  set α : ℝ := 1 / (1 + p0)
  set β : ℝ := p0 / (1 + p0)
  have hα : 0 < α := div_pos one_pos (by linarith)
  have hβ : 0 < β := div_pos hp0_pos (by linarith)
  have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [show (1 + p0 : ℝ) ≠ 0 by linarith]
  have hpointwise (i : Fin 11) :
      Real.log (T ^ 2 * (p0 + p0 ^ 2)) + α * Real.log (y i) +
        β * (Real.log (y (i + 3)) + Real.log (y (i + 8))) ≤
      2 * Real.log (1 - p0 ^ 2) -
        (p0 ^ 2 / (1 - p0 ^ 2)) *
          (Real.log (y (i + 3)) + Real.log (y (i + 5)) +
           Real.log (y (i + 6)) + Real.log (y (i + 8))) := by
    have hLpos : 0 < T ^ 2 * (p i + p (i + 3) * p (i + 8)) := by
      have := hp_pos i; have := hp_pos (i + 3); have := hp_pos (i + 8); positivity
    have hR1 : 0 < 1 - p (i + 3) * p (i + 5) := by
      have := hpp_lt (i + 3); simpa only [add_assoc, Fin.reduceAdd] using sub_pos.mpr this
    have hR2 : 0 < 1 - p (i + 6) * p (i + 8) := by
      have := hpp_lt (i + 6); simpa only [add_assoc, Fin.reduceAdd] using sub_pos.mpr this
    have hlog_main := Real.log_le_log hLpos (hmain_ineq i)
    rw [Real.log_mul hR1.ne' hR2.ne'] at hlog_main
    have hLHS_eq : T ^ 2 * (p i + p (i + 3) * p (i + 8)) =
        (T ^ 2 * (p0 + p0 ^ 2)) * (α * y i + β * (y (i + 3) * y (i + 8))) := by
      rw [hp_eq i, hp_eq (i + 3), hp_eq (i + 8)]
      dsimp [α, β]
      field_simp [show (1 + p0 : ℝ) ≠ 0 by linarith]
    rw [hLHS_eq, Real.log_mul (by positivity) (by
      have := hy_pos i; have := hy_pos (i + 3); have := hy_pos (i + 8); positivity)] at hlog_main
    have hamgm := log_weighted_am_gm hα hβ hαβ (hy_pos i) (mul_pos (hy_pos (i + 3)) (hy_pos (i + 8)))
    rw [Real.log_mul (hy_pos (i + 3)).ne' (hy_pos (i + 8)).ne'] at hamgm
    have hR1_eq : 1 - p (i + 3) * p (i + 5) = 1 - p0 ^ 2 * (y (i + 3) * y (i + 5)) := by
      rw [hp_eq (i + 3), hp_eq (i + 5)]; ring
    have hR2_eq : 1 - p (i + 6) * p (i + 8) = 1 - p0 ^ 2 * (y (i + 6) * y (i + 8)) := by
      rw [hp_eq (i + 6), hp_eq (i + 8)]; ring
    have hR1_le := log_one_sub_le (sq_pos_of_pos hp0_pos) hp0_sq_lt1
      (mul_pos (hy_pos (i + 3)) (hy_pos (i + 5))) (by linarith [hR1_eq])
    have hR2_le := log_one_sub_le (sq_pos_of_pos hp0_pos) hp0_sq_lt1
      (mul_pos (hy_pos (i + 6)) (hy_pos (i + 8))) (by linarith [hR2_eq])
    rw [← hR1_eq, Real.log_mul (hy_pos (i + 3)).ne' (hy_pos (i + 5)).ne'] at hR1_le
    rw [← hR2_eq, Real.log_mul (hy_pos (i + 6)).ne' (hy_pos (i + 8)).ne'] at hR2_le
    linarith
  have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpointwise i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_pt
  rw [hsum_shift (fun i => Real.log (y i)) 3, hsum_shift (fun i => Real.log (y i)) 8,
    hsum_shift (fun i => Real.log (y i)) 5, hsum_shift (fun i => Real.log (y i)) 6] at hsum_pt
  have hconst_eq : Real.log (T ^ 2 * (p0 + p0 ^ 2)) = 2 * Real.log (1 - p0 ^ 2) := by
    rw [hp0_id, Real.log_pow]; push_cast; ring
  rw [hconst_eq] at hsum_pt
  have hcoeff_pos : 0 < α + 2 * β + 4 * (p0 ^ 2 / (1 - p0 ^ 2)) := by
    have h1p : 0 < 1 - p0 ^ 2 := by linarith
    have hsq : 0 < p0 ^ 2 := sq_pos_of_pos hp0_pos
    positivity
  have hsum_zero : ∑ i : Fin 11, Real.log (y i) = 0 := by nlinarith
  -- Equality in every term of hlog_y_lower forces t i = T
  have heq_all : ∀ i : Fin 11, Real.log (t i) + Real.log p0 = Real.log (p i) + Real.log (t (i + 1)) := by
    have hsum_eq : ∑ i : Fin 11, (Real.log (p i) + Real.log (t (i + 1)) - (Real.log (t i) + Real.log p0)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsum_shift (fun i => Real.log (t i)) 1]
      have hy_sum : ∑ i : Fin 11, Real.log (y i) =
          ∑ i : Fin 11, Real.log (p i) - ∑ _i : Fin 11, Real.log p0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [y]; exact Real.log_div (hp_pos i).ne' hp0_pos.ne'
      linarith
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hlog_y_lower j))).mp
      hsum_eq i (Finset.mem_univ i)
    linarith
  intro i
  have heqi := heq_all i
  have hmul_eq : t i * p0 = p i * t (i + 1) := by
    apply Real.log_injOn_pos (mul_pos (ht_pos i) hp0_pos) (mul_pos (hp_pos i) (ht_pos (i + 1)))
    rw [Real.log_mul (ht_pos i).ne' hp0_pos.ne', Real.log_mul (hp_pos i).ne' (ht_pos (i + 1)).ne']
    linarith
  have hEq : p i * t (i + 1) = t i * (t (i + 2) - (t i)⁻¹) := by
    rw [hP1 i]; field_simp [(ht_pos i).ne']
  rw [hEq] at hmul_eq
  have hsub_eq : p0 = t (i + 2) - (t i)⁻¹ := mul_left_cancel₀ (ht_pos i).ne' hmul_eq
  have hinv : (t i)⁻¹ ≤ T⁻¹ := (inv_le_inv₀ (ht_pos i) hTpos).mpr (ht_ge i)
  have hp0_alt : p0 = T - T⁻¹ := by dsimp [p0]; field_simp [hTpos.ne']
  have hinv_eq : (t i)⁻¹ = T⁻¹ := by linarith [ht_ge (i + 2)]
  exact inv_injective hinv_eq

private lemma chord_cases {n k : ℕ} (hk : 0 < k) (hkn : k < n) {p : Fin n × Fin n}
    (hp : p ∈ chordPairs n k) :
    p.1.val < p.2.val ∧ (p.2.val = p.1.val + k ∨ p.2.val + k = p.1.val + n) := by
  obtain ⟨lt, pm⟩ := (Finset.mem_filter.mp hp).2
  have lt' : p.1.val < p.2.val := lt
  have dx := Int.emod_eq_of_lt (show (0 : ℤ) ≤ (p.2.val : ℤ) - p.1.val by omega)
    (show (p.2.val : ℤ) - p.1.val < (n : ℤ) by omega)
  have pos := Int.emod_eq_of_lt (show (0 : ℤ) ≤ k by omega) (show (k : ℤ) < n by omega)
  have neg : (-(k : ℤ)) % n = (n : ℤ) - k := by
    have z := Int.add_emod_right (-(k : ℤ)) (n : ℤ)
    rw [← z, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  refine ⟨lt', ?_⟩
  rcases pm with h | h <;> unfold Int.ModEq at h
  · rw [dx, pos] at h; omega
  · rw [dx, neg] at h; omega

private lemma near_list11 :
    chordPairs 11 1 = {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (0, 10)} := by
  ext ⟨a, b⟩
  constructor
  · intro hp
    have ⟨hlt, hcase⟩ := chord_cases (by omega) (by omega) hp
    fin_cases a <;> fin_cases b <;> simp_all
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide

private lemma far_list11 :
    chordPairs 11 5 = {(0, 5), (5, 10), (4, 10), (4, 9), (3, 9), (3, 8), (2, 8), (2, 7), (1, 7), (1, 6), (0, 6)} := by
  ext ⟨a, b⟩
  constructor
  · intro hp
    have ⟨hlt, hcase⟩ := chord_cases (by omega) (by omega) hp
    fin_cases a <;> fin_cases b <;> simp_all
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide

private def regular11 (t : ℝ) : Matrix (Fin 2) (Fin 11) ℝ :=
  ![![1, -t^4 - 2*t^3 + 6*t^2 + t - 4, 3*t^4 + 7*t^3 - 14*t^2 - 4*t + 6,
      -3*t^4 - 8*t^3 + 11*t^2 + 6*t - 4, t^4 + 3*t^3 - 3*t^2 - 4*t + 1, 0,
      -t^4 - 3*t^3 + 3*t^2 + 4*t - 1, 3*t^4 + 8*t^3 - 11*t^2 - 6*t + 4,
      -3*t^4 - 7*t^3 + 14*t^2 + 4*t - 6, t^4 + 2*t^3 - 6*t^2 - t + 4, -1],
    ![0, 1, -t^4 - 2*t^3 + 6*t^2 + t - 3, 2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3,
      -t^4 - 3*t^3 + 3*t^2 + 3*t - 1, -t, -t, -t^4 - 3*t^3 + 3*t^2 + 3*t - 1,
      2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3, -t^4 - 2*t^3 + 6*t^2 + t - 3, 1]]

private lemma regular11_near (t : ℝ) (root : t^5 + 3*t^4 - 3*t^3 - 4*t^2 + t + 1 = 0) :
    nearNormalized (regular11 t) := by
  intro ij h
  rw [near_list11] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (1) * (1) - (-t^4 - 2*t^3 + 6*t^2 + t - 4) * (0) = 1; ring
  · change (-t^4 - 2*t^3 + 6*t^2 + t - 4) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) -
      (3*t^4 + 7*t^3 - 14*t^2 - 4*t + 6) * (1) = 1
    linear_combination (t^3 + t^2 - 8*t + 5) * root
  · change (3*t^4 + 7*t^3 - 14*t^2 - 4*t + 6) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) -
      (-3*t^4 - 8*t^3 + 11*t^2 + 6*t - 4) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) = 1
    linear_combination (3*t^3 + 6*t^2 - 13*t + 5) * root
  · change (-3*t^4 - 8*t^3 + 11*t^2 + 6*t - 4) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) -
      (t^4 + 3*t^3 - 3*t^2 - 4*t + 1) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) = 1
    linear_combination (t^3 + 3*t^2 - 3*t) * root
  · change (t^4 + 3*t^3 - 3*t^2 - 4*t + 1) * (-t) - (0) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) = 1
    linear_combination (-1) * root
  · change (0) * (-t) - (-t^4 - 3*t^3 + 3*t^2 + 4*t - 1) * (-t) = 1
    linear_combination (-1) * root
  · change (-t^4 - 3*t^3 + 3*t^2 + 4*t - 1) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) -
      (3*t^4 + 8*t^3 - 11*t^2 - 6*t + 4) * (-t) = 1
    linear_combination (t^3 + 3*t^2 - 3*t) * root
  · change (3*t^4 + 8*t^3 - 11*t^2 - 6*t + 4) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) -
      (-3*t^4 - 7*t^3 + 14*t^2 + 4*t - 6) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) = 1
    linear_combination (3*t^3 + 6*t^2 - 13*t + 5) * root
  · change (-3*t^4 - 7*t^3 + 14*t^2 + 4*t - 6) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) -
      (t^4 + 2*t^3 - 6*t^2 - t + 4) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) = 1
    linear_combination (t^3 + t^2 - 8*t + 5) * root
  · change (t^4 + 2*t^3 - 6*t^2 - t + 4) * (1) - (-1) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) = 1; ring
  · change (1) * (1) - (-1) * (0) = 1; ring

private lemma regular11_far (t : ℝ) (root : t^5 + 3*t^4 - 3*t^3 - 4*t^2 + t + 1 = 0)
    (ij : Fin 11 × Fin 11) (h : ij ∈ chordPairs 11 5) :
    pluckerCoordinate (regular11 t) ij = -t := by
  rw [far_list11] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (1) * (-t) - (0) * (0) = -t; ring
  · change (0) * (1) - (-1) * (-t) = -t; ring
  · change (t^4 + 3*t^3 - 3*t^2 - 4*t + 1) * (1) - (-1) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) = -t; ring
  · change (t^4 + 3*t^3 - 3*t^2 - 4*t + 1) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) -
      (t^4 + 2*t^3 - 6*t^2 - t + 4) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) = -t
    linear_combination (1) * root
  · change (-3*t^4 - 8*t^3 + 11*t^2 + 6*t - 4) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) -
      (t^4 + 2*t^3 - 6*t^2 - t + 4) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) = -t
    linear_combination (t^3 + 2*t^2 - 6*t) * root
  · change (-3*t^4 - 8*t^3 + 11*t^2 + 6*t - 4) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) -
      (-3*t^4 - 7*t^3 + 14*t^2 + 4*t - 6) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) = -t
    linear_combination (-2*t^2 - 5*t + 6) * root
  · change (3*t^4 + 7*t^3 - 14*t^2 - 4*t + 6) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) -
      (-3*t^4 - 7*t^3 + 14*t^2 + 4*t - 6) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) = -t
    linear_combination (3*t^3 + 7*t^2 - 11*t) * root
  · change (3*t^4 + 7*t^3 - 14*t^2 - 4*t + 6) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) -
      (3*t^4 + 8*t^3 - 11*t^2 - 6*t + 4) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) = -t
    linear_combination (-2*t^2 - 5*t + 6) * root
  · change (-t^4 - 2*t^3 + 6*t^2 + t - 4) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) -
      (3*t^4 + 8*t^3 - 11*t^2 - 6*t + 4) * (1) = -t
    linear_combination (t^3 + 2*t^2 - 6*t) * root
  · change (-t^4 - 2*t^3 + 6*t^2 + t - 4) * (-t) - (-t^4 - 3*t^3 + 3*t^2 + 4*t - 1) * (1) = -t
    linear_combination (1) * root
  · change (1) * (-t) - (-t^4 - 3*t^3 + 3*t^2 + 4*t - 1) * (0) = -t; ring

private def col11 (A : Matrix (Fin 2) (Fin 11) ℝ) (j : Fin 11) : ℝ × ℝ := (A 0 j, A 1 j)

private def star11 (A : Matrix (Fin 2) (Fin 11) ℝ) : Fin 11 → ℝ × ℝ :=
  ![col11 A 0, -col11 A 5, col11 A 10, col11 A 4, -col11 A 9, -col11 A 3,
    col11 A 8, col11 A 2, -col11 A 7, -col11 A 1, col11 A 6]

private def opposite11 : Fin 11 → Fin 11 × Fin 11 :=
  ![(0, 5), (5, 10), (4, 10), (4, 9), (3, 9), (3, 8), (2, 8), (2, 7), (1, 7), (1, 6), (0, 6)]

private lemma star11_near (A : Matrix (Fin 2) (Fin 11) ℝ) (ha : nearNormalized A) :
    ∀ i : Fin 11, det2 (star11 A i) (star11 A (i + 2)) = 1 := by
  intro i
  fin_cases i
  · have e := ha (0, 10) (by rw [near_list11]; simp)
    change (A 0 0) * (A 1 10) - (A 1 0) * (A 0 10) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (4, 5) (by rw [near_list11]; simp)
    change -(A 0 5) * (A 1 4) - -(A 1 5) * (A 0 4) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (9, 10) (by rw [near_list11]; simp)
    change (A 0 10) * -(A 1 9) - (A 1 10) * -(A 0 9) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (3, 4) (by rw [near_list11]; simp)
    change (A 0 4) * -(A 1 3) - (A 1 4) * -(A 0 3) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (8, 9) (by rw [near_list11]; simp)
    change -(A 0 9) * (A 1 8) - -(A 1 9) * (A 0 8) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (2, 3) (by rw [near_list11]; simp)
    change -(A 0 3) * (A 1 2) - -(A 1 3) * (A 0 2) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (7, 8) (by rw [near_list11]; simp)
    change (A 0 8) * -(A 1 7) - (A 1 8) * -(A 0 7) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (1, 2) (by rw [near_list11]; simp)
    change (A 0 2) * -(A 1 1) - (A 1 2) * -(A 0 1) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (6, 7) (by rw [near_list11]; simp)
    change -(A 0 7) * (A 1 6) - -(A 1 7) * (A 0 6) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (0, 1) (by rw [near_list11]; simp)
    change -(A 0 1) * (A 1 0) - -(A 1 1) * (A 0 0) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (5, 6) (by rw [near_list11]; simp)
    change (A 0 6) * -(A 1 5) - (A 1 6) * -(A 0 5) = 1
    dsimp [pluckerCoordinate] at e; linarith

private lemma star11_far (A : Matrix (Fin 2) (Fin 11) ℝ) (i : Fin 11) :
    det2 (star11 A i) (star11 A (i + 1)) = -pluckerCoordinate A (opposite11 i) := by
  fin_cases i
  · change (A 0 0) * -(A 1 5) - (A 1 0) * -(A 0 5) = -(A 0 0 * A 1 5 - A 0 5 * A 1 0); ring
  · change -(A 0 5) * (A 1 10) - -(A 1 5) * (A 0 10) = -(A 0 5 * A 1 10 - A 0 10 * A 1 5); ring
  · change (A 0 10) * (A 1 4) - (A 1 10) * (A 0 4) = -(A 0 4 * A 1 10 - A 0 10 * A 1 4); ring
  · change (A 0 4) * -(A 1 9) - (A 1 4) * -(A 0 9) = -(A 0 4 * A 1 9 - A 0 9 * A 1 4); ring
  · change -(A 0 9) * -(A 1 3) - -(A 1 9) * -(A 0 3) = -(A 0 3 * A 1 9 - A 0 9 * A 1 3); ring
  · change -(A 0 3) * (A 1 8) - -(A 1 3) * (A 0 8) = -(A 0 3 * A 1 8 - A 0 8 * A 1 3); ring
  · change (A 0 8) * (A 1 2) - (A 1 8) * (A 0 2) = -(A 0 2 * A 1 8 - A 0 8 * A 1 2); ring
  · change (A 0 2) * -(A 1 7) - (A 1 2) * -(A 0 7) = -(A 0 2 * A 1 7 - A 0 7 * A 1 2); ring
  · change -(A 0 7) * -(A 1 1) - -(A 1 7) * -(A 0 1) = -(A 0 1 * A 1 7 - A 0 7 * A 1 1); ring
  · change -(A 0 1) * (A 1 6) - -(A 1 1) * (A 0 6) = -(A 0 1 * A 1 6 - A 0 6 * A 1 1); ring
  · change (A 0 6) * (A 1 0) - (A 1 6) * (A 0 0) = -(A 0 0 * A 1 6 - A 0 6 * A 1 0); ring

private lemma far11_mem (i : Fin 11) : opposite11 i ∈ chordPairs 11 5 := by
  rw [far_list11]; fin_cases i <;> simp [opposite11]

private lemma far11_covers (p : Fin 11 × Fin 11) (hp : p ∈ chordPairs 11 5) :
    ∃ i : Fin 11, opposite11 i = p := by
  rw [far_list11] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨10, rfl⟩

end OMA.P_mo_311964_R1_H1

theorem OMA.solution : OMA.R_mo_311964_R1.H1 := by
  open OMA.S_mo_311964 OMA.P_mo_311964_R1_H1 in
  intro A ha
  let f : ℝ → ℝ := fun t => t ^ 5 + 3 * t ^ 4 - 3 * t ^ 3 - 4 * t ^ 2 + t + 1
  obtain ⟨T, hT, root⟩ := intermediate_value_Icc (show (6 / 5 : ℝ) ≤ 5 / 4 by norm_num)
    (f := f) (by dsimp [f]; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (f (6 / 5)) (f (5 / 4)) by norm_num [f])
  change T ^ 5 + 3 * T ^ 4 - 3 * T ^ 3 - 4 * T ^ 2 + T + 1 = 0 at root
  obtain ⟨hn, e, he, hmin⟩ := ha
  have reg : IsGreatest (farValues 5 (regular11 T)) (-T) := by
    constructor
    · exact ⟨opposite11 0, far11_mem 0, regular11_far T root _ (far11_mem 0)⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (regular11_far T root p hp).le
  have best := hmin (regular11 T) (regular11_near T root) (-T) reg
  have lower (i : Fin 11) : T ≤ det2 (star11 A i) (star11 A (i + 1)) := by
    rw [star11_far]
    have le := he.2 (show pluckerCoordinate A (opposite11 i) ∈ farValues 5 A from
      ⟨opposite11 i, far11_mem i, rfl⟩)
    linarith
  have same := rigidity11 T hT.1 hT.2 root (star11 A) (star11_near A hn) lower
  refine ⟨-T, ?_⟩
  intro ij mem
  obtain ⟨i, rfl⟩ := far11_covers ij mem
  linarith [same i, star11_far A i]
