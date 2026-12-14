import OMAStatements.S_mo_424258
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace OMAW4F424258

open OMA.S_mo_424258

lemma deriv_of_solves (F : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (hs : solves F y) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivWithinAt y (F t (y t)) (Set.Icc 0 1) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδ'⟩ := hs t ht.1 ht.2 c hc
  have h1 : ∀ᶠ u in nhdsWithin t (Set.Icc 0 1), u ∈ Set.Icc (0:ℝ) 1 := self_mem_nhdsWithin
  have h2' : ∀ᶠ u in nhds t, |u - t| < δ := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
    rwa [Metric.mem_ball, Real.dist_eq] at hu
  have h2 : ∀ᶠ u in nhdsWithin t (Set.Icc 0 1), |u - t| < δ := nhdsWithin_le_nhds h2'
  filter_upwards [h1, h2] with u hu hut
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  exact hδ' u hu.1 hu.2 hut

lemma lip (F : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (B : ℝ) (hs : solves F y)
    (hB : ∀ t, 0 ≤ t → t ≤ 1 → |F t (y t)| ≤ B) (s s' : ℝ) (hs1 : s ∈ Set.Icc (0:ℝ) 1)
    (hs2 : s' ∈ Set.Icc (0:ℝ) 1) : |y s - y s'| ≤ B * |s - s'| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := y)
    (f' := fun t => F t (y t)) (s := Set.Icc 0 1)
    (fun t ht => deriv_of_solves F y hs t ht)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hB t ht.1 ht.2) (convex_Icc 0 1) hs2 hs1
  simpa [Real.norm_eq_abs] using this

lemma lte (F : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (L B : ℝ) (hs : solves F y)
    (hB : ∀ t, 0 ≤ t → t ≤ 1 → |F t (y t)| ≤ B)
    (hLip : ∀ t u x v : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
      |F t x - F u v| ≤ L * (|t-u| + |x-v|)) (hL : 0 ≤ L)
    (s0 s1 : ℝ) (h0 : 0 ≤ s0) (h01 : s0 ≤ s1) (h1 : s1 ≤ 1) :
    |y s1 - y s0 - (s1 - s0) * F s0 (y s0)| ≤ L * (1 + B) * (s1 - s0) ^ 2 := by
  have hsub : Set.Icc s0 s1 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc h0 h1
  have hder : ∀ s ∈ Set.Icc s0 s1, HasDerivWithinAt (fun s => y s - s * F s0 (y s0))
      (F s (y s) - F s0 (y s0)) (Set.Icc s0 s1) s := by
    intro s hs'
    have h1' := (deriv_of_solves F y hs s (hsub hs')).mono hsub
    have h2 := (hasDerivWithinAt_id s (Set.Icc s0 s1)).mul_const (F s0 (y s0))
    have h3 := h1'.sub h2
    rw [one_mul] at h3
    exact h3
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 le_rfl zero_le_one)
  have hbound : ∀ s ∈ Set.Icc s0 s1, ‖F s (y s) - F s0 (y s0)‖ ≤ L * (1 + B) * (s1 - s0) := by
    intro s hs'
    rw [Real.norm_eq_abs]
    have hsI := hsub hs'
    have hs0I : s0 ∈ Set.Icc (0:ℝ) 1 := ⟨h0, h01.trans h1⟩
    have e1 := hLip s s0 (y s) (y s0) hsI.1 hsI.2 h0 (h01.trans h1)
    have e2 := lip F y B hs hB s s0 hsI hs0I
    have e3 : |s - s0| ≤ s1 - s0 := by
      rw [abs_of_nonneg (by linarith [hs'.1])]
      linarith [hs'.2]
    have e4 : |y s - y s0| ≤ B * (s1 - s0) := e2.trans (mul_le_mul_of_nonneg_left e3 hB0)
    calc |F s (y s) - F s0 (y s0)| ≤ L * (|s - s0| + |y s - y s0|) := e1
      _ ≤ L * ((s1 - s0) + B * (s1 - s0)) := by
          apply mul_le_mul_of_nonneg_left _ hL
          linarith
      _ = L * (1 + B) * (s1 - s0) := by ring
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc s0 s1)
    (Set.left_mem_Icc.2 h01) (Set.right_mem_Icc.2 h01)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h01)] at this
  calc |y s1 - y s0 - (s1 - s0) * F s0 (y s0)|
      = |(y s1 - s1 * F s0 (y s0)) - (y s0 - s0 * F s0 (y s0))| := by congr 1; ring
    _ ≤ L * (1 + B) * (s1 - s0) * (s1 - s0) := this
    _ = L * (1 + B) * (s1 - s0) ^ 2 := by ring

end OMAW4F424258

theorem OMA.solution : type_of% @OMA.S_mo_424258.main := by
  intro F y L B hs hB hLip n h z f hh hn hz hf
  have hr0 : (0:ℝ) < (h:ℝ) := by exact_mod_cast hh
  have hnr : (n : ℝ) * (h:ℝ) = 1 := by exact_mod_cast hn
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have hB0 : (0:ℝ) ≤ B := Nat.cast_nonneg B
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (L:ℝ) * (1 + B) + 1 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hrec : ∀ i : ℕ, ((OMA.S_mo_424258.euler h z f (i+1) : ℚ) : ℝ) =
      (OMA.S_mo_424258.euler h z f i : ℝ) +
        (h:ℝ) * (f (i * h) (OMA.S_mo_424258.euler h z f i) : ℝ) := by
    intro i
    simp only [OMA.S_mo_424258.euler]
    push_cast
    ring
  have hstep : ∀ i : ℕ, i < n →
      |y (((i+1 : ℕ) : ℝ) * (h:ℝ)) - (OMA.S_mo_424258.euler h z f (i+1) : ℝ)| ≤
        (1 + (h:ℝ) * L) * |y ((i : ℝ) * (h:ℝ)) - (OMA.S_mo_424258.euler h z f i : ℝ)| +
          K * (h:ℝ) ^ 2 := by
    intro i hi
    have hti0 : 0 ≤ (i:ℝ) * (h:ℝ) := by positivity
    have hti1 : (i:ℝ) * (h:ℝ) + (h:ℝ) ≤ 1 := by
      have : ((i:ℝ) + 1) ≤ n := by exact_mod_cast hi
      nlinarith
    have hq0 : (0:ℚ) ≤ (i:ℚ) * h := by positivity
    have hq1 : (i:ℚ) * h ≤ 1 := by
      have : ((i:ℚ) + 1) ≤ n := by exact_mod_cast hi
      nlinarith
    have e3 := hf ((i:ℚ) * h) (OMA.S_mo_424258.euler h z f i) hq0 hq1
    have hcast : (((i:ℚ) * h : ℚ) : ℝ) = (i:ℝ) * (h:ℝ) := by push_cast; rfl
    rw [hcast] at e3
    rw [hrec i]
    have hti' : ((i + 1 : ℕ) : ℝ) * (h:ℝ) = (i:ℝ) * (h:ℝ) + (h:ℝ) := by push_cast; ring
    rw [hti']
    generalize (OMA.S_mo_424258.euler h z f i : ℝ) = w at e3 ⊢
    generalize ((f ((i:ℚ) * h) (OMA.S_mo_424258.euler h z f i) : ℚ) : ℝ) = fv at e3 ⊢
    generalize (i:ℝ) * (h:ℝ) = ti at hti0 hti1 e3 ⊢
    generalize (h:ℝ) = hr at hr0 hti1 e3 hK ⊢
    have e1 := OMAW4F424258.lte F y L B hs hB hLip hL0 ti (ti + hr) hti0 (by linarith) hti1
    rw [add_sub_cancel_left] at e1
    have e2 := hLip ti ti (y ti) w hti0 (by linarith) hti0 (by linarith)
    rw [sub_self, abs_zero, zero_add] at e2
    have key : y (ti + hr) - (w + hr * fv) = (y (ti + hr) - y ti - hr * F ti (y ti)) + (y ti - w) +
        hr * (F ti (y ti) - F ti w) + hr * (F ti w - fv) := by ring
    rw [key]
    have a1 := abs_add_le (y (ti + hr) - y ti - hr * F ti (y ti) + (y ti - w) +
      hr * (F ti (y ti) - F ti w)) (hr * (F ti w - fv))
    have a2 := abs_add_le (y (ti + hr) - y ti - hr * F ti (y ti) + (y ti - w))
      (hr * (F ti (y ti) - F ti w))
    have a3 := abs_add_le (y (ti + hr) - y ti - hr * F ti (y ti)) (y ti - w)
    rw [abs_mul, abs_of_pos hr0] at a1 a2
    have m1 : hr * |F ti (y ti) - F ti w| ≤ hr * (L * |y ti - w|) :=
      mul_le_mul_of_nonneg_left e2 hr0.le
    have m2 : hr * |F ti w - fv| ≤ hr * hr := mul_le_mul_of_nonneg_left e3 hr0.le
    rw [hK]
    nlinarith
  have hind : ∀ i : ℕ, i ≤ n →
      |y ((i : ℝ) * (h:ℝ)) - (OMA.S_mo_424258.euler h z f i : ℝ)| ≤
        (1 + (h:ℝ) * L) ^ i * ((h:ℝ) + i * K * (h:ℝ) ^ 2) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, add_zero]
      exact hz
    | succ i ih =>
      intro hi
      have hi' : i < n := hi
      have h1 := hstep i hi'
      have h2 := ih (le_of_lt hi')
      have hq : 0 ≤ 1 + (h:ℝ) * L := by positivity
      have hP : 1 ≤ (1 + (h:ℝ) * L) ^ i * (1 + (h:ℝ) * L) := by
        rw [← pow_succ]
        exact one_le_pow₀ (by nlinarith)
      have hK2 : 0 ≤ K * (h:ℝ) ^ 2 := by positivity
      calc _ ≤ (1 + (h:ℝ) * L) * |y ((i : ℝ) * (h:ℝ)) - (OMA.S_mo_424258.euler h z f i : ℝ)| +
            K * (h:ℝ) ^ 2 := h1
        _ ≤ (1 + (h:ℝ) * L) * ((1 + (h:ℝ) * L) ^ i * ((h:ℝ) + i * K * (h:ℝ) ^ 2)) +
            K * (h:ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left h2 hq
          linarith
        _ ≤ (1 + (h:ℝ) * L) ^ (i + 1) * ((h:ℝ) + ((i + 1 : ℕ) : ℝ) * K * (h:ℝ) ^ 2) := by
          rw [pow_succ (1 + (h:ℝ) * L) i]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hP hK2]
  intro i hi
  have hb := hind i hi
  have hq1 : 1 ≤ 1 + (h:ℝ) * L := by nlinarith
  have hpow : (1 + (h:ℝ) * L) ^ i ≤ (1 + (h:ℝ) * L) ^ n := pow_le_pow_right₀ hq1 hi
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hX : (h:ℝ) + i * K * (h:ℝ) ^ 2 ≤ (1 + K) * (h:ℝ) := by
    have h1 : (i:ℝ) * (h:ℝ) ≤ 1 := by nlinarith
    have h2 : (i:ℝ) * K * (h:ℝ) ^ 2 = K * (h:ℝ) * ((i:ℝ) * (h:ℝ)) := by ring
    have h3 : K * (h:ℝ) * ((i:ℝ) * (h:ℝ)) ≤ K * (h:ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hexp : (1 + (h:ℝ) * L) ^ n ≤ Real.exp L := by
    have := Real.add_one_le_exp ((h:ℝ) * L)
    calc (1 + (h:ℝ) * L) ^ n ≤ (Real.exp ((h:ℝ) * L)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = Real.exp (n * ((h:ℝ) * L)) := by rw [Real.exp_nat_mul]
      _ = Real.exp L := by congr 1; rw [← mul_assoc, hnr, one_mul]
  have hexp2 : Real.exp L ≤ (2:ℝ) ^ (2 * (L + 1)) := by
    have h1 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
    calc Real.exp L = Real.exp 1 ^ L := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 4 ^ L := pow_le_pow_left₀ (Real.exp_pos 1).le h1 L
      _ ≤ 4 ^ (L + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ L)
      _ = (2:ℝ) ^ (2 * (L + 1)) := by rw [pow_mul]; norm_num
  have hK' : 1 + K ≤ (L:ℝ) * (B + 2) + 2 := by rw [hK]; nlinarith
  have hpos1 : 0 ≤ (h:ℝ) + i * K * (h:ℝ) ^ 2 := by positivity
  calc _ ≤ (1 + (h:ℝ) * L) ^ i * ((h:ℝ) + i * K * (h:ℝ) ^ 2) := hb
    _ ≤ (1 + (h:ℝ) * L) ^ n * ((1 + K) * (h:ℝ)) :=
        mul_le_mul hpow hX hpos1 (by positivity)
    _ ≤ Real.exp L * (((L:ℝ) * (B + 2) + 2) * (h:ℝ)) :=
        mul_le_mul hexp (mul_le_mul_of_nonneg_right hK' hr0.le) (by positivity) (by positivity)
    _ ≤ (2:ℝ) ^ (2 * (L + 1)) * (((L:ℝ) * (B + 2) + 2) * (h:ℝ)) :=
        mul_le_mul_of_nonneg_right hexp2 (by positivity)
    _ = ((L:ℝ) * (B + 2) + 2) * (2:ℝ) ^ (2 * (L + 1)) * (h:ℝ) := by ring
