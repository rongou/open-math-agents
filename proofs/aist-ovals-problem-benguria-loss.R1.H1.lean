import OMAReductions.R_aist_ovals_problem_benguria_loss_R1
import Mathlib

-- Step aist-ovals-problem-benguria-loss.R1.H1: Vector Wirtinger inequality: coordinatewise; pick a with f(a+pi)=f(a), subtract c=f(a), and on each half period use the Riccati weight lam*cot(lam*(x-p)+(1-lam)*pi/2) with monotonicity, then let lam tend to 1
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R1.H1 := by
  have wHalf : ∀ (g g' : ℝ → ℝ) (p : ℝ), (∀ x, HasDerivAt g (g' x) x) → Continuous g' → g p = 0 → g (p + Real.pi) = 0 → (∫ x in p..(p + Real.pi), g x ^ 2) ≤ ∫ x in p..(p + Real.pi), g' x ^ 2 := by
    intro g g' p hg hg'c hgp hgq
    have hgc : Continuous g := continuous_iff_continuousAt.2 (fun x => (hg x).continuousAt)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hle : p ≤ p + Real.pi := by linarith
    have hA0 : 0 ≤ ∫ x in p..(p + Real.pi), g x ^ 2 :=
      intervalIntegral.integral_nonneg hle (fun u _ => sq_nonneg _)
    have hB0 : 0 ≤ ∫ x in p..(p + Real.pi), g' x ^ 2 :=
      intervalIntegral.integral_nonneg hle (fun u _ => sq_nonneg _)
    have key : ∀ lam : ℝ, 0 < lam → lam < 1 →
        lam ^ 2 * (∫ x in p..(p + Real.pi), g x ^ 2) ≤ ∫ x in p..(p + Real.pi), g' x ^ 2 := by
      intro lam hl0 hl1
      have hFc : Continuous (fun x => g' x ^ 2 - lam ^ 2 * g x ^ 2) :=
        (hg'c.pow 2).sub (continuous_const.mul (hgc.pow 2))
      obtain ⟨th, hth⟩ : ∃ th : ℝ → ℝ, th = fun y => lam * (y - p) + (1 - lam) * (Real.pi / 2) := ⟨_, rfl⟩
      have hthd : ∀ x, HasDerivAt th lam x := by
        intro x
        have h1 := (((hasDerivAt_id x).sub_const p).const_mul lam).add_const ((1 - lam) * (Real.pi / 2))
        rw [hth]
        exact h1.congr_deriv (mul_one lam)
      have hsin : ∀ x ∈ Set.Icc p (p + Real.pi), 0 < Real.sin (th x) := by
        intro x hx
        have h1 : 0 ≤ lam * (x - p) := mul_nonneg hl0.le (by linarith [hx.1])
        have h2 : lam * (x - p) ≤ lam * Real.pi := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hl0.le
        have h3 : 0 < (1 - lam) * (Real.pi / 2) := mul_pos (by linarith) (by linarith)
        have h4 : th x = lam * (x - p) + (1 - lam) * (Real.pi / 2) := by rw [hth]
        apply Real.sin_pos_of_pos_of_lt_pi
        · rw [h4]; linarith
        · rw [h4]; nlinarith [mul_pos (sub_pos.2 hl1) hpi]
      obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun y => lam * Real.cos (th y) / Real.sin (th y) := ⟨_, rfl⟩
      have hPsi : ∀ x ∈ Set.Icc p (p + Real.pi),
          HasDerivAt (fun y => (∫ t in p..y, (g' t ^ 2 - lam ^ 2 * g t ^ 2)) - g y * g y * k y)
            ((g' x - g x * k x) ^ 2) x := by
        intro x hx
        have hs : Real.sin (th x) ≠ 0 := (hsin x hx).ne'
        have hnum : HasDerivAt (fun y : ℝ => lam * Real.cos (th y)) (lam * (-Real.sin (th x) * lam)) x :=
          (hthd x).cos.const_mul lam
        have hkd : HasDerivAt k ((lam * (-Real.sin (th x) * lam) * Real.sin (th x) - lam * Real.cos (th x) * (Real.cos (th x) * lam)) / Real.sin (th x) ^ 2) x := by
          rw [hk]
          exact hnum.fun_div (hthd x).sin hs
        have hgg : HasDerivAt (fun y => g y * g y) (g' x * g x + g x * g' x) x := (hg x).mul (hg x)
        have hPhi : HasDerivAt (fun y => g y * g y * k y) ((g' x * g x + g x * g' x) * k x + g x * g x * ((lam * (-Real.sin (th x) * lam) * Real.sin (th x) - lam * Real.cos (th x) * (Real.cos (th x) * lam)) / Real.sin (th x) ^ 2)) x := hgg.mul hkd
        have hI : HasDerivAt (fun y => ∫ t in p..y, (g' t ^ 2 - lam ^ 2 * g t ^ 2)) (g' x ^ 2 - lam ^ 2 * g x ^ 2) x :=
          (hFc.integral_hasStrictDerivAt p x).hasDerivAt
        have hall : HasDerivAt (fun y => (∫ t in p..y, (g' t ^ 2 - lam ^ 2 * g t ^ 2)) - g y * g y * k y)
            ((g' x ^ 2 - lam ^ 2 * g x ^ 2) - ((g' x * g x + g x * g' x) * k x + g x * g x * ((lam * (-Real.sin (th x) * lam) * Real.sin (th x) - lam * Real.cos (th x) * (Real.cos (th x) * lam)) / Real.sin (th x) ^ 2))) x := hI.sub hPhi
        refine hall.congr_deriv ?_
        have hkx : k x = lam * Real.cos (th x) / Real.sin (th x) := by rw [hk]
        rw [hkx]
        field_simp
        ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc p (p + Real.pi))
        (f := fun y => (∫ t in p..y, (g' t ^ 2 - lam ^ 2 * g t ^ 2)) - g y * g y * k y)
        (fun x hx => (hPsi x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hPsi x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hPsi x (interior_subset hx)).deriv]; exact sq_nonneg _)
      have h01 := hmono (Set.left_mem_Icc.2 hle) (Set.right_mem_Icc.2 hle) hle
      have h03 : (∫ t in p..p, (g' t ^ 2 - lam ^ 2 * g t ^ 2)) - g p * g p * k p ≤ (∫ t in p..(p + Real.pi), (g' t ^ 2 - lam ^ 2 * g t ^ 2)) - g (p + Real.pi) * g (p + Real.pi) * k (p + Real.pi) := h01
      rw [intervalIntegral.integral_same, hgp, hgq] at h03
      simp only [zero_mul, sub_zero] at h03
      have i1 : IntervalIntegrable (fun t => g' t ^ 2) MeasureTheory.volume p (p + Real.pi) := (hg'c.pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => lam ^ 2 * g t ^ 2) MeasureTheory.volume p (p + Real.pi) := (continuous_const.mul (hgc.pow 2)).intervalIntegrable _ _
      have e1 : (∫ t in p..(p + Real.pi), (g' t ^ 2 - lam ^ 2 * g t ^ 2)) = (∫ t in p..(p + Real.pi), g' t ^ 2) - ∫ t in p..(p + Real.pi), lam ^ 2 * g t ^ 2 := intervalIntegral.integral_sub i1 i2
      have e2 : (∫ t in p..(p + Real.pi), lam ^ 2 * g t ^ 2) = lam ^ 2 * ∫ t in p..(p + Real.pi), g t ^ 2 := intervalIntegral.integral_const_mul (lam ^ 2) (fun t => g t ^ 2)
      rw [e1, e2] at h03
      linarith
    by_contra hcon
    have hBA : (∫ x in p..(p + Real.pi), g' x ^ 2) < ∫ x in p..(p + Real.pi), g x ^ 2 := lt_of_not_ge hcon
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ x in p..(p + Real.pi), g x ^ 2 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∫ x in p..(p + Real.pi), g' x ^ 2 := ⟨_, rfl⟩
    rw [← hA, ← hB] at key hBA
    rw [← hB] at hB0
    have hApos : 0 < A := lt_of_le_of_lt hB0 hBA
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L * (2 * A) = A + B := ⟨(A + B) / (2 * A), div_mul_cancel₀ _ (by positivity)⟩
    have hL0 : 0 < L := by
      by_contra h
      have h' : L ≤ 0 := not_lt.1 h
      nlinarith [mul_nonneg (neg_nonneg.2 h') hApos.le]
    have hL1 : L < 1 := by
      by_contra h
      have h' : 1 ≤ L := not_lt.1 h
      nlinarith [mul_nonneg (sub_nonneg.2 h') hApos.le]
    have h1 := key L hL0 hL1
    have h3 : (A + B) ^ 2 = 4 * A * (L ^ 2 * A) := by rw [← hL]; ring
    have h4 : 4 * A * (L ^ 2 * A) ≤ 4 * A * B := mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith [mul_pos (sub_pos.2 hBA) (sub_pos.2 hBA)]
  have wScalar : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → Continuous f' → Function.Periodic f (2 * Real.pi) → Function.Periodic f' (2 * Real.pi) → (∫ x in (0:ℝ)..(2 * Real.pi), f x) = 0 → (∫ x in (0:ℝ)..(2 * Real.pi), f x ^ 2) ≤ ∫ x in (0:ℝ)..(2 * Real.pi), f' x ^ 2 := by
    intro f f' hf hf'c hper hper' hmean
    have hhalf : ∀ (g g' : ℝ → ℝ) (p : ℝ), (∀ x, HasDerivAt g (g' x) x) → Continuous g' → g p = 0 → g (p + Real.pi) = 0 → (∫ x in p..(p + Real.pi), g x ^ 2) ≤ ∫ x in p..(p + Real.pi), g' x ^ 2 := wHalf
    have hfc : Continuous f := continuous_iff_continuousAt.2 (fun x => (hf x).continuousAt)
    have hpi : 0 < Real.pi := Real.pi_pos
    have e2 : f (Real.pi + Real.pi) = f 0 := by
      have h := hper 0
      rw [zero_add] at h
      rw [← h]
      congr 1
      ring
    have hex : ∃ a : ℝ, f (a + Real.pi) = f a := by
      have hc : ContinuousOn (fun x => f (x + Real.pi) - f x) (Set.Icc 0 Real.pi) :=
        (by fun_prop : Continuous (fun x => f (x + Real.pi) - f x)).continuousOn
      rcases le_total (f (0 + Real.pi) - f 0) 0 with h | h
      · have hmem : (0:ℝ) ∈ Set.Icc (f (0 + Real.pi) - f 0) (f (Real.pi + Real.pi) - f Real.pi) := by
          refine ⟨h, ?_⟩
          rw [e2]
          rw [zero_add] at h
          linarith
        obtain ⟨a, _, ha⟩ := intermediate_value_Icc hpi.le hc hmem
        refine ⟨a, ?_⟩
        have ha' : f (a + Real.pi) - f a = 0 := ha
        linarith
      · have hmem : (0:ℝ) ∈ Set.Icc (f (Real.pi + Real.pi) - f Real.pi) (f (0 + Real.pi) - f 0) := by
          refine ⟨?_, h⟩
          rw [e2]
          rw [zero_add] at h
          linarith
        obtain ⟨a, _, ha⟩ := intermediate_value_Icc' hpi.le hc hmem
        refine ⟨a, ?_⟩
        have ha' : f (a + Real.pi) - f a = 0 := ha
        linarith
    obtain ⟨a, ha⟩ := hex
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = f a := ⟨_, rfl⟩
    have e3 : f (a + Real.pi + Real.pi) = f a := by
      rw [← hper a]
      congr 1
      ring
    have hg : ∀ x, HasDerivAt (fun y => f y - c) (f' x) x := fun x => (hf x).sub_const c
    have h1 := hhalf (fun y => f y - c) f' a hg hf'c (by show f a - c = 0; linarith) (by show f (a + Real.pi) - c = 0; linarith)
    have h2 := hhalf (fun y => f y - c) f' (a + Real.pi) hg hf'c (by show f (a + Real.pi) - c = 0; linarith) (by show f (a + Real.pi + Real.pi) - c = 0; linarith)
    have hgi : ∀ u v : ℝ, IntervalIntegrable (fun x => (f x - c) ^ 2) MeasureTheory.volume u v := fun u v => ((hfc.sub continuous_const).pow 2).intervalIntegrable u v
    have hgi' : ∀ u v : ℝ, IntervalIntegrable (fun x => f' x ^ 2) MeasureTheory.volume u v := fun u v => (hf'c.pow 2).intervalIntegrable u v
    have s1 : (∫ x in a..(a + Real.pi), (f x - c) ^ 2) + (∫ x in (a + Real.pi)..(a + Real.pi + Real.pi), (f x - c) ^ 2) = ∫ x in a..(a + Real.pi + Real.pi), (f x - c) ^ 2 := intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _)
    have s2 : (∫ x in a..(a + Real.pi), f' x ^ 2) + (∫ x in (a + Real.pi)..(a + Real.pi + Real.pi), f' x ^ 2) = ∫ x in a..(a + Real.pi + Real.pi), f' x ^ 2 := intervalIntegral.integral_add_adjacent_intervals (hgi' _ _) (hgi' _ _)
    have h12 : (∫ x in a..(a + Real.pi + Real.pi), (f x - c) ^ 2) ≤ ∫ x in a..(a + Real.pi + Real.pi), f' x ^ 2 := by
      rw [← s1, ← s2]
      exact add_le_add h1 h2
    have e4 : a + Real.pi + Real.pi = a + 2 * Real.pi := by ring
    have P1 : Function.Periodic (fun x => (f x - c) ^ 2) (2 * Real.pi) := by
      intro x
      show (f (x + 2 * Real.pi) - c) ^ 2 = (f x - c) ^ 2
      rw [hper x]
    have P2 : Function.Periodic (fun x => f' x ^ 2) (2 * Real.pi) := by
      intro x
      show f' (x + 2 * Real.pi) ^ 2 = f' x ^ 2
      rw [hper' x]
    have t1 : (∫ x in a..(a + 2 * Real.pi), (f x - c) ^ 2) = ∫ x in (0:ℝ)..(0 + 2 * Real.pi), (f x - c) ^ 2 := P1.intervalIntegral_add_eq a 0
    have t2 : (∫ x in a..(a + 2 * Real.pi), f' x ^ 2) = ∫ x in (0:ℝ)..(0 + 2 * Real.pi), f' x ^ 2 := P2.intervalIntegral_add_eq a 0
    rw [zero_add] at t1 t2
    rw [e4, t1, t2] at h12
    have i1 : IntervalIntegrable (fun x => f x ^ 2) MeasureTheory.volume 0 (2 * Real.pi) := (hfc.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => 2 * c * f x) MeasureTheory.volume 0 (2 * Real.pi) := (continuous_const.mul hfc).intervalIntegrable _ _
    have i12 : IntervalIntegrable (fun x => f x ^ 2 - 2 * c * f x) MeasureTheory.volume 0 (2 * Real.pi) := ((hfc.pow 2).sub (continuous_const.mul hfc)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) MeasureTheory.volume 0 (2 * Real.pi) := continuous_const.intervalIntegrable _ _
    have a0 : (∫ x in (0:ℝ)..(2 * Real.pi), (f x - c) ^ 2) = ∫ x in (0:ℝ)..(2 * Real.pi), ((f x ^ 2 - 2 * c * f x) + c ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x _
      show (f x - c) ^ 2 = f x ^ 2 - 2 * c * f x + c ^ 2
      ring
    have a1 : (∫ x in (0:ℝ)..(2 * Real.pi), ((f x ^ 2 - 2 * c * f x) + c ^ 2)) = (∫ x in (0:ℝ)..(2 * Real.pi), (f x ^ 2 - 2 * c * f x)) + ∫ x in (0:ℝ)..(2 * Real.pi), c ^ 2 := intervalIntegral.integral_add i12 i3
    have a2 : (∫ x in (0:ℝ)..(2 * Real.pi), (f x ^ 2 - 2 * c * f x)) = (∫ x in (0:ℝ)..(2 * Real.pi), f x ^ 2) - ∫ x in (0:ℝ)..(2 * Real.pi), 2 * c * f x := intervalIntegral.integral_sub i1 i2
    have a3 : (∫ x in (0:ℝ)..(2 * Real.pi), 2 * c * f x) = 2 * c * ∫ x in (0:ℝ)..(2 * Real.pi), f x := intervalIntegral.integral_const_mul (2 * c) f
    have a4 : (∫ x in (0:ℝ)..(2 * Real.pi), c ^ 2) = (2 * Real.pi - 0) * c ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [a0, a1, a2, a3, a4, hmean] at h12
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi - 0) (sq_nonneg c)]
  intro m Ψ hsm hper hmean
  have hsc : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → Continuous f' → Function.Periodic f (2 * Real.pi) → Function.Periodic f' (2 * Real.pi) → (∫ x in (0:ℝ)..(2 * Real.pi), f x) = 0 → (∫ x in (0:ℝ)..(2 * Real.pi), f x ^ 2) ≤ ∫ x in (0:ℝ)..(2 * Real.pi), f' x ^ 2 := wScalar
  have h1le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    first
      | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
      | exact WithTop.coe_le_coe.2 le_top
      | simp
      | norm_num
  have h1 : ContDiff ℝ 1 Ψ := hsm.of_le h1le
  have hdiff : Differentiable ℝ Ψ := h1.differentiable (by first | exact one_ne_zero | simp | norm_num)
  have hdc : Continuous (deriv Ψ) := h1.continuous_deriv le_rfl
  have hΨc : Continuous Ψ := hdiff.continuous
  have hD : ∀ x, HasDerivAt Ψ (deriv Ψ x) x := fun x => (hdiff x).hasDerivAt
  have hperd : Function.Periodic (deriv Ψ) (2 * Real.pi) := by
    intro x
    have e : (fun y => Ψ (y + 2 * Real.pi)) = Ψ := funext hper
    have h2 := (hD (x + 2 * Real.pi)).comp_add_const x (2 * Real.pi)
    rw [e] at h2
    exact h2.unique (hD x)
  have hco : ∀ i : Fin m, ∀ x, HasDerivAt (fun y => Ψ y i) (deriv Ψ x i) x := by
    intro i x
    first
      | exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x (hD x)
      | exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (hD x)
  have hcc : ∀ i : Fin m, Continuous (fun y => Ψ y i) := fun i => continuous_iff_continuousAt.2 (fun x => (hco i x).continuousAt)
  have hcd : ∀ i : Fin m, Continuous (fun y => deriv Ψ y i) := fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.comp hdc
  have hmi : ∀ i : Fin m, (∫ s in (0:ℝ)..(2 * Real.pi), Ψ s i) = 0 := by
    intro i
    have h0 : (∫ s in (0:ℝ)..(2 * Real.pi), Ψ s i) = (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (∫ s in (0:ℝ)..(2 * Real.pi), Ψ s) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).intervalIntegral_comp_comm (hΨc.intervalIntegrable 0 (2 * Real.pi))
    rw [h0, hmean, map_zero]
  have e0 : (∫ s in (0:ℝ)..(2 * Real.pi), ‖Ψ s‖ ^ 2) = ∫ s in (0:ℝ)..(2 * Real.pi), ∑ i : Fin m, (Ψ s i) ^ 2 :=
    intervalIntegral.integral_congr (fun s _ => EuclideanSpace.real_norm_sq_eq (Ψ s))
  have e0' : (∫ s in (0:ℝ)..(2 * Real.pi), ‖deriv Ψ s‖ ^ 2) = ∫ s in (0:ℝ)..(2 * Real.pi), ∑ i : Fin m, (deriv Ψ s i) ^ 2 :=
    intervalIntegral.integral_congr (fun s _ => EuclideanSpace.real_norm_sq_eq (deriv Ψ s))
  have e1 : (∫ s in (0:ℝ)..(2 * Real.pi), ∑ i : Fin m, (Ψ s i) ^ 2) = ∑ i : Fin m, ∫ s in (0:ℝ)..(2 * Real.pi), (Ψ s i) ^ 2 :=
    intervalIntegral.integral_finsetSum (fun i _ => ((hcc i).pow 2).intervalIntegrable _ _)
  have e1' : (∫ s in (0:ℝ)..(2 * Real.pi), ∑ i : Fin m, (deriv Ψ s i) ^ 2) = ∑ i : Fin m, ∫ s in (0:ℝ)..(2 * Real.pi), (deriv Ψ s i) ^ 2 :=
    intervalIntegral.integral_finsetSum (fun i _ => ((hcd i).pow 2).intervalIntegrable _ _)
  rw [e0, e0', e1, e1']
  apply Finset.sum_le_sum
  intro i _
  exact hsc (fun y => Ψ y i) (fun y => deriv Ψ y i) (hco i) (hcd i) (fun x => by show Ψ (x + 2 * Real.pi) i = Ψ x i; rw [hper x]) (fun x => by show deriv Ψ (x + 2 * Real.pi) i = deriv Ψ x i; rw [hperd x]) (hmi i)
