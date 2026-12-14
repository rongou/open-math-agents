import OMAStatements.S_mo_474290

open OMA.S_mo_474290 MeasureTheory

private lemma hasDerivAt_const_mul_local {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ)
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t : ℝ => c * f t) (c * f') x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h := hf.const_mul c
  refine h.congr fun t => ?_
  simp only [smul_eq_mul]
  ring

private lemma hasDerivAt_mul_const_local {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ)
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t : ℝ => f t * c) (f' * c) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h := hf.mul_const c
  refine h.congr fun t => ?_
  simp only [smul_eq_mul]
  ring

private lemma hasDerivAt_mul_local {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ => f t * g t) (f' * g x + f x * g') x := by
  have hg_cont : Filter.Tendsto (fun t : ℝ => g (x + t)) (nhdsWithin 0 {0}ᶜ) (nhds (g x)) := by
    have hadd : Filter.Tendsto (fun t : ℝ => x + t) (nhdsWithin 0 {0}ᶜ) (nhds x) := by
      have hc : Continuous (fun t : ℝ => x + t) := continuous_const.add continuous_id
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hg.continuousAt.tendsto.comp hadd
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf hg ⊢
  have h1 := hf.mul hg_cont
  have h2 := hg.const_mul (f x)
  have hsum := h1.add h2
  refine hsum.congr fun t => ?_
  simp only [smul_eq_mul]
  ring

private lemma hasDerivAt_pow_local (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * x ^ (k - 1)) x := by
  induction k with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have h := hasDerivAt_mul_local ih (hasDerivAt_id' x)
    convert h using 1
    · funext t
      exact pow_succ t k
    · cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, pow_succ]
        ring

private lemma hasDerivAt_add_const_pow (a : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (a + t) ^ k) ((k : ℝ) * (a + x) ^ (k - 1)) x := by
  induction k with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have hlin : HasDerivAt (fun t : ℝ => a + t) 1 x :=
      (hasDerivAt_id' x).const_add a
    have h := hasDerivAt_mul_local ih hlin
    convert h using 1
    · funext t
      exact pow_succ (a + t) k
    · cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, pow_succ]
        ring

private lemma intervalIntegral_pow_local (n : ℕ) (r : ℝ) :
    ∫ t in (0 : ℝ)..r, t ^ n = r ^ (n + 1) / (n + 1 : ℝ) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1 : ℝ)) (t ^ n) t := by
    intro t _
    have h1 := hasDerivAt_mul_const_local ((n + 1 : ℝ)⁻¹) (hasDerivAt_pow_local (n + 1) t)
    convert h1 using 1
    · funext x
      rw [div_eq_mul_inv]
    · have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hne]
  have hint : IntervalIntegrable (fun t : ℝ => t ^ n) volume 0 r :=
    (continuous_pow n).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private def detCoeff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)) : ℝ :=
  (Equiv.Perm.sign σ : ℝ) *
    (∏ i ∈ s, (if σ i = i then (1 : ℝ) else 0)) *
    (∏ i ∈ Finset.univ \ s, A (σ i) i)

private lemma det_one_add_smul_eq_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (1 + t • A).det =
      ∑ σ : Equiv.Perm (Fin m), ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        detCoeff A σ s * t ^ (Finset.univ \ s).card := by
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  have hprod : ∏ i : Fin m, (1 + t • A) (σ i) i =
      ∏ i : Fin m, ((if σ i = i then (1 : ℝ) else 0) + t * A (σ i) i) := by
    apply Finset.prod_congr rfl
    intro i _
    simp [Matrix.one_apply]
  rw [hprod, Finset.prod_add, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [detCoeff]
  ring

private lemma detCoeff_card_one_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)) (hs : (Finset.univ \ s).card = 1) :
    detCoeff A σ s =
      if σ = 1 then ∑ i : Fin m, if Finset.univ \ s = {i} then A i i else 0 else 0 := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hs
  by_cases hσ : σ = 1
  · subst hσ
    rw [if_pos rfl]
    have hsum : (∑ i : Fin m, if Finset.univ \ s = {i} then A i i else 0) = A i₀ i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro b _ hb
        rw [hi₀, if_neg]
        intro h
        exact hb (Finset.singleton_injective h).symm
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    rw [hsum, detCoeff, hi₀]
    simp
  · rw [if_neg hσ, detCoeff]
    have hne : ∃ j ∈ s, σ j ≠ j := by
      by_contra hall
      push Not at hall
      apply hσ
      refine Equiv.ext fun x => ?_
      change σ x = x
      by_cases hx : x ∈ s
      · exact hall x hx
      · have hx0 : x = i₀ := by
          have : x ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          rw [hi₀, Finset.mem_singleton] at this
          exact this
        rcases hx0.symm with rfl
        by_contra hne0
        have hmem : σ i₀ ∈ s := by
          by_contra hnot
          have : σ i₀ ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hi₀, Finset.mem_singleton] at this
          exact hne0 this
        have hfix : σ (σ i₀) = σ i₀ := hall (σ i₀) hmem
        exact hne0 (σ.injective hfix)
    obtain ⟨j, hj, hσj⟩ := hne
    have hzero : ∏ i ∈ s, (if σ i = i then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hj (if_neg hσj)
    rw [hzero, mul_zero, zero_mul]

private lemma sum_detCoeff_card_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (∑ σ : Equiv.Perm (Fin m), ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
      if (Finset.univ \ s).card = 1 then detCoeff A σ s else 0) = A.trace := by
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · have hinner : ∀ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        (if (Finset.univ \ s).card = 1 then detCoeff A 1 s else 0) =
          ∑ i : Fin m, if s = Finset.univ \ {i} then A i i else 0 := by
      intro s _
      by_cases hs : (Finset.univ \ s).card = 1
      · rw [if_pos hs, detCoeff_card_one_eq A 1 s hs, if_pos rfl]
        apply Finset.sum_congr rfl
        intro i _
        have heq : (Finset.univ \ s = {i}) ↔ (s = Finset.univ \ {i}) := by
          constructor
          · intro h
            ext x
            have hx : x ∈ Finset.univ \ s ↔ x = i := by rw [h, Finset.mem_singleton]
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
            tauto
          · intro h
            subst h
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton, not_not]
        by_cases h : Finset.univ \ s = {i}
        · rw [if_pos h, if_pos (heq.mp h)]
        · rw [if_neg h, if_neg (mt heq.mpr h)]
      · rw [if_neg hs]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        intro h
        apply hs
        rw [h]
        have : Finset.univ \ (Finset.univ \ ({i} : Finset (Fin m))) = {i} := by
          ext x
          simp
        rw [this, Finset.card_singleton]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_ite_eq']
    simp
  · intro σ _ hσ
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : (Finset.univ \ s).card = 1
    · rw [if_pos hs, detCoeff_card_one_eq A σ s hs, if_neg hσ]
    · rw [if_neg hs]
  · intro h
    exact absurd (Finset.mem_univ 1) h

private lemma hasDerivAt_const_mul_pow_zero (c : ℝ) (k : ℕ) :
    HasDerivAt (fun t : ℝ => c * t ^ k) (if k = 1 then c else 0) 0 := by
  have h := hasDerivAt_const_mul_local c (hasDerivAt_pow_local k (0 : ℝ))
  convert h using 1
  rcases k with _ | _ | k
  · simp
  · simp
  · simp

private lemma tube_jacobian_general (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) :
    (1 + (0 : ℝ) • A).det = 1 ∧
    HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
  refine ⟨by simp, ?_⟩
  have hfun : (fun t : ℝ => (1 + t • A).det) =
      fun t : ℝ => ∑ σ : Equiv.Perm (Fin m), ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        detCoeff A σ s * t ^ (Finset.univ \ s).card := by
    funext t
    exact det_one_add_smul_eq_sum A t
  rw [hfun, ← sum_detCoeff_card_one A]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.fun_sum
  intro s _
  exact hasDerivAt_const_mul_pow_zero (detCoeff A σ s) (Finset.univ \ s).card

private lemma integrable_detCoeff {M : Type} [MeasurableSpace M] {m : ℕ}
    (μ : Measure M) [IsFiniteMeasure μ] (A : M → Matrix (Fin m) (Fin m) ℝ)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (hbdd : ∃ C : ℝ, ∀ p i j, |A p i j| ≤ C)
    (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)) :
    Integrable (fun p => detCoeff (A p) σ s) μ := by
  obtain ⟨C, hC⟩ := hbdd
  have hprod_meas : AEStronglyMeasurable
      (fun p => ∏ i ∈ Finset.univ \ s, A p (σ i) i) μ := by
    induction (Finset.univ \ s) using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty]
      exact aestronglyMeasurable_const
    | cons a t ha ih =>
      simp only [Finset.prod_cons]
      exact (hmeas (σ a) a).mul ih
  have hdet_meas : AEStronglyMeasurable (fun p => detCoeff (A p) σ s) μ := by
    unfold detCoeff
    exact aestronglyMeasurable_const.mul hprod_meas
  refine Integrable.of_bound hdet_meas ((max C 0) ^ (Finset.univ \ s).card) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, detCoeff, abs_mul, abs_mul]
  have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hdiag : |∏ i ∈ s, (if σ i = i then (1 : ℝ) else 0)| ≤ 1 := by
    rw [Finset.abs_prod]
    calc ∏ i ∈ s, |(if σ i = i then (1 : ℝ) else 0)|
        ≤ ∏ i ∈ s, (1 : ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          intro i _
          split_ifs <;> norm_num
      _ = 1 := Finset.prod_const_one
  have hoff : |∏ i ∈ Finset.univ \ s, A p (σ i) i| ≤ (max C 0) ^ (Finset.univ \ s).card := by
    rw [Finset.abs_prod]
    calc ∏ i ∈ Finset.univ \ s, |A p (σ i) i|
        ≤ ∏ i ∈ Finset.univ \ s, max C 0 := by
          apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          intro i _
          exact le_trans (hC p (σ i) i) (le_max_left C 0)
      _ = (max C 0) ^ (Finset.univ \ s).card := Finset.prod_const _
  rw [hsign, one_mul]
  calc |∏ i ∈ s, (if σ i = i then (1 : ℝ) else 0)| * |∏ i ∈ Finset.univ \ s, A p (σ i) i|
      ≤ 1 * (max C 0) ^ (Finset.univ \ s).card :=
        mul_le_mul hdiag hoff (abs_nonneg _) zero_le_one
    _ = (max C 0) ^ (Finset.univ \ s).card := one_mul _

private lemma tubeArea_eq_poly {M : Type} [MeasurableSpace M] {m : ℕ}
    (μ : Measure M) [IsFiniteMeasure μ] (A : M → Matrix (Fin m) (Fin m) ℝ)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (hbdd : ∃ C : ℝ, ∀ p i j, |A p i j| ≤ C) (t : ℝ) :
    tubeArea μ A t =
      ∑ σ : Equiv.Perm (Fin m), ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∫ p, detCoeff (A p) σ s ∂μ) * t ^ (Finset.univ \ s).card := by
  unfold tubeArea
  simp_rw [det_one_add_smul_eq_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro s _
      exact integral_mul_const _ _
    · intro s _
      exact (integrable_detCoeff μ A hmeas hbdd σ s).mul_const _
  · intro σ _
    apply integrable_finsetSum
    intro s _
    exact (integrable_detCoeff μ A hmeas hbdd σ s).mul_const _

private lemma tube_general_dim {M : Type} [MeasurableSpace M] {m : ℕ}
    (μ : Measure M) [IsFiniteMeasure μ] (V₀ : ℝ) (A : M → Matrix (Fin m) (Fin m) ℝ)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (hbdd : ∃ C : ℝ, ∀ p i j, |A p i j| ≤ C) :
    HasDerivAt (tubeVolume V₀ μ A) (μ.real Set.univ) 0 ∧
    HasDerivAt (tubeArea μ A) (∫ p, (A p).trace ∂μ) 0 := by
  have hpoly : tubeArea μ A =
      fun t : ℝ => ∑ σ : Equiv.Perm (Fin m), ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∫ p, detCoeff (A p) σ s ∂μ) * t ^ (Finset.univ \ s).card := by
    funext t
    exact tubeArea_eq_poly μ A hmeas hbdd t
  have hcont : Continuous (tubeArea μ A) := by
    rw [hpoly]
    fun_prop
  have harea0 : tubeArea μ A 0 = μ.real Set.univ := by
    simp [tubeArea, integral_const]
  have hvol : HasDerivAt (tubeVolume V₀ μ A) (μ.real Set.univ) 0 := by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 0)
      (hcont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hcont.continuousAt
    rw [harea0] at hftc
    exact hftc.const_add V₀
  have hderiv_area : HasDerivAt (tubeArea μ A) (∫ p, (A p).trace ∂μ) 0 := by
    have hsum_eq : (∑ σ : Equiv.Perm (Fin m), ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        if (Finset.univ \ s).card = 1 then ∫ p, detCoeff (A p) σ s ∂μ else 0) =
        ∫ p, (A p).trace ∂μ := by
      have hite : ∀ (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)),
          (if (Finset.univ \ s).card = 1 then ∫ p, detCoeff (A p) σ s ∂μ else 0) =
            ∫ p, (if (Finset.univ \ s).card = 1 then detCoeff (A p) σ s else 0) ∂μ := by
        intro σ s
        by_cases hs : (Finset.univ \ s).card = 1
        · simp [hs]
        · simp [hs]
      have hterm_int : ∀ (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)),
          Integrable (fun p => if (Finset.univ \ s).card = 1 then detCoeff (A p) σ s else 0) μ := by
        intro σ s
        by_cases hs : (Finset.univ \ s).card = 1
        · simpa [hs] using integrable_detCoeff μ A hmeas hbdd σ s
        · simp [hs]
      have hinner_int : ∀ σ : Equiv.Perm (Fin m),
          (∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
            ∫ p, (if (Finset.univ \ s).card = 1 then detCoeff (A p) σ s else 0) ∂μ) =
          ∫ p, ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
            (if (Finset.univ \ s).card = 1 then detCoeff (A p) σ s else 0) ∂μ := by
        intro σ
        exact (integral_finsetSum _ fun s _ => hterm_int σ s).symm
      simp_rw [hite, hinner_int]
      rw [← integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun s _ => hterm_int σ s]
      congr 1
      funext p
      exact sum_detCoeff_card_one (A p)
    rw [hpoly, ← hsum_eq]
    apply HasDerivAt.fun_sum
    intro σ _
    apply HasDerivAt.fun_sum
    intro s _
    exact hasDerivAt_const_mul_pow_zero (∫ p, detCoeff (A p) σ s ∂μ) (Finset.univ \ s).card
  exact ⟨hvol, hderiv_area⟩

private lemma det_fin_two_tube (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (1 + t • A).det = 1 + A.trace * t + A.det * t ^ 2 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

private lemma integrable_entry {M : Type} [MeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (A : M → Matrix (Fin 2) (Fin 2) ℝ)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (hbdd : ∃ C : ℝ, ∀ p i j, |A p i j| ≤ C) (i j : Fin 2) :
    Integrable (fun p => A p i j) μ := by
  obtain ⟨C, hC⟩ := hbdd
  refine Integrable.of_bound (hmeas i j) C ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact hC p i j

private lemma integrable_entry_mul {M : Type} [MeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (A : M → Matrix (Fin 2) (Fin 2) ℝ)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (hbdd : ∃ C : ℝ, ∀ p i j, |A p i j| ≤ C) (i₁ j₁ i₂ j₂ : Fin 2) :
    Integrable (fun p => A p i₁ j₁ * A p i₂ j₂) μ := by
  obtain ⟨C, hC⟩ := hbdd
  refine Integrable.of_bound ((hmeas i₁ j₁).mul (hmeas i₂ j₂)) ((max C 0) * (max C 0)) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (le_trans (hC p i₁ j₁) (le_max_left C 0))
    (le_trans (hC p i₂ j₂) (le_max_left C 0)) (abs_nonneg _) (le_max_right C 0)

private lemma cubic_third_deriv (V₀ a b c : ℝ) :
    HasDerivAt (deriv (deriv (fun r : ℝ => V₀ + a * r + b / 2 * r ^ 2 + c / 3 * r ^ 3)))
      (2 * c) 0 := by
  have hd1 : deriv (fun r : ℝ => V₀ + a * r + b / 2 * r ^ 2 + c / 3 * r ^ 3) =
      fun r : ℝ => a + b * r + c * r ^ 2 := by
    funext r
    have h1 : HasDerivAt (fun x : ℝ => V₀ + a * x + b / 2 * x ^ 2 + c / 3 * x ^ 3)
        (0 + a * 1 + b / 2 * ((2 : ℕ) * r ^ (2 - 1)) + c / 3 * ((3 : ℕ) * r ^ (3 - 1))) r :=
      (((hasDerivAt_const r V₀).add (hasDerivAt_const_mul_local a (hasDerivAt_id' r))).add
        (hasDerivAt_const_mul_local (b / 2) (hasDerivAt_pow_local 2 r))).add
        (hasDerivAt_const_mul_local (c / 3) (hasDerivAt_pow_local 3 r))
    rw [h1.deriv]
    norm_num
    ring
  have hd2 : deriv (fun r : ℝ => a + b * r + c * r ^ 2) = fun r : ℝ => b + 2 * c * r := by
    funext r
    have h2 : HasDerivAt (fun x : ℝ => a + b * x + c * x ^ 2)
        (0 + b * 1 + c * ((2 : ℕ) * r ^ (2 - 1))) r :=
      ((hasDerivAt_const r a).add (hasDerivAt_const_mul_local b (hasDerivAt_id' r))).add
        (hasDerivAt_const_mul_local c (hasDerivAt_pow_local 2 r))
    rw [h2.deriv]
    norm_num
    ring
  rw [hd1, hd2]
  have h3 : HasDerivAt (fun x : ℝ => b + 2 * c * x) (0 + 2 * c * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) b).add (hasDerivAt_const_mul_local (2 * c) (hasDerivAt_id' (0 : ℝ)))
  simpa using h3

private lemma tube_3d_gauss_bonnet {M : Type} [MeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (V₀ : ℝ) (A : M → Matrix (Fin 2) (Fin 2) ℝ)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (hbdd : ∃ C : ℝ, ∀ p i j, |A p i j| ≤ C) :
    (∀ r : ℝ,
      tubeVolume V₀ μ A r =
        V₀ + μ.real Set.univ * r +
          (∫ p, (A p).trace ∂μ) / 2 * r ^ 2 +
          (∫ p, (A p).det ∂μ) / 3 * r ^ 3) ∧
    (∀ g : ℕ, ∫ p, (A p).det ∂μ = 4 * Real.pi * (1 - (g : ℝ)) →
      HasDerivAt (deriv (deriv (tubeVolume V₀ μ A))) (8 * Real.pi * (1 - (g : ℝ))) 0) := by
  have htr_int : Integrable (fun p => (A p).trace) μ := by
    have hfun : (fun p => (A p).trace) = fun p => A p 0 0 + A p 1 1 := by
      funext p
      exact Matrix.trace_fin_two (A p)
    rw [hfun]
    exact (integrable_entry μ A hmeas hbdd 0 0).add (integrable_entry μ A hmeas hbdd 1 1)
  have hdet_int : Integrable (fun p => (A p).det) μ := by
    have hfun : (fun p => (A p).det) =
        fun p => A p 0 0 * A p 1 1 - A p 0 1 * A p 1 0 := by
      funext p
      exact Matrix.det_fin_two (A p)
    rw [hfun]
    exact (integrable_entry_mul μ A hmeas hbdd 0 0 1 1).sub
      (integrable_entry_mul μ A hmeas hbdd 0 1 1 0)
  have harea : ∀ t : ℝ, tubeArea μ A t =
      μ.real Set.univ + (∫ p, (A p).trace ∂μ) * t + (∫ p, (A p).det ∂μ) * t ^ 2 := by
    intro t
    unfold tubeArea
    simp_rw [det_fin_two_tube]
    have h01 : Integrable (fun p : M => (1 : ℝ) + (A p).trace * t) μ :=
      (integrable_const (1 : ℝ)).add (htr_int.mul_const t)
    have h2 : Integrable (fun p : M => (A p).det * t ^ 2) μ :=
      hdet_int.mul_const (t ^ 2)
    rw [integral_add h01 h2, integral_add (integrable_const (1 : ℝ)) (htr_int.mul_const t),
        integral_const, smul_eq_mul, mul_one, integral_mul_const, integral_mul_const]
  have hvol : ∀ r : ℝ,
      tubeVolume V₀ μ A r =
        V₀ + μ.real Set.univ * r +
          (∫ p, (A p).trace ∂μ) / 2 * r ^ 2 +
          (∫ p, (A p).det ∂μ) / 3 * r ^ 3 := by
    intro r
    unfold tubeVolume
    simp_rw [harea]
    have h1 : IntervalIntegrable (fun _ : ℝ => μ.real Set.univ) volume 0 r :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t : ℝ => (∫ p, (A p).trace ∂μ) * t) volume 0 r :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 r
    have h3 : IntervalIntegrable (fun t : ℝ => (∫ p, (A p).det ∂μ) * t ^ 2) volume 0 r :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 r
    have hid : ∫ t in (0 : ℝ)..r, t = r ^ 2 / 2 := by
      have h := intervalIntegral_pow_local 1 r
      norm_num at h
      exact h
    have hsq : ∫ t in (0 : ℝ)..r, t ^ 2 = r ^ 3 / 3 := by
      have h := intervalIntegral_pow_local 2 r
      norm_num at h
      exact h
    rw [intervalIntegral.integral_add (h1.add h2) h3,
        intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        hid, hsq]
    simp only [sub_zero, smul_eq_mul]
    ring
  refine ⟨hvol, ?_⟩
  intro g hgb
  have hfun : tubeVolume V₀ μ A = fun r : ℝ =>
      V₀ + μ.real Set.univ * r +
        (∫ p, (A p).trace ∂μ) / 2 * r ^ 2 +
        (∫ p, (A p).det ∂μ) / 3 * r ^ 3 := funext hvol
  rw [hfun]
  have h3 := cubic_third_deriv V₀ (μ.real Set.univ) (∫ p, (A p).trace ∂μ) (∫ p, (A p).det ∂μ)
  rw [hgb] at h3 ⊢
  convert h3 using 1
  ring

private lemma canonical_bodies :
    (∀ r : ℝ, HasDerivAt (fun x : ℝ => Real.pi * x ^ 2) (2 * Real.pi * r) r) ∧
    (∀ R : ℝ,
      HasDerivAt (fun r : ℝ => (4 / 3 : ℝ) * Real.pi * (R + r) ^ 3) (4 * Real.pi * R ^ 2) 0 ∧
      HasDerivAt (deriv (deriv (fun r : ℝ => (4 / 3 : ℝ) * Real.pi * (R + r) ^ 3)))
        (8 * Real.pi * (1 - (0 : ℕ))) 0) ∧
    (∀ R r₀ : ℝ,
      HasDerivAt (fun r : ℝ => 2 * Real.pi ^ 2 * R * (r₀ + r) ^ 2)
        (4 * Real.pi ^ 2 * R * r₀) 0 ∧
      HasDerivAt (deriv (deriv (fun r : ℝ => 2 * Real.pi ^ 2 * R * (r₀ + r) ^ 2)))
        (8 * Real.pi * (1 - (1 : ℕ))) 0) ∧
    (∀ (n : ℕ) (V₀ : ℝ),
      HasDerivAt (fun r : ℝ => r ^ n * V₀) ((n : ℝ) * V₀) 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    convert hasDerivAt_const_mul_local Real.pi (hasDerivAt_pow_local 2 r) using 1
    norm_num
    ring
  · intro R
    have hpoly : (fun r : ℝ => (4 / 3 : ℝ) * Real.pi * (R + r) ^ 3) =
        fun r : ℝ => (4 / 3 : ℝ) * Real.pi * R ^ 3 + (4 * Real.pi * R ^ 2) * r +
          (8 * Real.pi * R) / 2 * r ^ 2 + (4 * Real.pi) / 3 * r ^ 3 := by
      funext r
      ring
    constructor
    · convert hasDerivAt_const_mul_local ((4 / 3 : ℝ) * Real.pi)
        (hasDerivAt_add_const_pow R 3 0) using 1
      norm_num
      ring
    · rw [hpoly]
      convert cubic_third_deriv ((4 / 3 : ℝ) * Real.pi * R ^ 3) (4 * Real.pi * R ^ 2)
        (8 * Real.pi * R) (4 * Real.pi) using 1
      simp
      ring
  · intro R r₀
    have hpoly : (fun r : ℝ => 2 * Real.pi ^ 2 * R * (r₀ + r) ^ 2) =
        fun r : ℝ => 2 * Real.pi ^ 2 * R * r₀ ^ 2 + (4 * Real.pi ^ 2 * R * r₀) * r +
          (4 * Real.pi ^ 2 * R) / 2 * r ^ 2 + (0 : ℝ) / 3 * r ^ 3 := by
      funext r
      ring
    constructor
    · convert hasDerivAt_const_mul_local (2 * Real.pi ^ 2 * R)
        (hasDerivAt_add_const_pow r₀ 2 0) using 1
      norm_num
      ring
    · rw [hpoly]
      convert cubic_third_deriv (2 * Real.pi ^ 2 * R * r₀ ^ 2) (4 * Real.pi ^ 2 * R * r₀)
        (4 * Real.pi ^ 2 * R) 0 using 1
      simp
  · intro n V₀
    convert hasDerivAt_mul_const_local V₀ (hasDerivAt_pow_local n (1 : ℝ)) using 1
    simp

theorem OMA.solution : type_of% @OMA.S_mo_474290.main :=
  ⟨tube_jacobian_general,
   tube_general_dim,
   tube_3d_gauss_bonnet,
   canonical_bodies⟩
