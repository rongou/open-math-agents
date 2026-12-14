import OMAStatements.S_mo_172656

open OMA.S_mo_172656

private lemma det_hessianF_ne_zero (p : Fin 3 → ℝ) (hp : ∀ i, |p i| < 1 / 4) :
    (hessianF p).det ≠ 0 := by
  have h0 : |p 0| < 1 / 4 := hp 0
  have h1 : |p 1| < 1 / 4 := hp 1
  have h2 : |p 2| < 1 / 4 := hp 2
  have h0' : -(1 / 4 : ℝ) < p 0 ∧ p 0 < 1 / 4 := abs_lt.mp h0
  have h1' : -(1 / 4 : ℝ) < p 1 ∧ p 1 < 1 / 4 := abs_lt.mp h1
  have h2' : -(1 / 4 : ℝ) < p 2 ∧ p 2 < 1 / 4 := abs_lt.mp h2
  have hdet : (hessianF p).det =
      2 + p 0 * p 0 - p 2 * p 2 + 2 * p 1 * p 1 + 2 * p 0 * p 1 * p 2 := by
    simp [hessianF, Matrix.det_fin_three]
    ring
  have h01 : |p 0| * |p 1| < 1 / 16 := by
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
  have hprod : |p 0 * p 1 * p 2| < 1 / 64 := by
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
  have hprod' := abs_lt.mp hprod
  rw [hdet]
  nlinarith

private lemma hasDerivAt_comp_single (g : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (j : Fin 3)
    (hg : DifferentiableAt ℝ g 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => g (t • Pi.single j (1 : ℝ)) i)
      (fderiv ℝ g 0 (Pi.single j 1) i) 0 := by
  have h1 : HasFDerivAt g (fderiv ℝ g 0) ((0 : ℝ) • Pi.single j (1 : ℝ)) := by
    simpa [zero_smul] using hg.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
      (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin 3 → ℝ)
  have h3 : HasDerivAt (fun t : ℝ => g (t • Pi.single j (1 : ℝ)))
      (fderiv ℝ g 0 (Pi.single j 1)) 0 := h1.comp_hasDerivAt 0 h2
  exact (hasDerivAt_pi.mp h3) i

private lemma hasDerivAt_scalar_comp_single (μ : (Fin 3 → ℝ) → ℝ) (j : Fin 3)
    (hμ : DifferentiableAt ℝ μ 0) :
    HasDerivAt (fun t : ℝ => μ (t • Pi.single j (1 : ℝ)))
      (fderiv ℝ μ 0 (Pi.single j 1)) 0 := by
  have h1 : HasFDerivAt μ (fderiv ℝ μ 0) ((0 : ℝ) • Pi.single j (1 : ℝ)) := by
    simpa [zero_smul] using hμ.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
      (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin 3 → ℝ)
  exact h1.comp_hasDerivAt 0 h2

private lemma eventually_small (j : Fin 3) :
    ∀ᶠ t : ℝ in nhds 0, ∀ i : Fin 3, |(t • Pi.single j (1 : ℝ)) i| < 1 / 4 := by
  have hmem : Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hmem] with t ht i
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [Pi.single_eq_same, mul_one, abs_lt]
    exact ht
  · simp only [Pi.single_eq_of_ne hij, mul_zero, abs_zero]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_172656.main := by
  refine ⟨det_hessianF_ne_zero, ?_⟩
  intro n X Y μ hn hX hY hμ hn0 hμ0 hX0 hY0 heig hXn hYn
  -- Step 1: Differentiate ⟨X(t e₁), n(t e₁)⟩ = 0 at t = 0
  have hXn_deriv : fderiv ℝ X 0 (Pi.single 1 1) 2 + fderiv ℝ n 0 (Pi.single 1 1) 0 = 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ i : Fin 3, X (t • Pi.single 1 1) i * n (t • Pi.single 1 1) i)
        (∑ i : Fin 3, (fderiv ℝ X 0 (Pi.single 1 1) i * n 0 i +
                       X 0 i * fderiv ℝ n 0 (Pi.single 1 1) i)) 0 := by
      have h0 : ∀ i : Fin 3, HasDerivAt
          (fun t : ℝ => X (t • Pi.single 1 1) i * n (t • Pi.single 1 1) i)
          (fderiv ℝ X 0 (Pi.single 1 1) i * n 0 i +
           X 0 i * fderiv ℝ n 0 (Pi.single 1 1) i) 0 := by
        intro i
        have hXi := hasDerivAt_comp_single X 1 hX i
        have hni := hasDerivAt_comp_single n 1 hn i
        simpa [zero_smul] using hXi.fun_mul hni
      exact HasDerivAt.fun_sum fun i _ => h0 i
    have hzero : HasDerivAt
        (fun t : ℝ => ∑ i : Fin 3, X (t • Pi.single 1 1) i * n (t • Pi.single 1 1) i) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_small 1] with t ht
      exact hXn _ ht
    have heq := hsum.unique hzero
    simp only [Fin.sum_univ_three, hX0, hn0, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)] at heq
    linarith
  -- Step 2: Differentiate ⟨Y(t e₀), n(t e₀)⟩ = 0 at t = 0
  have hYn_deriv : fderiv ℝ Y 0 (Pi.single 0 1) 2 + fderiv ℝ n 0 (Pi.single 0 1) 1 = 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ i : Fin 3, Y (t • Pi.single 0 1) i * n (t • Pi.single 0 1) i)
        (∑ i : Fin 3, (fderiv ℝ Y 0 (Pi.single 0 1) i * n 0 i +
                       Y 0 i * fderiv ℝ n 0 (Pi.single 0 1) i)) 0 := by
      have h0 : ∀ i : Fin 3, HasDerivAt
          (fun t : ℝ => Y (t • Pi.single 0 1) i * n (t • Pi.single 0 1) i)
          (fderiv ℝ Y 0 (Pi.single 0 1) i * n 0 i +
           Y 0 i * fderiv ℝ n 0 (Pi.single 0 1) i) 0 := by
        intro i
        have hYi := hasDerivAt_comp_single Y 0 hY i
        have hni := hasDerivAt_comp_single n 0 hn i
        simpa [zero_smul] using hYi.fun_mul hni
      exact HasDerivAt.fun_sum fun i _ => h0 i
    have hzero : HasDerivAt
        (fun t : ℝ => ∑ i : Fin 3, Y (t • Pi.single 0 1) i * n (t • Pi.single 0 1) i) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_small 0] with t ht
      exact hYn _ ht
    have heq := hsum.unique hzero
    simp only [Fin.sum_univ_three, hY0, hn0, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)] at heq
    linarith
  -- Step 3: Differentiate 0-th coordinate of H(t e₁) n(t e₁) = μ(t e₁) n(t e₁) at t = 0
  have hdn10 : fderiv ℝ n 0 (Pi.single 1 1) 0 = 1 / 2 := by
    have hlhs : HasDerivAt
        (fun t : ℝ => -n (t • Pi.single 1 1) 0 + t * n (t • Pi.single 1 1) 2)
        (-fderiv ℝ n 0 (Pi.single 1 1) 0 + (1 * n 0 2 + 0 * fderiv ℝ n 0 (Pi.single 1 1) 2)) 0 := by
      have h0 := (hasDerivAt_comp_single n 1 hn 0).fun_neg
      have h2 := (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_comp_single n 1 hn 2)
      simpa [zero_smul] using h0.fun_add h2
    have hrhs : HasDerivAt
        (fun t : ℝ => μ (t • Pi.single 1 1) * n (t • Pi.single 1 1) 0)
        (fderiv ℝ μ 0 (Pi.single 1 1) * n 0 0 + μ 0 * fderiv ℝ n 0 (Pi.single 1 1) 0) 0 := by
      simpa [zero_smul] using (hasDerivAt_scalar_comp_single μ 1 hμ).fun_mul
        (hasDerivAt_comp_single n 1 hn 0)
    have heq_fn : (fun t : ℝ => -n (t • Pi.single 1 1) 0 + t * n (t • Pi.single 1 1) 2) =ᶠ[nhds 0]
        (fun t : ℝ => μ (t • Pi.single 1 1) * n (t • Pi.single 1 1) 0) := by
      filter_upwards [eventually_small 1] with t ht
      have h := congr_fun (heig _ ht) 0
      simp [hessianF, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
      linarith
    have heq := (hlhs.congr_of_eventuallyEq heq_fn.symm).unique hrhs
    simp only [hn0, hμ0, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2)] at heq
    linarith
  -- Step 4: Differentiate 1-st coordinate of H(t e₀) n(t e₀) = μ(t e₀) n(t e₀) at t = 0
  have hdn01 : fderiv ℝ n 0 (Pi.single 0 1) 1 = 1 / 3 := by
    have hlhs : HasDerivAt
        (fun t : ℝ => (-2 : ℝ) * n (t • Pi.single 0 1) 1 + t * n (t • Pi.single 0 1) 2)
        ((-2 : ℝ) * fderiv ℝ n 0 (Pi.single 0 1) 1 +
          (1 * n 0 2 + 0 * fderiv ℝ n 0 (Pi.single 0 1) 2)) 0 := by
      have h1 := (hasDerivAt_comp_single n 0 hn 1).const_mul (-2 : ℝ)
      have h2 := (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_comp_single n 0 hn 2)
      simpa [zero_smul] using h1.fun_add h2
    have hrhs : HasDerivAt
        (fun t : ℝ => μ (t • Pi.single 0 1) * n (t • Pi.single 0 1) 1)
        (fderiv ℝ μ 0 (Pi.single 0 1) * n 0 1 + μ 0 * fderiv ℝ n 0 (Pi.single 0 1) 1) 0 := by
      simpa [zero_smul] using (hasDerivAt_scalar_comp_single μ 0 hμ).fun_mul
        (hasDerivAt_comp_single n 0 hn 1)
    have heq_fn : (fun t : ℝ => (-2 : ℝ) * n (t • Pi.single 0 1) 1 + t * n (t • Pi.single 0 1) 2)
        =ᶠ[nhds 0] (fun t : ℝ => μ (t • Pi.single 0 1) * n (t • Pi.single 0 1) 1) := by
      filter_upwards [eventually_small 0] with t ht
      have h := congr_fun (heig _ ht) 1
      simp [hessianF, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
      linarith
    have heq := (hlhs.congr_of_eventuallyEq heq_fn.symm).unique hrhs
    simp only [hn0, hμ0, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)] at heq
    linarith
  -- Step 5: Combine
  simp only [lieBracketAtZero, Pi.sub_apply, hX0, hY0]
  linarith
