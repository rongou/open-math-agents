import OMAStatements.S_mo_463618

namespace OMA_Disproof_463618

noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def xVal (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ) ^ 2

noncomputable def center (n : ℕ) : ℝ := (xVal n)⁻¹

noncomputable def rad (n : ℕ) : ℝ := (xVal n * (xVal n + 1))⁻¹

noncomputable def term (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.exp (-(n : ℝ)) * bump ((x - center n) / rad n) : ℝ) : ℂ)

noncomputable def counterF (x : ℝ) : ℂ := ∑' n : ℕ, term n x

private lemma xVal_pos (n : ℕ) : 0 < xVal n := by
  unfold xVal
  positivity

private lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  have h := xVal_pos n
  positivity

private lemma bump_zero_of_abs (u : ℝ) (hu : 1 / 2 ≤ |u|) : bump u = 0 := by
  apply bump.zero_of_le_dist
  simpa [bump, Real.dist_eq] using hu

private lemma bump_at_zero : bump 0 = 1 := by
  apply bump.one_of_mem_closedBall
  simp [bump]

private lemma term_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (term n) := by
  unfold term
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x - center n) / rad n) :=
    (contDiff_id.sub contDiff_const).div_const (rad n)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.exp (-(n : ℝ)) * bump ((x - center n) / rad n)) :=
    contDiff_const.mul (bump.contDiff.comp h1)
  exact Complex.ofRealCLM.contDiff.comp h2

private lemma summable_exp_mul_pow (k : ℕ) :
    Summable (fun n : ℕ => Real.exp (-(n : ℝ)) * ((xVal n * (xVal n + 1)) ^ k)) := by
  have hpoly : ∀ n : ℕ, xVal n * (xVal n + 1) ≤ 2 * ((n + 2 : ℕ) : ℝ) ^ 4 := by
    intro n
    unfold xVal
    have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      nlinarith
    nlinarith
  have hle : ∀ n : ℕ,
      Real.exp (-(n : ℝ)) * (xVal n * (xVal n + 1)) ^ k ≤
        2 ^ k * (((n + 2 : ℕ) : ℝ) ^ (4 * k) * (Real.exp (-1)) ^ n) := by
    intro n
    have h1 : (xVal n * (xVal n + 1)) ^ k ≤ (2 * ((n + 2 : ℕ) : ℝ) ^ 4) ^ k :=
      pow_le_pow_left₀ (by have := xVal_pos n; positivity) (hpoly n) k
    have h2 : (2 * ((n + 2 : ℕ) : ℝ) ^ 4) ^ k = 2 ^ k * ((n + 2 : ℕ) : ℝ) ^ (4 * k) := by
      rw [mul_pow, ← pow_mul]
    have h3 : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h3]
    have hexp : 0 ≤ (Real.exp (-1)) ^ n := by positivity
    nlinarith
  have hsum_shift : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (4 * k) * (Real.exp (-1)) ^ n) := by
    have hbase : Summable (fun m : ℕ => (m : ℝ) ^ (4 * k) * (Real.exp (-1)) ^ m) := by
      apply summable_pow_mul_geometric_of_norm_lt_one (4 * k)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (4 * k) * (Real.exp (-1)) ^ (n + 2)) :=
      (summable_nat_add_iff 2).mpr hbase
    have h3 : Summable (fun n : ℕ => (Real.exp (-1)) ^ 2 * (((n + 2 : ℕ) : ℝ) ^ (4 * k) * (Real.exp (-1)) ^ n)) := by
      convert h2 using 1
      ext n
      ring
    exact (summable_mul_left_iff (by positivity)).mp h3
  exact Summable.of_nonneg_of_le (fun n => by have := xVal_pos n; positivity) hle
    (hsum_shift.mul_left (2 ^ k))

private lemma counterF_contDiff : ContDiff ℝ (⊤ : ℕ∞) counterF := by
  have hbound : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ‖iteratedFDeriv ℝ k (bump : ℝ → ℝ) u‖ ≤ B := by
    intro k
    have hcont : Continuous (iteratedFDeriv ℝ k (bump : ℝ → ℝ)) :=
      bump.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    have hsupp : HasCompactSupport (iteratedFDeriv ℝ k (bump : ℝ → ℝ)) :=
      bump.hasCompactSupport.iteratedFDeriv k
    obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous hcont
    exact ⟨max B 0, le_max_right _ _, fun u => (hB u).trans (le_max_left _ _)⟩
  choose B hB_nonneg hB using hbound
  refine contDiff_tsum (v := fun k (n : ℕ) => Real.exp (-(n : ℝ)) * (xVal n * (xVal n + 1)) ^ k * B k)
    (fun (n : ℕ) => term_contDiff n) ?_ ?_
  · intro k _
    exact (summable_exp_mul_pow k).mul_right (B k)
  · intro k n x _
    have hcomp : term n = fun y => Complex.ofRealCLM (Real.exp (-(n : ℝ)) • (bump : ℝ → ℝ) ((rad n)⁻¹ • y + (-(center n / rad n)))) := by
      ext y
      simp only [term, Complex.ofRealCLM_apply, smul_eq_mul]
      congr 2
      ring
    rw [hcomp]
    have haff_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (bump : ℝ → ℝ) ((rad n)⁻¹ • y + (-(center n / rad n)))) :=
      bump.contDiff.comp ((contDiff_const_smul (rad n)⁻¹).add contDiff_const)
    have h1 : ‖iteratedFDeriv ℝ k (fun y => Complex.ofRealCLM (Real.exp (-(n : ℝ)) • (bump : ℝ → ℝ) ((rad n)⁻¹ • y + (-(center n / rad n))))) x‖
        ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ k (fun y => Real.exp (-(n : ℝ)) • (bump : ℝ → ℝ) ((rad n)⁻¹ • y + (-(center n / rad n)))) x‖ := by
      exact Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
        ((contDiff_const_smul (Real.exp (-(n : ℝ)))).comp haff_cd).contDiffAt
        (by exact_mod_cast le_top)
    have h2 : ‖Complex.ofRealCLM‖ ≤ 1 := by
      rw [ContinuousLinearMap.opNorm_le_iff (by norm_num)]
      intro r
      simp
    have h3 : ‖iteratedFDeriv ℝ k (fun y => Real.exp (-(n : ℝ)) • (bump : ℝ → ℝ) ((rad n)⁻¹ • y + (-(center n / rad n)))) x‖
        = Real.exp (-(n : ℝ)) * ‖iteratedFDeriv ℝ k (fun y => (bump : ℝ → ℝ) ((rad n)⁻¹ • y + (-(center n / rad n)))) x‖ := by
      change ‖iteratedFDeriv ℝ k (Real.exp (-(n : ℝ)) • (fun y : ℝ => (bump : ℝ → ℝ) ((rad n)⁻¹ • y + (-(center n / rad n))))) x‖ = _
      rw [iteratedFDeriv_const_smul_apply (haff_cd.contDiffAt.of_le (by exact_mod_cast le_top)),
        norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h4 : ‖iteratedFDeriv ℝ k (fun y => (bump : ℝ → ℝ) ((rad n)⁻¹ • y + (-(center n / rad n)))) x‖
        ≤ ((rad n)⁻¹) ^ k * ‖iteratedFDeriv ℝ k (bump : ℝ → ℝ) ((rad n)⁻¹ • x + (-(center n / rad n)))‖ := by
      let g : ℝ →L[ℝ] ℝ := (rad n)⁻¹ • ContinuousLinearMap.id ℝ ℝ
      have haff : (fun y : ℝ => (bump : ℝ → ℝ) ((rad n)⁻¹ • y + (-(center n / rad n)))) =
          (fun y : ℝ => (bump : ℝ → ℝ) (y + (-(center n / rad n)))) ∘ g := rfl
      have hg : ‖g‖ ≤ (rad n)⁻¹ := by
        rw [ContinuousLinearMap.opNorm_le_iff (inv_nonneg.mpr (rad_pos n).le)]
        intro y
        simp [g, abs_of_pos (rad_pos n)]
      have hcomp_r := g.iteratedFDeriv_comp_right (f := fun y : ℝ => (bump : ℝ → ℝ) (y + (-(center n / rad n))))
        (bump.contDiff.comp (contDiff_id.add contDiff_const)) x (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      rw [haff, hcomp_r]
      have hle : ‖(iteratedFDeriv ℝ k (fun y : ℝ => (bump : ℝ → ℝ) (y + (-(center n / rad n)))) (g x)).compContinuousLinearMap (fun _ => g)‖ ≤
          ‖iteratedFDeriv ℝ k (fun y : ℝ => (bump : ℝ → ℝ) (y + (-(center n / rad n)))) (g x)‖ * ‖g‖ ^ k := by
        simpa [Finset.prod_const] using
          (iteratedFDeriv ℝ k (fun y : ℝ => (bump : ℝ → ℝ) (y + (-(center n / rad n)))) (g x)).norm_compContinuousLinearMap_le (fun _ => g)
      calc ‖(iteratedFDeriv ℝ k (fun y : ℝ => (bump : ℝ → ℝ) (y + (-(center n / rad n)))) (g x)).compContinuousLinearMap (fun _ => g)‖
          ≤ ‖iteratedFDeriv ℝ k (fun y : ℝ => (bump : ℝ → ℝ) (y + (-(center n / rad n)))) (g x)‖ * ‖g‖ ^ k := hle
        _ = ‖iteratedFDeriv ℝ k (bump : ℝ → ℝ) ((rad n)⁻¹ • x + (-(center n / rad n)))‖ * ‖g‖ ^ k := by
            rw [iteratedFDeriv_comp_add_right]
            rfl
        _ ≤ ‖iteratedFDeriv ℝ k (bump : ℝ → ℝ) ((rad n)⁻¹ • x + (-(center n / rad n)))‖ * ((rad n)⁻¹) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg k) (norm_nonneg _)
        _ = ((rad n)⁻¹) ^ k * ‖iteratedFDeriv ℝ k (bump : ℝ → ℝ) ((rad n)⁻¹ • x + (-(center n / rad n)))‖ :=
            mul_comm _ _
    have hrad : (rad n)⁻¹ = xVal n * (xVal n + 1) := inv_inv _
    calc ‖iteratedFDeriv ℝ k _ x‖
        ≤ 1 * (Real.exp (-(n : ℝ)) * (((rad n)⁻¹) ^ k * ‖iteratedFDeriv ℝ k (bump : ℝ → ℝ) ((rad n)⁻¹ • x + (-(center n / rad n)))‖)) := by
          have h12 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          rw [h3] at h12
          exact h12.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg _)) (by norm_num))
      _ ≤ Real.exp (-(n : ℝ)) * (xVal n * (xVal n + 1)) ^ k * B k := by
          rw [one_mul, hrad, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB k _) (by have := xVal_pos n; positivity)) (Real.exp_nonneg _)

private lemma term_eq_zero_of_ne (n m j : ℕ) (hj : j ≤ n + 2) (hmn : m ≠ n) :
    term m ((xVal n + (j : ℝ))⁻¹) = 0 := by
  unfold term
  suffices h : bump (((xVal n + (j : ℝ))⁻¹ - center m) / rad m) = 0 by simp [h]
  apply bump_zero_of_abs
  have hr : 0 < rad m := rad_pos m
  rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
  have hxn : 0 < xVal n := xVal_pos n
  have hxm : 0 < xVal m := xVal_pos m
  have htj : 0 < xVal n + (j : ℝ) := by positivity
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · -- m < n: center m - (xVal n + j)⁻¹ ≥ rad m
    have hm1 : (m + 2 : ℝ) + 1 ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : m + 2 + 1 ≤ n + 2)
    have hxm_lt : xVal m + 1 < xVal n + (j : ℝ) := by
      unfold xVal
      push_cast
      have : (2 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      nlinarith
    have hdiff : rad m ≤ center m - (xVal n + (j : ℝ))⁻¹ := by
      unfold rad center
      have h1 : (xVal m + 1)⁻¹ ≥ (xVal n + (j : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (le_of_lt hxm_lt)
      have h2 : (xVal m)⁻¹ - (xVal m + 1)⁻¹ = (xVal m * (xVal m + 1))⁻¹ := by
        field_simp
        ring
      linarith
    have hle : 1 / 2 * rad m ≤ center m - (xVal n + (j : ℝ))⁻¹ := by linarith
    have habs : center m - (xVal n + (j : ℝ))⁻¹ ≤ |(xVal n + (j : ℝ))⁻¹ - center m| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  · -- m > n: (xVal n + j)⁻¹ - center m ≥ rad m
    have hn1 : (n + 2 : ℝ) + 1 ≤ (m + 2 : ℝ) := by exact_mod_cast (by omega : n + 2 + 1 ≤ m + 2)
    have htj_le : xVal n + (j : ℝ) ≤ xVal m - 1 := by
      unfold xVal
      push_cast
      have hjr : (j : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast hj
      have : (2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      nlinarith
    have hxm_ge2 : (2 : ℝ) ≤ xVal m := by
      unfold xVal
      push_cast
      have : (2 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      nlinarith
    have hdiff : rad m ≤ (xVal n + (j : ℝ))⁻¹ - center m := by
      unfold rad center
      have h1 : (xVal m - 1)⁻¹ ≤ (xVal n + (j : ℝ))⁻¹ :=
        inv_anti₀ htj htj_le
      have h2 : (xVal m * (xVal m + 1))⁻¹ ≤ (xVal m - 1)⁻¹ - (xVal m)⁻¹ := by
        have hsub : (xVal m - 1)⁻¹ - (xVal m)⁻¹ = ((xVal m - 1) * xVal m)⁻¹ := by
          have : xVal m - 1 ≠ 0 := by linarith
          field_simp
          ring
        rw [hsub]
        apply inv_anti₀ (by nlinarith)
        nlinarith
      linarith
    have hle : 1 / 2 * rad m ≤ (xVal n + (j : ℝ))⁻¹ - center m := by linarith
    exact hle.trans (le_abs_self _)

private lemma counterF_at_zero (n : ℕ) :
    counterF ((xVal n)⁻¹) = (Real.exp (-(n : ℝ)) : ℂ) := by
  unfold counterF
  rw [tsum_eq_single n]
  · simp [term, center, bump_at_zero]
  · intro m hmn
    simpa using term_eq_zero_of_ne n m 0 (Nat.zero_le _) hmn

private lemma counterF_at_pos (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 2) :
    counterF ((xVal n + (j : ℝ))⁻¹) = 0 := by
  unfold counterF
  have hall : ∀ m : ℕ, term m ((xVal n + (j : ℝ))⁻¹) = 0 := by
    intro m
    by_cases hmn : m = n
    · subst hmn
      unfold term
      suffices h : bump (((xVal m + (j : ℝ))⁻¹ - center m) / rad m) = 0 by simp [h]
      apply bump_zero_of_abs
      have hr : 0 < rad m := rad_pos m
      have hxm : 0 < xVal m := xVal_pos m
      rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
      have hdiff : rad m ≤ center m - (xVal m + (j : ℝ))⁻¹ := by
        unfold rad center
        have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have h1 : (xVal m + (j : ℝ))⁻¹ ≤ (xVal m + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        have h2 : (xVal m)⁻¹ - (xVal m + 1)⁻¹ = (xVal m * (xVal m + 1))⁻¹ := by
          field_simp
          ring
        linarith
      have habs : center m - (xVal m + (j : ℝ))⁻¹ ≤ |(xVal m + (j : ℝ))⁻¹ - center m| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
    · exact term_eq_zero_of_ne n m j hj2 hmn
  simp [hall]

private lemma pow_mul_exp_neg_le (s t : ℝ) (k : ℕ) (hs : 0 ≤ s) (ht : 0 < t) (hk : 0 < k) :
    s ^ k * Real.exp (-(s * t)) ≤ ((k : ℝ) / t) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : s * t / (k : ℝ) ≤ Real.exp (s * t / (k : ℝ)) := by
    have := Real.add_one_le_exp (s * t / (k : ℝ))
    linarith
  have h2 : (s * t / (k : ℝ)) ^ k ≤ (Real.exp (s * t / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  rw [← Real.exp_nat_mul] at h2
  have h3 : (k : ℝ) * (s * t / (k : ℝ)) = s * t := by field_simp
  rw [h3] at h2
  have h4 : s ^ k * (t / (k : ℝ)) ^ k ≤ Real.exp (s * t) := by
    convert h2 using 1
    rw [← mul_pow]
    congr 1
    ring
  have h5 : s ^ k * Real.exp (-(s * t)) * (t / (k : ℝ)) ^ k ≤ 1 := by
    rw [Real.exp_neg]
    calc s ^ k * (Real.exp (s * t))⁻¹ * (t / (k : ℝ)) ^ k
        = (s ^ k * (t / (k : ℝ)) ^ k) * (Real.exp (s * t))⁻¹ := by ring
      _ ≤ Real.exp (s * t) * (Real.exp (s * t))⁻¹ :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
  have htk : 0 < (t / (k : ℝ)) ^ k := by positivity
  calc s ^ k * Real.exp (-(s * t))
      ≤ 1 / (t / (k : ℝ)) ^ k := (le_div_iff₀ htk).mpr h5
    _ = ((k : ℝ) / t) ^ k := by
        rw [one_div, ← inv_pow, inv_div]

theorem disproof_aux : ¬ (∀ f : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f →
    ∃ (a : ℝ → ℂ) (ε : ℝ), ContDiff ℝ (⊤ : ℕ∞) a ∧ 0 < ε ∧
      ∃ C > 0, ∃ δ > 0, ∀ x : ℝ, 0 < x → x < δ →
        ‖f x - (x : ℂ)⁻¹ *
          intervalIntegral (fun s : ℝ => Complex.exp (-((s / x : ℝ) : ℂ)) * a s)
            0 1 MeasureTheory.volume‖ ≤ C * Real.exp (-ε / x)) := by
  intro hmain
  obtain ⟨a, ε, ha, hε, C, hC, δ, hδ, happrox⟩ := hmain counterF counterF_contDiff
  -- Bound ‖a s‖ on [0, 1]
  have ha_cont : Continuous a := ha.continuous
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont.continuousOn
  set M : ℝ := max M0 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖a s‖ ≤ M := fun s hs => (hM0 s hs).trans (le_max_left _ _)
  -- Define L(u) = ∫_0^1 exp(-s * u) * a(s) ds
  let L : ℝ → ℂ := fun u =>
    intervalIntegral (fun s : ℝ => Complex.exp (-((s * u : ℝ) : ℂ)) * a s) 0 1 MeasureTheory.volume
  -- For any n with (xVal n)⁻¹ < δ, derive the key inequality
  have hineq : ∀ n : ℕ, (xVal n)⁻¹ < δ →
      Real.exp (-(n : ℝ)) / xVal n ≤
        M * ((n + 2 : ℝ)⁻¹) ^ (n + 2) + C * (2 : ℝ) ^ (n + 2) * Real.exp (-ε * xVal n) := by
    intro n hnδ
    set N : ℕ := n + 2
    set t : ℝ := xVal n
    have ht_pos : 0 < t := xVal_pos n
    have ht_ge1 : (1 : ℝ) ≤ t := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      change (1 : ℝ) ≤ (N : ℝ) ^ 2
      nlinarith
    -- For each j ≤ N, bound ‖(t + j)⁻¹ * counterF((t + j)⁻¹) - L(t + j)‖
    have herr : ∀ j ∈ Finset.range (N + 1),
        ‖((t + (j : ℝ) : ℝ) : ℂ)⁻¹ * counterF ((t + (j : ℝ))⁻¹) - L (t + (j : ℝ))‖ ≤
          C * Real.exp (-ε * t) := by
      intro j _
      set x : ℝ := (t + (j : ℝ))⁻¹
      have htj_pos : 0 < t + (j : ℝ) := by positivity
      have htj_ge1 : 1 ≤ t + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hx_pos : 0 < x := inv_pos.mpr htj_pos
      have hx_lt : x < δ := by
        have : x ≤ t⁻¹ := inv_anti₀ ht_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
        linarith
      have h1 := happrox x hx_pos hx_lt
      have hL_eq : intervalIntegral (fun s : ℝ => Complex.exp (-((s / x : ℝ) : ℂ)) * a s) 0 1 MeasureTheory.volume =
          L (t + (j : ℝ)) := by
        congr 1
        ext s
        simp [x, div_inv_eq_mul]
      rw [hL_eq] at h1
      have hdiv : ((t + (j : ℝ) : ℝ) : ℂ)⁻¹ * counterF x - L (t + (j : ℝ)) =
          ((t + (j : ℝ) : ℝ) : ℂ)⁻¹ * (counterF x - (x : ℂ)⁻¹ * L (t + (j : ℝ))) := by
        have hne : ((t + (j : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast htj_pos.ne'
        have hxinv : (x : ℂ)⁻¹ = ((t + (j : ℝ) : ℝ) : ℂ) := by
          simp [x]
        rw [hxinv, mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rw [hdiv, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg htj_pos.le]
      have hinv_le1 : (t + (j : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htj_ge1
      have hexp_le : Real.exp (-ε / x) ≤ Real.exp (-ε * t) := by
        apply Real.exp_le_exp.mpr
        have : -ε / x = -ε * (t + (j : ℝ)) := by simp [x, div_inv_eq_mul]
        rw [this]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      calc (t + (j : ℝ))⁻¹ * ‖counterF x - (x : ℂ)⁻¹ * L (t + (j : ℝ))‖
          ≤ 1 * (C * Real.exp (-ε / x)) := mul_le_mul hinv_le1 h1 (norm_nonneg _) (by positivity)
        _ ≤ C * Real.exp (-ε * t) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp_le hC.le
    -- Alternating binomial sum of F(t + j) equals (t : ℂ)⁻¹ * counterF(t⁻¹)
    let w : ℕ → ℂ := fun j => (-1 : ℂ) ^ j * (Nat.choose N j : ℂ)
    have hsumF : ∑ j ∈ Finset.range (N + 1), w j * (((t + (j : ℝ) : ℝ) : ℂ)⁻¹ * counterF ((t + (j : ℝ))⁻¹)) =
        ((t : ℝ) : ℂ)⁻¹ * (Real.exp (-(n : ℝ)) : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · simp only [w, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
          Nat.cast_zero, add_zero]
        rw [show t = xVal n from rfl, counterF_at_zero n]
      · intro j hj hne
        have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hne
        have hj2 : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show t = xVal n from rfl, counterF_at_pos n j hj1 hj2]
        simp
      · intro h0
        exfalso
        exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    -- Alternating binomial sum of L(t + j)
    have hsumL : ‖∑ j ∈ Finset.range (N + 1), w j * L (t + (j : ℝ))‖ ≤ M * ((N : ℝ)⁻¹) ^ N := by
      have hint : ∀ j ∈ Finset.range (N + 1),
          IntervalIntegrable (fun s : ℝ => w j * (Complex.exp (-((s * (t + (j : ℝ)) : ℝ) : ℂ)) * a s))
            MeasureTheory.volume 0 1 := by
        intro j _
        apply Continuous.intervalIntegrable
        fun_prop
      have heq1 : ∑ j ∈ Finset.range (N + 1), w j * L (t + (j : ℝ)) =
          intervalIntegral (fun s : ℝ => ∑ j ∈ Finset.range (N + 1),
            w j * (Complex.exp (-((s * (t + (j : ℝ)) : ℝ) : ℂ)) * a s)) 0 1 MeasureTheory.volume := by
        rw [intervalIntegral.integral_finsetSum hint]
        congr 1
        ext j
        exact (intervalIntegral.integral_const_mul (w j) _).symm
      rw [heq1]
      have hintegrand : ∀ s : ℝ,
          ∑ j ∈ Finset.range (N + 1), w j * (Complex.exp (-((s * (t + (j : ℝ)) : ℝ) : ℂ)) * a s) =
            Complex.exp (-((s * t : ℝ) : ℂ)) * (1 - Complex.exp (-((s : ℝ) : ℂ))) ^ N * a s := by
        intro s
        have hbin : (1 - Complex.exp (-((s : ℝ) : ℂ))) ^ N =
            ∑ j ∈ Finset.range (N + 1), w j * Complex.exp (-((s * (j : ℝ) : ℝ) : ℂ)) := by
          rw [sub_eq_add_neg, add_comm, add_pow]
          congr 1
          ext j
          simp only [w, one_pow, mul_one]
          rw [neg_pow, ← Complex.exp_nat_mul]
          push_cast
          ring_nf
        rw [hbin, Finset.mul_sum, Finset.sum_mul]
        congr 1
        ext j
        have hexp_mul : Complex.exp (-((s * t : ℝ) : ℂ)) * Complex.exp (-((s * (j : ℝ) : ℝ) : ℂ)) =
            Complex.exp (-((s * (t + (j : ℝ)) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc w j * (Complex.exp (-((s * (t + (j : ℝ)) : ℝ) : ℂ)) * a s)
            = w j * ((Complex.exp (-((s * t : ℝ) : ℂ)) * Complex.exp (-((s * (j : ℝ) : ℝ) : ℂ))) * a s) := by rw [hexp_mul]
          _ = Complex.exp (-((s * t : ℝ) : ℂ)) * (w j * Complex.exp (-((s * (j : ℝ) : ℝ) : ℂ))) * a s := by ring
      simp_rw [hintegrand]
      have hbound_int : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖Complex.exp (-((s * t : ℝ) : ℂ)) * (1 - Complex.exp (-((s : ℝ) : ℂ))) ^ N * a s‖ ≤
            M * ((N : ℝ)⁻¹) ^ N := by
        intro s hs
        rw [norm_mul, norm_mul, norm_pow]
        have h1 : ‖Complex.exp (-((s * t : ℝ) : ℂ))‖ = Real.exp (-(s * t)) := by
          rw [show -((s * t : ℝ) : ℂ) = ((-(s * t) : ℝ) : ℂ) by push_cast; ring]
          rw [Complex.norm_exp_ofReal]
        have h2 : ‖1 - Complex.exp (-((s : ℝ) : ℂ))‖ ≤ s := by
          rw [show (1 : ℂ) - Complex.exp (-((s : ℝ) : ℂ)) = ((1 - Real.exp (-s) : ℝ) : ℂ) by
            rw [show -((s : ℝ) : ℂ) = ((-s : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
            push_cast; ring]
          rw [Complex.norm_real, Real.norm_of_nonneg (by
            have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
            linarith)]
          have := Real.add_one_le_exp (-s)
          linarith
        rw [h1]
        have hpow : ‖1 - Complex.exp (-((s : ℝ) : ℂ))‖ ^ N ≤ s ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) h2 N
        have h3 := pow_mul_exp_neg_le s t N hs.1 ht_pos (by omega : 0 < N)
        have hNt : (N : ℝ) / t = (N : ℝ)⁻¹ := by
          change (N : ℝ) / (N : ℝ) ^ 2 = (N : ℝ)⁻¹
          have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
          field_simp
        rw [hNt] at h3
        calc Real.exp (-(s * t)) * ‖1 - Complex.exp (-((s : ℝ) : ℂ))‖ ^ N * ‖a s‖
            ≤ (s ^ N * Real.exp (-(s * t))) * M := by
              have : Real.exp (-(s * t)) * ‖1 - Complex.exp (-((s : ℝ) : ℂ))‖ ^ N ≤
                  s ^ N * Real.exp (-(s * t)) := by
                rw [mul_comm (s ^ N)]
                exact mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
              exact mul_le_mul this (hM s hs) (norm_nonneg _) (mul_nonneg (pow_nonneg hs.1 N) (Real.exp_nonneg _))
          _ ≤ ((N : ℝ)⁻¹) ^ N * M := mul_le_mul_of_nonneg_right h3 hM_nonneg
          _ = M * ((N : ℝ)⁻¹) ^ N := mul_comm _ _
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := M * ((N : ℝ)⁻¹) ^ N) (fun s hs => by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
          exact hbound_int s ⟨hs.1.le, hs.2⟩)
      simpa using hnorm_int
    -- Triangle inequality
    have hnormF : ‖((t : ℝ) : ℂ)⁻¹ * (Real.exp (-(n : ℝ)) : ℂ)‖ = Real.exp (-(n : ℝ)) / t := by
      rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg (Real.exp_nonneg _), div_eq_inv_mul]
    have hdiff_sum : ‖∑ j ∈ Finset.range (N + 1), w j * (((t + (j : ℝ) : ℝ) : ℂ)⁻¹ * counterF ((t + (j : ℝ))⁻¹)) -
        ∑ j ∈ Finset.range (N + 1), w j * L (t + (j : ℝ))‖ ≤ C * (2 : ℝ) ^ N * Real.exp (-ε * t) := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ j ∈ Finset.range (N + 1), (w j * (((t + (j : ℝ) : ℝ) : ℂ)⁻¹ * counterF ((t + (j : ℝ))⁻¹)) - w j * L (t + (j : ℝ)))‖
          ≤ ∑ j ∈ Finset.range (N + 1), ‖w j * (((t + (j : ℝ) : ℝ) : ℂ)⁻¹ * counterF ((t + (j : ℝ))⁻¹) - L (t + (j : ℝ)))‖ := by
            refine (norm_sum_le _ _).trans_eq ?_
            congr 1; ext j; rw [mul_sub]
        _ ≤ ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * (C * Real.exp (-ε * t)) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [norm_mul]
            have hw : ‖w j‖ = (Nat.choose N j : ℝ) := by
              simp [w, norm_pow]
            rw [hw]
            exact mul_le_mul_of_nonneg_left (herr j hj) (Nat.cast_nonneg _)
        _ = (∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ)) * (C * Real.exp (-ε * t)) := by
            rw [← Finset.sum_mul]
        _ = (2 : ℝ) ^ N * (C * Real.exp (-ε * t)) := by
            congr 1
            exact_mod_cast Nat.sum_range_choose N
        _ = C * (2 : ℝ) ^ N * Real.exp (-ε * t) := by ring
    have htri : ‖∑ j ∈ Finset.range (N + 1), w j * (((t + (j : ℝ) : ℝ) : ℂ)⁻¹ * counterF ((t + (j : ℝ))⁻¹))‖ ≤
        ‖∑ j ∈ Finset.range (N + 1), w j * L (t + (j : ℝ))‖ +
        ‖∑ j ∈ Finset.range (N + 1), w j * (((t + (j : ℝ) : ℝ) : ℂ)⁻¹ * counterF ((t + (j : ℝ))⁻¹)) -
          ∑ j ∈ Finset.range (N + 1), w j * L (t + (j : ℝ))‖ := by
      have := norm_add_le
        (∑ j ∈ Finset.range (N + 1), w j * L (t + (j : ℝ)))
        (∑ j ∈ Finset.range (N + 1), w j * (((t + (j : ℝ) : ℝ) : ℂ)⁻¹ * counterF ((t + (j : ℝ))⁻¹)) -
          ∑ j ∈ Finset.range (N + 1), w j * L (t + (j : ℝ)))
      simpa [add_sub_cancel] using this
    rw [hsumF, hnormF] at htri
    rw [hsumF] at hdiff_sum
    have hNcast : ((N : ℝ)⁻¹) ^ N = ((n + 2 : ℝ)⁻¹) ^ (n + 2) := by
      simp [N]
    rw [hNcast] at hsumL
    linarith
  -- Now take n → ∞ to get a contradiction!
  -- Multiply by xVal n * Real.exp (n : ℝ) = (N : ℝ)^2 * Real.exp (N - 2)
  have htend1 : Filter.Tendsto (fun n : ℕ => M * (xVal n * (Real.exp (n : ℝ) * ((n + 2 : ℝ)⁻¹) ^ (n + 2))))
      Filter.atTop (nhds 0) := by
    have hle : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ M * (xVal n * (Real.exp (n : ℝ) * ((n + 2 : ℝ)⁻¹) ^ (n + 2))) ∧
        M * (xVal n * (Real.exp (n : ℝ) * ((n + 2 : ℝ)⁻¹) ^ (n + 2))) ≤
          M * (((n + 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (n + 2)) := by
      filter_upwards [Filter.eventually_ge_atTop 6] with n hn
      refine ⟨by have := xVal_pos n; positivity, ?_⟩
      apply mul_le_mul_of_nonneg_left _ hM_nonneg
      unfold xVal
      push_cast
      have hN : (6 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : 6 ≤ n + 2)
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hratio : Real.exp 1 * ((n + 2 : ℝ)⁻¹) ≤ 1 / 2 := by
        rw [mul_inv_le_iff₀ (by linarith)]
        linarith
      have hpow : Real.exp (n : ℝ) * ((n + 2 : ℝ)⁻¹) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 2) := by
        have h1 : Real.exp (n : ℝ) ≤ Real.exp ((n + 2 : ℕ) : ℝ) :=
          Real.exp_le_exp.mpr (by push_cast; linarith)
        have h2 : Real.exp ((n + 2 : ℕ) : ℝ) = (Real.exp 1) ^ (n + 2) := by
          rw [← Real.exp_nat_mul, mul_one]
        calc Real.exp (n : ℝ) * ((n + 2 : ℝ)⁻¹) ^ (n + 2)
            ≤ (Real.exp 1) ^ (n + 2) * ((n + 2 : ℝ)⁻¹) ^ (n + 2) :=
              mul_le_mul_of_nonneg_right (h1.trans_eq h2) (by positivity)
          _ = (Real.exp 1 * (n + 2 : ℝ)⁻¹) ^ (n + 2) := by rw [← mul_pow]
          _ ≤ (1 / 2 : ℝ) ^ (n + 2) := pow_le_pow_left₀ (by positivity) hratio (n + 2)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have h0 : Filter.Tendsto (fun n : ℕ => M * (((n + 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (n + 2)))
        Filter.atTop (nhds 0) := by
      have hbase : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num) (by norm_num)
      have hshift : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n + 2))
          Filter.atTop (nhds 0) := hbase.comp (Filter.tendsto_add_atTop_nat 2)
      simpa using hshift.const_mul M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
  have htend2 : Filter.Tendsto (fun n : ℕ => C * (xVal n * (Real.exp (n : ℝ) * ((2 : ℝ) ^ (n + 2) * Real.exp (-ε * xVal n)))))
      Filter.atTop (nhds 0) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
    have hle : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ C * (xVal n * (Real.exp (n : ℝ) * ((2 : ℝ) ^ (n + 2) * Real.exp (-ε * xVal n)))) ∧
        C * (xVal n * (Real.exp (n : ℝ) * ((2 : ℝ) ^ (n + 2) * Real.exp (-ε * xVal n)))) ≤
          C * (((n + 2 : ℝ) ^ 2) * (Real.exp (-1)) ^ (n + 2)) := by
      filter_upwards [Filter.eventually_ge_atTop K] with n hn
      refine ⟨by have := xVal_pos n; positivity, ?_⟩
      apply mul_le_mul_of_nonneg_left _ hC.le
      unfold xVal
      push_cast
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hN_ge : (4 / ε : ℝ) < (n + 2 : ℝ) := by
        have : (K : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : K ≤ n + 2)
        linarith
      have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2pow : (2 : ℝ) ^ (n + 2) ≤ Real.exp ((n + 2 : ℕ) : ℝ) := by
        calc (2 : ℝ) ^ (n + 2) ≤ (Real.exp 1) ^ (n + 2) := pow_le_pow_left₀ (by norm_num) h2le _
          _ = Real.exp ((n + 2 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hprod : Real.exp (n : ℝ) * ((2 : ℝ) ^ (n + 2) * Real.exp (-ε * ((n + 2 : ℕ) : ℝ) ^ 2)) ≤
          Real.exp (-((n + 2 : ℕ) : ℝ)) := by
        calc Real.exp (n : ℝ) * ((2 : ℝ) ^ (n + 2) * Real.exp (-ε * ((n + 2 : ℕ) : ℝ) ^ 2))
            ≤ Real.exp ((n + 2 : ℕ) : ℝ) * (Real.exp ((n + 2 : ℕ) : ℝ) * Real.exp (-ε * ((n + 2 : ℕ) : ℝ) ^ 2)) := by
              apply mul_le_mul (Real.exp_le_exp.mpr (by push_cast; linarith))
                (mul_le_mul_of_nonneg_right h2pow (Real.exp_nonneg _)) (by positivity) (Real.exp_nonneg _)
          _ = Real.exp (2 * ((n + 2 : ℕ) : ℝ) - ε * ((n + 2 : ℕ) : ℝ) ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1; ring
          _ ≤ Real.exp (-((n + 2 : ℕ) : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hεN : (4 : ℝ) < ε * ((n + 2 : ℕ) : ℝ) := by
                have := (div_lt_iff₀ hε).mp hN_ge
                push_cast at this ⊢
                linarith
              have hNpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
              nlinarith
      simpa [← Real.exp_nat_mul] using hprod
    have h0 : Filter.Tendsto (fun n : ℕ => C * (((n + 2 : ℝ) ^ 2) * (Real.exp (-1)) ^ (n + 2)))
        Filter.atTop (nhds 0) := by
      have hbase : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * (Real.exp (-1)) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 2 (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))
      have hshift : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ 2 * (Real.exp (-1)) ^ (n + 2))
          Filter.atTop (nhds 0) := hbase.comp (Filter.tendsto_add_atTop_nat 2)
      simpa using hshift.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
  have htend_sum : Filter.Tendsto (fun n : ℕ =>
      M * (xVal n * (Real.exp (n : ℝ) * ((n + 2 : ℝ)⁻¹) ^ (n + 2))) +
      C * (xVal n * (Real.exp (n : ℝ) * ((2 : ℝ) ^ (n + 2) * Real.exp (-ε * xVal n)))))
      Filter.atTop (nhds 0) := by
    simpa using htend1.add htend2
  have hev_lt : ∀ᶠ n : ℕ in Filter.atTop,
      M * (xVal n * (Real.exp (n : ℝ) * ((n + 2 : ℝ)⁻¹) ^ (n + 2))) +
      C * (xVal n * (Real.exp (n : ℝ) * ((2 : ℝ) ^ (n + 2) * Real.exp (-ε * xVal n)))) < 1 :=
    htend_sum.eventually (Iio_mem_nhds (by norm_num))
  have hev_δ : ∀ᶠ n : ℕ in Filter.atTop, (xVal n)⁻¹ < δ := by
    obtain ⟨K, hK⟩ := exists_nat_gt (δ⁻¹)
    filter_upwards [Filter.eventually_ge_atTop K] with n hn
    have h1 : δ⁻¹ < xVal n := by
      unfold xVal
      push_cast
      have hK' : (K : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : K ≤ n + 2)
      have h2 : (1 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      nlinarith
    exact (inv_lt_comm₀ (xVal_pos n) hδ).mpr h1
  obtain ⟨n, hnlt, hnδ⟩ := (hev_lt.and hev_δ).exists
  have hkey := hineq n hnδ
  have hmul : 1 ≤ M * (xVal n * (Real.exp (n : ℝ) * ((n + 2 : ℝ)⁻¹) ^ (n + 2))) +
      C * (xVal n * (Real.exp (n : ℝ) * ((2 : ℝ) ^ (n + 2) * Real.exp (-ε * xVal n)))) := by
    have hpos : 0 < xVal n * Real.exp (n : ℝ) := by have := xVal_pos n; positivity
    have h1 := mul_le_mul_of_nonneg_left hkey hpos.le
    have hlhs : xVal n * Real.exp (n : ℝ) * (Real.exp (-(n : ℝ)) / xVal n) = 1 := by
      have hxne : xVal n ≠ 0 := (xVal_pos n).ne'
      rw [Real.exp_neg]
      have hene : Real.exp (n : ℝ) ≠ 0 := Real.exp_ne_zero _
      field_simp
    rw [hlhs] at h1
    linarith
  linarith

end OMA_Disproof_463618

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463618.main) :=
  OMA_Disproof_463618.disproof_aux
