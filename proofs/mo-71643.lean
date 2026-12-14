import OMAStatements.S_mo_71643

open Filter Topology Complex
open OMA.S_mo_71643

namespace OMA.P_mo_71643

/-! ### Part 0: Basic helper lemmas -/

private lemma exp_two_I_nat_ne_one {k : ℕ} (hk : k ≠ 0) :
    Complex.exp (2 * Complex.I * (k : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨m, hm⟩
  have h1 : (k : ℂ) = (m : ℂ) * (Real.pi : ℂ) := by
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    apply mul_left_cancel₀ h2I
    calc
      2 * Complex.I * (k : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      _ = 2 * Complex.I * ((m : ℂ) * (Real.pi : ℂ)) := by ring
  have hreal : (k : ℝ) = (m : ℝ) * Real.pi := by
    exact_mod_cast h1
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hreal
    exact hk hreal
  refine irrational_pi ⟨(k : ℚ) / (m : ℚ), ?_⟩
  push_cast
  rw [hreal]
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  field_simp [hmR]

private lemma exp_two_I_mul_nat_sub_ne_one {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) :
    Complex.exp (2 * Complex.I * ((n₁ : ℂ) - (n₂ : ℂ))) ≠ 1 := by
  wlog hlt : n₂ < n₁ generalizing n₁ n₂
  · intro h
    have hlt' : n₁ < n₂ := lt_of_le_of_ne (not_lt.mp hlt) hne
    have hinv : Complex.exp (2 * Complex.I * ((n₂ : ℂ) - (n₁ : ℂ))) = 1 := by
      have : 2 * Complex.I * ((n₂ : ℂ) - (n₁ : ℂ)) = -(2 * Complex.I * ((n₁ : ℂ) - (n₂ : ℂ))) := by
        ring
      rw [this, Complex.exp_neg, h, inv_one]
    exact this hne.symm hlt' hinv
  · have hsub : (n₁ : ℂ) - (n₂ : ℂ) = ((n₁ - n₂ : ℕ) : ℂ) := by
      rw [Nat.cast_sub hlt.le]
    rw [hsub]
    exact exp_two_I_nat_ne_one (Nat.sub_ne_zero_of_lt hlt)

/-! ### Part 1: Divergence of the conventional q-digamma series at q = e^{2i} -/

private lemma not_summable_qDigammaTerm_two_I (z : ℂ) :
    ¬ Summable (qDigammaTerm (2 * Complex.I) z) := by
  intro hsum
  have htend : Tendsto (fun n : ℕ => ‖qDigammaTerm (2 * Complex.I) z n‖) atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  have hnorm_exp : ∀ n : ℕ, ‖Complex.exp (2 * Complex.I * ((n : ℂ) + z))‖ = Real.exp (-2 * z.im) := by
    intro n
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.add_re, Complex.add_im]
  set c : ℝ := Real.exp (-2 * z.im)
  have hc_pos : 0 < c := Real.exp_pos _
  have hbound : ∃ N : ℕ, ∀ n ≥ N, c / (1 + c) ≤ ‖qDigammaTerm (2 * Complex.I) z n‖ := by
    by_cases hex : ∃ n₀ : ℕ, 1 - Complex.exp (2 * Complex.I * ((n₀ : ℂ) + z)) = 0
    · rcases hex with ⟨n₀, hn₀⟩
      refine ⟨n₀ + 1, fun n hn => ?_⟩
      have hne : 1 - Complex.exp (2 * Complex.I * ((n : ℂ) + z)) ≠ 0 := by
        intro h
        have h1 : Complex.exp (2 * Complex.I * ((n₀ : ℂ) + z)) = 1 := (sub_eq_zero.mp hn₀).symm
        have h2 : Complex.exp (2 * Complex.I * ((n : ℂ) + z)) = 1 := (sub_eq_zero.mp h).symm
        have h3 : Complex.exp (2 * Complex.I * ((n : ℂ) - (n₀ : ℂ))) = 1 := by
          have heq : 2 * Complex.I * ((n : ℂ) - (n₀ : ℂ)) =
              2 * Complex.I * ((n : ℂ) + z) - 2 * Complex.I * ((n₀ : ℂ) + z) := by ring
          rw [heq, Complex.exp_sub, h2, h1, div_one]
        exact exp_two_I_mul_nat_sub_ne_one (by omega) h3
      rw [qDigammaTerm, norm_div, hnorm_exp n]
      have hden_pos : 0 < ‖1 - Complex.exp (2 * Complex.I * ((n : ℂ) + z))‖ :=
        norm_pos_iff.mpr hne
      have hden_le : ‖1 - Complex.exp (2 * Complex.I * ((n : ℂ) + z))‖ ≤ 1 + c := by
        calc
          ‖1 - Complex.exp (2 * Complex.I * ((n : ℂ) + z))‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (2 * Complex.I * ((n : ℂ) + z))‖ := norm_sub_le _ _
          _ = 1 + c := by rw [norm_one, hnorm_exp n]
      exact div_le_div_of_nonneg_left hc_pos.le hden_pos hden_le
    · push Not at hex
      refine ⟨0, fun n _ => ?_⟩
      have hne := hex n
      rw [qDigammaTerm, norm_div, hnorm_exp n]
      have hden_pos : 0 < ‖1 - Complex.exp (2 * Complex.I * ((n : ℂ) + z))‖ :=
        norm_pos_iff.mpr hne
      have hden_le : ‖1 - Complex.exp (2 * Complex.I * ((n : ℂ) + z))‖ ≤ 1 + c := by
        calc
          ‖1 - Complex.exp (2 * Complex.I * ((n : ℂ) + z))‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (2 * Complex.I * ((n : ℂ) + z))‖ := norm_sub_le _ _
          _ = 1 + c := by rw [norm_one, hnorm_exp n]
      exact div_le_div_of_nonneg_left hc_pos.le hden_pos hden_le
  rcases hbound with ⟨N, hN⟩
  have hle : c / (1 + c) ≤ 0 :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨N, hN⟩)
  have hpos : 0 < c / (1 + c) := div_pos hc_pos (by linarith)
  linarith

/-! ### Part 2: Digamma series on the right half-plane and reflection formula -/

private lemma digamma_ofReal_eq_deriv_log_Gamma {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv (fun t : ℝ => Real.log (Real.Gamma t)) x : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith
  have hGpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hdiffC : DifferentiableAt ℂ Complex.Gamma (x : ℂ) := Complex.differentiableAt_Gamma _ hne
  have hhas_ofReal : HasDerivAt (fun t : ℝ => (Real.Gamma t : ℂ)) (deriv Complex.Gamma (x : ℂ)) x := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ)) (deriv Complex.Gamma (x : ℂ)) x := by
      simpa using hdiffC.hasDerivAt.comp_ofReal
    have h2 : (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t : ℝ => (Real.Gamma t : ℂ) := by
      ext t; exact Complex.Gamma_ofReal t
    rwa [h2] at h1
  have hhasR : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x := by
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hhas_ofReal
    have hfun : (Complex.reCLM ∘ fun t : ℝ => (Real.Gamma t : ℂ)) = Real.Gamma := by
      ext t; simp [Complex.reCLM_apply]
    rwa [hfun, Complex.reCLM_apply] at h3
  have hCderiv : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
    have h2 : HasDerivAt (fun t : ℝ => (Real.Gamma t : ℂ)) ((deriv Real.Gamma x : ℝ) : ℂ) x :=
      hhasR.differentiableAt.hasDerivAt.ofReal_comp
    exact hhas_ofReal.unique h2
  have hlog : deriv (fun t : ℝ => Real.log (Real.Gamma t)) x = deriv Real.Gamma x / Real.Gamma x :=
    (hhasR.differentiableAt.hasDerivAt.log hGpos.ne').deriv
  rw [Complex.digamma_def, logDeriv_apply, hCderiv, Complex.Gamma_ofReal, hlog]
  push_cast
  rfl

private lemma digamma_add_nat (s : ℂ) (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (N : ℕ) :
    Complex.digamma (s + (N : ℂ)) =
      Complex.digamma s + ∑ n ∈ Finset.range N, (s + (n : ℂ))⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Finset.sum_range_succ, ← add_assoc, ← ih]
    refine Complex.digamma_apply_add_one (s + (N : ℂ)) ?_
    intro m hm
    apply hs (m + N)
    push_cast
    linear_combination hm

private lemma summable_inv_sub_inv (w s : ℂ) (hw : ∀ m : ℕ, w ≠ -(m : ℂ))
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    Summable (fun n : ℕ => (w + (n : ℂ))⁻¹ - (s + (n : ℂ))⁻¹) := by
  have heq : ∀ n : ℕ, (w + (n : ℂ))⁻¹ - (s + (n : ℂ))⁻¹ =
      (s - w) * ((w + (n : ℂ))⁻¹ * (s + (n : ℂ))⁻¹) := by
    intro n
    have hwn : w + (n : ℂ) ≠ 0 := by
      intro h; exact hw n (eq_neg_of_add_eq_zero_left h)
    have hsn : s + (n : ℂ) ≠ 0 := by
      intro h; exact hs n (eq_neg_of_add_eq_zero_left h)
    field_simp [hwn, hsn]
    ring
  simp_rw [heq]
  apply Summable.mul_left
  let N₀ : ℕ := ⌈2 * max ‖w‖ ‖s‖⌉₊ + 2
  rw [← summable_nat_add_iff N₀]
  have hcomp : Summable (fun n : ℕ => (4 : ℝ) / ((n + N₀ : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have h2 := ((summable_nat_add_iff N₀).mpr h1).mul_left 4
    exact h2.congr fun n => by rw [div_eq_mul_inv]
  refine Summable.of_norm_bounded hcomp fun n => ?_
  set k : ℕ := n + N₀
  have hk_ge : (2 * max ‖w‖ ‖s‖ + 2 : ℝ) ≤ (k : ℝ) := by
    have h1 : 2 * max ‖w‖ ‖s‖ ≤ (⌈2 * max ‖w‖ ‖s‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (N₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_add_left N₀ n
    have h3 : (N₀ : ℝ) = (⌈2 * max ‖w‖ ‖s‖⌉₊ : ℝ) + 2 := by simp [N₀]
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 ≤ max ‖w‖ ‖s‖ := le_trans (norm_nonneg w) (le_max_left _ _)
    linarith
  have hw_lb : (k : ℝ) / 2 ≤ ‖w + (k : ℂ)‖ := by
    have h1 : ‖(k : ℂ)‖ - ‖-w‖ ≤ ‖(k : ℂ) - (-w)‖ := norm_sub_norm_le (k : ℂ) (-w)
    rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_natCast] at h1
    have hwle : ‖w‖ ≤ max ‖w‖ ‖s‖ := le_max_left _ _
    linarith
  have hs_lb : (k : ℝ) / 2 ≤ ‖s + (k : ℂ)‖ := by
    have h1 : ‖(k : ℂ)‖ - ‖-s‖ ≤ ‖(k : ℂ) - (-s)‖ := norm_sub_norm_le (k : ℂ) (-s)
    rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_natCast] at h1
    have hsle : ‖s‖ ≤ max ‖w‖ ‖s‖ := le_max_right _ _
    linarith
  rw [norm_mul, norm_inv, norm_inv]
  have hprod : ((k : ℝ) / 2) * ((k : ℝ) / 2) ≤ ‖w + (k : ℂ)‖ * ‖s + (k : ℂ)‖ :=
    mul_le_mul hw_lb hs_lb (by positivity) (by linarith)
  have hinv : (‖w + (k : ℂ)‖ * ‖s + (k : ℂ)‖)⁻¹ ≤ (((k : ℝ) / 2) * ((k : ℝ) / 2))⁻¹ :=
    inv_anti₀ (by positivity) hprod
  calc
    ‖w + (k : ℂ)‖⁻¹ * ‖s + (k : ℂ)‖⁻¹ = (‖w + (k : ℂ)‖ * ‖s + (k : ℂ)‖)⁻¹ := by
      rw [mul_inv]
    _ ≤ (((k : ℝ) / 2) * ((k : ℝ) / 2))⁻¹ := hinv
    _ = 4 / ((k : ℝ) ^ 2) := by
      field_simp [hk_pos.ne']
      ring

private lemma digamma_sub_digamma_of_pos_real {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Complex.digamma (y : ℂ) - Complex.digamma (x : ℂ) =
      ∑' n : ℕ, (((x : ℂ) + (n : ℂ))⁻¹ - ((y : ℂ) + (n : ℂ))⁻¹) := by
  have hxne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m hm; have := congrArg Complex.re hm; simp at this; linarith
  have hyne : ∀ m : ℕ, (y : ℂ) ≠ -(m : ℂ) := by
    intro m hm; have := congrArg Complex.re hm; simp at this; linarith
  have hsum := summable_inv_sub_inv (x : ℂ) (y : ℂ) hxne hyne
  have hpart : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (((x : ℂ) + (n : ℂ))⁻¹ - ((y : ℂ) + (n : ℂ))⁻¹))
      atTop (nhds (Complex.digamma (y : ℂ) - Complex.digamma (x : ℂ))) := by
    have hdiff_eq : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (((x : ℂ) + (n : ℂ))⁻¹ - ((y : ℂ) + (n : ℂ))⁻¹) =
          (Complex.digamma (y : ℂ) - Complex.digamma (x : ℂ)) -
            (Complex.digamma ((y : ℂ) + (N : ℂ)) - Complex.digamma ((x : ℂ) + (N : ℂ))) := by
      intro N
      rw [Finset.sum_sub_distrib, digamma_add_nat (x : ℂ) hxne N, digamma_add_nat (y : ℂ) hyne N]
      ring
    simp_rw [hdiff_eq]
    have hzero : Tendsto (fun N : ℕ =>
        Complex.digamma ((y : ℂ) + (N : ℂ)) - Complex.digamma ((x : ℂ) + (N : ℂ)))
        atTop (nhds 0) := by
      have hconv : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ => Real.log (Real.Gamma t)) :=
        Real.convexOn_log_Gamma
      have hdiff_logG : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun u : ℝ => Real.log (Real.Gamma u)) t := by
        intro t ht
        have hne' : ∀ m : ℕ, (t : ℂ) ≠ -(m : ℂ) := by
          intro m hm; have := congrArg Complex.re hm; simp at this; linarith [Set.mem_Ioi.mp ht]
        have hG : DifferentiableAt ℝ Real.Gamma t := by
          have hC := (Complex.differentiableAt_Gamma (t : ℂ) hne').hasDerivAt.comp_ofReal
          have hfun : (fun u : ℝ => Complex.Gamma (u : ℂ)) = fun u : ℝ => (Real.Gamma u : ℂ) := by
            ext u; exact Complex.Gamma_ofReal u
          rw [hfun] at hC
          have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hC
          have hfun2 : (Complex.reCLM ∘ fun u : ℝ => (Real.Gamma u : ℂ)) = Real.Gamma := by
            ext u; simp [Complex.reCLM_apply]
          rw [hfun2] at h3
          exact h3.differentiableAt
        exact hG.log (Real.Gamma_pos_of_pos ht).ne'
      have hmono : MonotoneOn (deriv (fun t : ℝ => Real.log (Real.Gamma t))) (Set.Ioi 0) :=
        hconv.monotoneOn_deriv hdiff_logG
      let M : ℕ := ⌈|y - x|⌉₊
      have hM : |y - x| ≤ (M : ℝ) := Nat.le_ceil _
      have hM_bound : ∀ N : ℕ,
          ‖Complex.digamma ((y : ℂ) + (N : ℂ)) - Complex.digamma ((x : ℂ) + (N : ℂ))‖ ≤
            (M : ℝ) / (min x y + (N : ℝ)) := by
        intro N
        have hxN : 0 < x + (N : ℝ) := by positivity
        have hyN : 0 < y + (N : ℝ) := by positivity
        have hxNM : 0 < x + (N : ℝ) + (M : ℝ) := by positivity
        have hyNM : 0 < y + (N : ℝ) + (M : ℝ) := by positivity
        set g : ℝ → ℝ := deriv (fun t : ℝ => Real.log (Real.Gamma t))
        have h1 : Complex.digamma ((y : ℂ) + (N : ℂ)) = (g (y + N) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
          exact digamma_ofReal_eq_deriv_log_Gamma hyN
        have h2 : Complex.digamma ((x : ℂ) + (N : ℂ)) = (g (x + N) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
          exact digamma_ofReal_eq_deriv_log_Gamma hxN
        rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hg_add : ∀ t : ℝ, 0 < t → g (t + (M : ℝ)) = g t + ∑ j ∈ Finset.range M, (t + (j : ℝ))⁻¹ := by
          intro t ht
          have htne : ∀ m : ℕ, (t : ℂ) ≠ -(m : ℂ) := by
            intro m hm; have := congrArg Complex.re hm; simp at this; linarith
          have hC := digamma_add_nat (t : ℂ) htne M
          have hL : Complex.digamma ((t : ℂ) + (M : ℂ)) = (g (t + M) : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
            exact digamma_ofReal_eq_deriv_log_Gamma (by positivity)
          have hR : Complex.digamma (t : ℂ) = (g t : ℂ) := digamma_ofReal_eq_deriv_log_Gamma ht
          have hsum_cast : (∑ j ∈ Finset.range M, ((t : ℂ) + (j : ℂ))⁻¹) =
              ((∑ j ∈ Finset.range M, (t + (j : ℝ))⁻¹ : ℝ) : ℂ) := by
            push_cast
            rfl
          rw [hL, hR, hsum_cast, ← Complex.ofReal_add] at hC
          exact Complex.ofReal_injective hC
        have hsum_le : ∀ t : ℝ, 0 < t → ∑ j ∈ Finset.range M, (t + (j : ℝ))⁻¹ ≤ (M : ℝ) / t := by
          intro t ht
          calc
            ∑ j ∈ Finset.range M, (t + (j : ℝ))⁻¹
                ≤ ∑ _j ∈ Finset.range M, t⁻¹ := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  exact inv_anti₀ ht (by linarith [Nat.cast_nonneg (α := ℝ) j])
            _ = (M : ℝ) / t := by simp [div_eq_mul_inv]
        have hle1 : g (y + N) - g (x + N) ≤ (M : ℝ) / (min x y + N) := by
          have hy_le : y + N ≤ x + N + M := by linarith [(abs_le.mp hM).2]
          have hstep := hmono hyN hxNM hy_le
          rw [hg_add (x + N) hxN] at hstep
          have hb := hsum_le (x + N) hxN
          have hmin : (M : ℝ) / (x + N) ≤ (M : ℝ) / (min x y + N) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by linarith [lt_min hx hy]) (by linarith [min_le_left x y])
          linarith
        have hle2 : g (x + N) - g (y + N) ≤ (M : ℝ) / (min x y + N) := by
          have hx_le : x + N ≤ y + N + M := by linarith [(abs_le.mp hM).1]
          have hstep := hmono hxN hyNM hx_le
          rw [hg_add (y + N) hyN] at hstep
          have hb := hsum_le (y + N) hyN
          have hmin : (M : ℝ) / (y + N) ≤ (M : ℝ) / (min x y + N) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by linarith [lt_min hx hy]) (by linarith [min_le_right x y])
          linarith
        exact abs_sub_le_iff.mpr ⟨hle1, hle2⟩
      have hM_tend : Tendsto (fun N : ℕ => (M : ℝ) / (min x y + (N : ℝ))) atTop (nhds 0) := by
        have hden : Tendsto (fun N : ℕ => min x y + (N : ℝ)) atTop atTop :=
          tendsto_atTop_add_const_left atTop (min x y) tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hden
      exact squeeze_zero_norm hM_bound hM_tend
    simpa using tendsto_const_nhds.sub hzero
  exact (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hpart).symm

private lemma digamma_sub_digamma_one_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Complex.digamma s - Complex.digamma 1 =
      ∑' n : ℕ, (((1 : ℂ) + (n : ℂ))⁻¹ - (s + (n : ℂ))⁻¹) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      change 0 < x.re at hx
      change 0 < y.re at hy
      change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · nlinarith
    exact hconv.isPreconnected
  let f : ℂ → ℂ := fun z => Complex.digamma z - Complex.digamma 1
  let g : ℂ → ℂ := fun z => ∑' n : ℕ, (((1 : ℂ) + (n : ℂ))⁻¹ - (z + (n : ℂ))⁻¹)
  have hf_diff : DifferentiableOn ℂ f U := by
    intro z hz
    have hzre : 0 < z.re := hz
    have hzne : ∀ m : ℕ, z ≠ -(m : ℂ) := by
      intro m hm; have := congrArg Complex.re hm; simp at this; linarith
    have hG_diff : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hzne
    have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzne
    have hG_ana : AnalyticAt ℂ Complex.Gamma z := by
      have hG_on : DifferentiableOn ℂ Complex.Gamma U := fun w hw => by
        have hwre : 0 < w.re := hw
        refine (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
        intro m hm; have := congrArg Complex.re hm; simp at this; linarith
      exact hG_on.analyticAt (hU_open.mem_nhds hz)
    have hdig_diff : DifferentiableAt ℂ Complex.digamma z := by
      have heq : Complex.digamma = fun w => deriv Complex.Gamma w / Complex.Gamma w := by
        ext w; rfl
      rw [heq]
      exact hG_ana.deriv.differentiableAt.div hG_diff hG_ne
    exact (hdig_diff.sub (differentiableAt_const _)).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hzre : 0 < z.re := hz
    let r : ℝ := z.re / 2
    have hr : 0 < r := half_pos hzre
    let B : Set ℂ := Metric.ball z r
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hB_preconn : IsPreconnected B := (convex_ball z r).isPreconnected
    have hB_re : ∀ w ∈ B, r ≤ w.re := by
      intro w hw
      have hdist : ‖w - z‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
      have hr_def : r = z.re / 2 := rfl
      linarith [(abs_le.mp (hre_le.trans hdist.le)).1]
    have hu : Summable (fun n : ℕ => (1 : ℝ) / (r + (n : ℝ)) ^ 2) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
        have hbase := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
        exact ((summable_nat_add_iff 1).mpr hbase).congr fun n => by
          push_cast; rw [one_div]
      have h2 : Summable (fun n : ℕ => (max (1 / r ^ 2) 4) * ((1 : ℝ) / ((n : ℝ) + 1) ^ 2)) :=
        h1.mul_left _
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
      by_cases hn : n = 0
      · subst hn
        simp only [Nat.cast_zero, add_zero, zero_add, one_pow, div_one, mul_one]
        exact le_max_left _ _
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hle4 : (1 : ℝ) / (r + (n : ℝ)) ^ 2 ≤ 4 * ((1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact hle4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hg_term : ∀ n : ℕ, ∀ w ∈ B,
        HasDerivAt (fun t : ℂ => ((1 : ℂ) + (n : ℂ))⁻¹ - (t + (n : ℂ))⁻¹)
          (((w + (n : ℂ)) ^ 2)⁻¹) w := by
      intro n w hw
      have hwn : w + (n : ℂ) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
        have := hB_re w hw
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : HasDerivAt (fun t : ℂ => t + (n : ℂ)) 1 w :=
        (hasDerivAt_id w).add_const (n : ℂ)
      have h2 : HasDerivAt (fun t : ℂ => (t + (n : ℂ))⁻¹) (-(1 : ℂ) / (w + (n : ℂ)) ^ 2) w :=
        h1.inv hwn
      have h3 := (hasDerivAt_const w (((1 : ℂ) + (n : ℂ))⁻¹)).fun_sub h2
      have hval : (0 : ℂ) - -(1 : ℂ) / (w + (n : ℂ)) ^ 2 = ((w + (n : ℂ)) ^ 2)⁻¹ := by
        rw [zero_sub, neg_div, neg_neg, one_div]
      rwa [hval] at h3
    have hg_bound : ∀ n : ℕ, ∀ w ∈ B, ‖(((w + (n : ℂ)) ^ 2)⁻¹)‖ ≤ (1 : ℝ) / (r + (n : ℝ)) ^ 2 := by
      intro n w hw
      have hre : r + (n : ℝ) ≤ (w + (n : ℂ)).re := by
        simp only [Complex.add_re, Complex.natCast_re]
        linarith [hB_re w hw]
      have hnorm : r + (n : ℝ) ≤ ‖w + (n : ℂ)‖ :=
        hre.trans (Complex.re_le_norm _)
      rw [norm_inv, norm_pow, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hnorm 2)
    have hz_mem : z ∈ B := Metric.mem_ball_self hr
    have hsum_z : Summable (fun n : ℕ => ((1 : ℂ) + (n : ℂ))⁻¹ - (z + (n : ℂ))⁻¹) := by
      refine summable_inv_sub_inv 1 z ?_ ?_
      · intro m hm; have := congrArg Complex.re hm; simp at this; linarith
      · intro m hm; have := congrArg Complex.re hm; simp at this; linarith
    have hderiv := hasDerivAt_tsum_of_isPreconnected hu hB_open hB_preconn hg_term hg_bound
      hz_mem hsum_z hz_mem
    exact hderiv.differentiableAt.differentiableWithinAt
  have hf_ana : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU_open
  have hg_ana : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have heq : Set.EqOn f g U := by
    refine hf_ana.eqOn_of_preconnected_of_frequently_eq hg_ana hU_preconn (z₀ := 1) (by simp [U]) ?_
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), ?_, ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_eq_norm]
      have hsub : ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · exact digamma_sub_digamma_of_pos_real zero_lt_one (by linarith)
    · intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
  exact heq hs

private lemma digamma_sub_digamma_of_re_pos {w s : ℂ} (hw : 0 < w.re) (hs : 0 < s.re) :
    Complex.digamma s - Complex.digamma w =
      ∑' n : ℕ, ((w + (n : ℂ))⁻¹ - (s + (n : ℂ))⁻¹) := by
  have h1 := digamma_sub_digamma_one_of_re_pos hs
  have h2 := digamma_sub_digamma_one_of_re_pos hw
  have hsum1 : Summable (fun n : ℕ => ((1 : ℂ) + (n : ℂ))⁻¹ - (s + (n : ℂ))⁻¹) := by
    refine summable_inv_sub_inv 1 s ?_ ?_
    · intro m hm; have := congrArg Complex.re hm; simp at this; linarith
    · intro m hm; have := congrArg Complex.re hm; simp at this; linarith
  have hsum2 : Summable (fun n : ℕ => ((1 : ℂ) + (n : ℂ))⁻¹ - (w + (n : ℂ))⁻¹) := by
    refine summable_inv_sub_inv 1 w ?_ ?_
    · intro m hm; have := congrArg Complex.re hm; simp at this; linarith
    · intro m hm; have := congrArg Complex.re hm; simp at this; linarith
  calc
    Complex.digamma s - Complex.digamma w
        = (Complex.digamma s - Complex.digamma 1) - (Complex.digamma w - Complex.digamma 1) := by ring
    _ = (∑' n : ℕ, (((1 : ℂ) + (n : ℂ))⁻¹ - (s + (n : ℂ))⁻¹)) -
          (∑' n : ℕ, (((1 : ℂ) + (n : ℂ))⁻¹ - (w + (n : ℂ))⁻¹)) := by rw [h1, h2]
    _ = ∑' n : ℕ, ((((1 : ℂ) + (n : ℂ))⁻¹ - (s + (n : ℂ))⁻¹) -
          (((1 : ℂ) + (n : ℂ))⁻¹ - (w + (n : ℂ))⁻¹)) := (hsum1.tsum_sub hsum2).symm
    _ = ∑' n : ℕ, ((w + (n : ℂ))⁻¹ - (s + (n : ℂ))⁻¹) := by congr 1; ext n; ring

private lemma digamma_reflection {w : ℂ} (hw : ∀ m : ℤ, w ≠ (m : ℂ)) :
    Complex.digamma w - Complex.digamma (1 - w) = -(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) := by
  have hw_nat : ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro m hm; exact hw (-(m : ℤ)) (by push_cast; exact hm)
  have h1w_nat : ∀ m : ℕ, 1 - w ≠ -(m : ℂ) := by
    intro m hm; apply hw ((m : ℤ) + 1); push_cast; linear_combination -hm
  have hGw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hw_nat
  have hG1w_ne : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero h1w_nat
  have hGw_diff : DifferentiableAt ℂ Complex.Gamma w := Complex.differentiableAt_Gamma w hw_nat
  have hG1w_diff : DifferentiableAt ℂ Complex.Gamma (1 - w) := Complex.differentiableAt_Gamma (1 - w) h1w_nat
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := by
    intro h
    rw [Complex.sin_eq_zero_iff] at h
    rcases h with ⟨k, hk⟩
    apply hw k
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hpi
    rw [hk, mul_comm]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  -- LHS: logDeriv (fun z => Gamma z * Gamma (1 - z)) w
  have hLHS : logDeriv (fun z : ℂ => Complex.Gamma z * Complex.Gamma (1 - z)) w =
      Complex.digamma w - Complex.digamma (1 - w) := by
    have hcomp_diff : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) w :=
      hG1w_diff.comp w (differentiableAt_const 1 |>.sub differentiableAt_id)
    rw [logDeriv_mul w hGw_ne hG1w_ne hGw_diff hcomp_diff]
    have hcomp : logDeriv (fun z : ℂ => Complex.Gamma (1 - z)) w = -Complex.digamma (1 - w) := by
      have hd : HasDerivAt (fun z : ℂ => 1 - z) (-1) w := by
        simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_id w)
      have hld := logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => 1 - z) (x := w)
        hG1w_diff hd.differentiableAt
      change logDeriv (Complex.Gamma ∘ fun z : ℂ => 1 - z) w = _
      rw [hld, hd.deriv]
      simp [Complex.digamma_def]
    rw [hcomp]
    simp [Complex.digamma_def, sub_eq_add_neg]
  -- RHS: logDeriv (fun z => π / sin (π * z)) w
  have hRHS : logDeriv (fun z : ℂ => (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) w =
      -(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) := by
    have hsin_has : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z))
        (Complex.cos ((Real.pi : ℂ) * w) * (Real.pi : ℂ)) w := by
      have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul (Real.pi : ℂ)
      exact (Complex.hasDerivAt_sin ((Real.pi : ℂ) * w)).comp w h1
    rw [logDeriv_div w hpi_ne hsin_ne (differentiableAt_const _) hsin_has.differentiableAt]
    simp only [logDeriv_apply, deriv_const', zero_div, zero_sub, hsin_has.deriv, Complex.cot]
    ring
  have hfun : (fun z : ℂ => Complex.Gamma z * Complex.Gamma (1 - z)) =
      (fun z : ℂ => (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by
    ext z; exact Complex.Gamma_mul_Gamma_one_sub z
  rw [← hLHS, hfun, hRHS]

/-! ### Part 3: Convergence, antidifference property, and exact π-shift of f₂ -/

private lemma tsum_inv_sq_le {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => (1 : ℝ) / (x + (n : ℝ)) ^ 2) ∧
    (∑' n : ℕ, (1 : ℝ) / (x + (n : ℝ)) ^ 2) ≤ 1 / (x - 1) := by
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (x + (n : ℝ)) ^ 2) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
      have hbase := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      exact ((summable_nat_add_iff 1).mpr hbase).congr fun n => by push_cast; rw [one_div]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
    rw [one_div, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  refine ⟨hsum, ?_⟩
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  have hstep : ∀ n : ℕ, (1 : ℝ) / (x + (n : ℝ)) ^ 2 ≤
      1 / (x - 1 + (n : ℝ)) - 1 / (x + (n : ℝ)) := by
    intro n
    have h1 : 0 < x - 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 0 < x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have : 1 / (x - 1 + (n : ℝ)) - 1 / (x + (n : ℝ)) = 1 / ((x - 1 + (n : ℝ)) * (x + (n : ℝ))) := by
      field_simp [h1.ne', h2.ne']
      ring
    linarith [show (1 : ℝ) / (x + (n : ℝ)) ^ 2 ≤ 1 / ((x - 1 + (n : ℝ)) * (x + (n : ℝ))) by
      rw [one_div, one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)]
  calc
    ∑ n ∈ Finset.range N, (1 : ℝ) / (x + (n : ℝ)) ^ 2
        ≤ ∑ n ∈ Finset.range N, (1 / (x - 1 + (n : ℝ)) - 1 / (x + (n : ℝ))) :=
          Finset.sum_le_sum fun n _ => hstep n
    _ = 1 / (x - 1) - 1 / (x - 1 + (N : ℝ)) := by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
    _ ≤ 1 / (x - 1) := by
          have : 0 ≤ 1 / (x - 1 + (N : ℝ)) := by positivity
          linarith

private lemma tsum_inv_cube_le {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => (1 : ℝ) / (x + (n : ℝ)) ^ 3) ∧
    (∑' n : ℕ, (1 : ℝ) / (x + (n : ℝ)) ^ 3) ≤ 1 / (x - 1) ^ 2 := by
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (x + (n : ℝ)) ^ 3) := by
    have hsq := (tsum_inv_sq_le hx).1
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsq
    have hxn : 1 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [one_div, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  refine ⟨hsum, ?_⟩
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  have hstep : ∀ n : ℕ, (1 : ℝ) / (x + (n : ℝ)) ^ 3 ≤
      1 / (x - 1 + (n : ℝ)) ^ 2 - 1 / (x + (n : ℝ)) ^ 2 := by
    intro n
    have h1 : 0 < x - 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 0 < x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiff : 1 / (x - 1 + (n : ℝ)) ^ 2 - 1 / (x + (n : ℝ)) ^ 2 =
        (2 * (x + (n : ℝ)) - 1) / ((x - 1 + (n : ℝ)) ^ 2 * (x + (n : ℝ)) ^ 2) := by
      field_simp [h1.ne', h2.ne']
      ring
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc
    ∑ n ∈ Finset.range N, (1 : ℝ) / (x + (n : ℝ)) ^ 3
        ≤ ∑ n ∈ Finset.range N, (1 / (x - 1 + (n : ℝ)) ^ 2 - 1 / (x + (n : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun n _ => hstep n
    _ = 1 / (x - 1) ^ 2 - 1 / (x - 1 + (N : ℝ)) ^ 2 := by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
    _ ≤ 1 / (x - 1) ^ 2 := by
          have : 0 ≤ 1 / (x - 1 + (N : ℝ)) ^ 2 := by positivity
          linarith

private lemma a_real_eq (k : ℕ) :
    (((k : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) =
      ((((k : ℝ) + 1 / 2) * Real.pi : ℝ) : ℂ) := by
  push_cast
  ring

private lemma summable_f₂Term (z : ℂ) : Summable (f₂Term z) := by
  let K : ℕ := ⌈2 * ‖z‖ + 4⌉₊ + 2
  rw [← summable_nat_add_iff K]
  have hcomp : Summable (fun n : ℕ => (12 * ‖z * (1 - z)‖ : ℝ) / ((n + K : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact (((summable_nat_add_iff K).mpr h1).mul_left (12 * ‖z * (1 - z)‖)).congr fun n => by
      rw [div_eq_mul_inv]
  refine Summable.of_norm_bounded hcomp fun n => ?_
  set k : ℕ := n + K
  set aR : ℝ := ((k : ℝ) + 1 / 2) * Real.pi
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hk_ge : 2 * ‖z‖ + 6 ≤ (k : ℝ) := by
    have h1 : 2 * ‖z‖ + 4 ≤ (⌈2 * ‖z‖ + 4⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_add_left K n
    have h3 : (K : ℝ) = (⌈2 * ‖z‖ + 4⌉₊ : ℝ) + 2 := by simp [K]
    linarith
  have ha_ge : 2 * ‖z‖ + 4 ≤ aR := by
    have : 3 * ((k : ℝ) + 1 / 2) ≤ aR := by
      dsimp only [aR]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [norm_nonneg z]
  have ha_gt_one : 1 < aR := by linarith [norm_nonneg z]
  have hzre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hre1 : 0 < ((aR : ℂ) + 1 - z).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith [(abs_le.mp hzre_le).2, norm_nonneg z]
  have hre2 : 0 < ((aR : ℂ) + z).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [(abs_le.mp hzre_le).1, norm_nonneg z]
  have hre3 : 0 < ((aR : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hre4 : 0 < (aR : ℂ).re := by
    simpa using (show 0 < aR by linarith)
  have hf₂_eq : f₂Term z k =
      (Complex.digamma ((aR : ℂ) + 1 - z) - Complex.digamma ((aR : ℂ) + 1)) +
        (Complex.digamma ((aR : ℂ) + z) - Complex.digamma (aR : ℂ)) := by
    simp only [f₂Term, a_real_eq]
    ring
  rw [hf₂_eq, digamma_sub_digamma_of_re_pos hre3 hre1, digamma_sub_digamma_of_re_pos hre4 hre2]
  have hsumA : Summable (fun m : ℕ => (((aR : ℂ) + 1 + (m : ℂ))⁻¹ - ((aR : ℂ) + 1 - z + (m : ℂ))⁻¹)) := by
    refine summable_inv_sub_inv ((aR : ℂ) + 1) ((aR : ℂ) + 1 - z) ?_ ?_
    · intro j hj; have := congrArg Complex.re hj; simp at this; linarith
    · intro j hj; have := congrArg Complex.re hj; simp at this; linarith [(abs_le.mp hzre_le).2, norm_nonneg z]
  have hsumB : Summable (fun m : ℕ => (((aR : ℂ) + (m : ℂ))⁻¹ - ((aR : ℂ) + z + (m : ℂ))⁻¹)) := by
    refine summable_inv_sub_inv (aR : ℂ) ((aR : ℂ) + z) ?_ ?_
    · intro j hj; have := congrArg Complex.re hj; simp at this; linarith
    · intro j hj; have := congrArg Complex.re hj; simp at this; linarith [(abs_le.mp hzre_le).1, norm_nonneg z]
  rw [← hsumA.tsum_add hsumB]
  have hterm_id : ∀ m : ℕ,
      (((aR : ℂ) + 1 + (m : ℂ))⁻¹ - ((aR : ℂ) + 1 - z + (m : ℂ))⁻¹) +
        (((aR : ℂ) + (m : ℂ))⁻¹ - ((aR : ℂ) + z + (m : ℂ))⁻¹) =
      z * (1 - z) * (2 * ((aR : ℂ) + (m : ℂ)) + 1) /
        (((aR : ℂ) + (m : ℂ)) * ((aR : ℂ) + (m : ℂ) + z) *
          ((aR : ℂ) + (m : ℂ) + 1) * ((aR : ℂ) + (m : ℂ) + 1 - z)) := by
    intro m
    have hb : (aR : ℂ) + (m : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hb1 : (aR : ℂ) + (m : ℂ) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hbz : (aR : ℂ) + (m : ℂ) + z ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
      linarith [(abs_le.mp hzre_le).1, Nat.cast_nonneg (α := ℝ) m, norm_nonneg z]
    have hb1z : (aR : ℂ) + (m : ℂ) + 1 - z ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
      linarith [(abs_le.mp hzre_le).2, Nat.cast_nonneg (α := ℝ) m, norm_nonneg z]
    have heq1 : (aR : ℂ) + 1 + (m : ℂ) = (aR : ℂ) + (m : ℂ) + 1 := by ring
    have heq2 : (aR : ℂ) + 1 - z + (m : ℂ) = (aR : ℂ) + (m : ℂ) + 1 - z := by ring
    have heq3 : (aR : ℂ) + z + (m : ℂ) = (aR : ℂ) + (m : ℂ) + z := by ring
    rw [heq1, heq2, heq3]
    field_simp [hb, hb1, hbz, hb1z]
    ring
  simp_rw [hterm_id]
  have hcube := tsum_inv_cube_le ha_gt_one
  have hterm_bound : ∀ m : ℕ,
      ‖z * (1 - z) * (2 * ((aR : ℂ) + (m : ℂ)) + 1) /
        (((aR : ℂ) + (m : ℂ)) * ((aR : ℂ) + (m : ℂ) + z) *
          ((aR : ℂ) + (m : ℂ) + 1) * ((aR : ℂ) + (m : ℂ) + 1 - z))‖ ≤
        (12 * ‖z * (1 - z)‖) * ((1 : ℝ) / (aR + (m : ℝ)) ^ 3) := by
    intro m
    set bR : ℝ := aR + (m : ℝ)
    have hbR_pos : 0 < bR := by positivity
    have hbR_ge : 2 * ‖z‖ + 4 ≤ bR := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hb_norm : ‖(aR : ℂ) + (m : ℂ)‖ = bR := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg hbR_pos.le]
    have hb1_norm : bR ≤ ‖(aR : ℂ) + (m : ℂ) + 1‖ := by
      have hre : bR ≤ ((aR : ℂ) + (m : ℂ) + 1).re := by simp [bR]
      exact hre.trans (Complex.re_le_norm _)
    have hbz_norm : bR / 2 ≤ ‖(aR : ℂ) + (m : ℂ) + z‖ := by
      have hre : bR / 2 ≤ ((aR : ℂ) + (m : ℂ) + z).re := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
        linarith [(abs_le.mp hzre_le).1]
      exact hre.trans (Complex.re_le_norm _)
    have hb1z_norm : bR / 2 ≤ ‖(aR : ℂ) + (m : ℂ) + 1 - z‖ := by
      have hre : bR / 2 ≤ ((aR : ℂ) + (m : ℂ) + 1 - z).re := by
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.one_re]
        linarith [(abs_le.mp hzre_le).2]
      exact hre.trans (Complex.re_le_norm _)
    have hnum_norm : ‖2 * ((aR : ℂ) + (m : ℂ)) + 1‖ ≤ 3 * bR := by
      have : 2 * ((aR : ℂ) + (m : ℂ)) + 1 = ((2 * bR + 1 : ℝ) : ℂ) := by
        dsimp only [bR]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [norm_nonneg z]
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hb_norm]
    have hden_ge : bR ^ 4 / 4 ≤
        bR * ‖(aR : ℂ) + (m : ℂ) + z‖ * ‖(aR : ℂ) + (m : ℂ) + 1‖ * ‖(aR : ℂ) + (m : ℂ) + 1 - z‖ := by
      have h1 : bR * (bR / 2) ≤ bR * ‖(aR : ℂ) + (m : ℂ) + z‖ :=
        mul_le_mul_of_nonneg_left hbz_norm hbR_pos.le
      have h2 : bR * (bR / 2) ≤ ‖(aR : ℂ) + (m : ℂ) + 1‖ * ‖(aR : ℂ) + (m : ℂ) + 1 - z‖ :=
        mul_le_mul hb1_norm hb1z_norm (by positivity) (by linarith)
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hnum_le : ‖z‖ * ‖1 - z‖ * ‖2 * ((aR : ℂ) + (m : ℂ)) + 1‖ ≤ ‖z‖ * ‖1 - z‖ * (3 * bR) :=
      mul_le_mul_of_nonneg_left hnum_norm (by positivity)
    calc
      ‖z‖ * ‖1 - z‖ * ‖2 * ((aR : ℂ) + (m : ℂ)) + 1‖ /
          (bR * ‖(aR : ℂ) + (m : ℂ) + z‖ * ‖(aR : ℂ) + (m : ℂ) + 1‖ * ‖(aR : ℂ) + (m : ℂ) + 1 - z‖)
          ≤ (‖z‖ * ‖1 - z‖ * (3 * bR)) / (bR ^ 4 / 4) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 12 * (‖z‖ * ‖1 - z‖) * (1 / bR ^ 3) := by
            field_simp [hbR_pos.ne']
            ring
  have hsum_norm : Summable (fun m : ℕ =>
      ‖z * (1 - z) * (2 * ((aR : ℂ) + (m : ℂ)) + 1) /
        (((aR : ℂ) + (m : ℂ)) * ((aR : ℂ) + (m : ℂ) + z) *
          ((aR : ℂ) + (m : ℂ) + 1) * ((aR : ℂ) + (m : ℂ) + 1 - z))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bound (hcube.1.mul_left _)
  have ha_sub_ge : (k : ℝ) ≤ aR - 1 := by
    have : 3 * ((k : ℝ) + 1 / 2) ≤ aR := by
      dsimp only [aR]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [norm_nonneg z]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [norm_nonneg z]
  calc
    ‖∑' m : ℕ, z * (1 - z) * (2 * ((aR : ℂ) + (m : ℂ)) + 1) /
        (((aR : ℂ) + (m : ℂ)) * ((aR : ℂ) + (m : ℂ) + z) *
          ((aR : ℂ) + (m : ℂ) + 1) * ((aR : ℂ) + (m : ℂ) + 1 - z))‖
        ≤ ∑' m : ℕ, ‖z * (1 - z) * (2 * ((aR : ℂ) + (m : ℂ)) + 1) /
            (((aR : ℂ) + (m : ℂ)) * ((aR : ℂ) + (m : ℂ) + z) *
              ((aR : ℂ) + (m : ℂ) + 1) * ((aR : ℂ) + (m : ℂ) + 1 - z))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, (12 * ‖z * (1 - z)‖) * ((1 : ℝ) / (aR + (m : ℝ)) ^ 3) :=
          hsum_norm.tsum_le_tsum hterm_bound (hcube.1.mul_left _)
    _ = (12 * ‖z * (1 - z)‖) * ∑' m : ℕ, (1 : ℝ) / (aR + (m : ℝ)) ^ 3 := tsum_mul_left
    _ ≤ (12 * ‖z * (1 - z)‖) * (1 / (aR - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hcube.2 (by positivity)
    _ ≤ (12 * ‖z * (1 - z)‖) * (1 / (k : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [one_div, one_div]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hk_pos.le ha_sub_ge 2)
    _ = (12 * ‖z * (1 - z)‖) / (k : ℝ) ^ 2 := by rw [mul_one_div]

private lemma f₂_add_one_sub {z : ℂ} (hz : z ∉ f₂Poles) (hz1 : z + 1 ∉ f₂Poles) :
    f₂ (z + 1) - f₂ z = Complex.tan z := by
  have hsum_z := summable_f₂Term z
  have hsum_z1 := summable_f₂Term (z + 1)
  have hdiff : f₂ (z + 1) - f₂ z = ∑' k : ℕ, (f₂Term z k - f₂Term (z + 1) k) := by
    simp only [f₂]
    rw [neg_sub_neg, ← hsum_z.tsum_sub hsum_z1]
  have hterm : ∀ k : ℕ,
      f₂Term z k - f₂Term (z + 1) k =
        -(((z - (((k : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2))⁻¹) +
          ((z + (((k : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2))⁻¹)) := by
    intro k
    set a : ℂ := ((k : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2
    have hne1 : ∀ m : ℕ, a - z ≠ -(m : ℂ) := by
      intro m hm
      apply hz1
      refine ⟨k, m, Or.inl ?_⟩
      change a + 1 - (z + 1) = -(m : ℂ)
      linear_combination hm
    have hne2 : ∀ m : ℕ, a + z ≠ -(m : ℂ) := by
      intro m hm
      exact hz ⟨k, m, Or.inr hm⟩
    have hd1 : Complex.digamma (a + 1 - z) = Complex.digamma (a - z) + (a - z)⁻¹ := by
      have : a + 1 - z = (a - z) + 1 := by ring
      rw [this]
      exact Complex.digamma_apply_add_one (a - z) hne1
    have hd2 : Complex.digamma (a + (z + 1)) = Complex.digamma (a + z) + (a + z)⁻¹ := by
      have : a + (z + 1) = (a + z) + 1 := by ring
      rw [this]
      exact Complex.digamma_apply_add_one (a + z) hne2
    have heq_sub : a + 1 - (z + 1) = a - z := by ring
    simp only [f₂Term]
    change (Complex.digamma (a + 1 - z) + Complex.digamma (a + z) -
        Complex.digamma (a + 1) - Complex.digamma a) -
      (Complex.digamma (a + 1 - (z + 1)) + Complex.digamma (a + (z + 1)) -
        Complex.digamma (a + 1) - Complex.digamma a) = _
    rw [heq_sub, hd1, hd2]
    have hneg : (z - a)⁻¹ = -(a - z)⁻¹ := by
      rw [← inv_neg, neg_sub]
    rw [hneg, add_comm z a]
    ring
  -- Connect with cot_series_rep' at x = z / π - 1 / 2
  set x : ℂ := z / (Real.pi : ℂ) - 1 / 2
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hx_mem : x ∈ integerComplement := by
    rintro ⟨n, hn⟩
    have hz_eq : z = ((n : ℂ) + 1 / 2) * (Real.pi : ℂ) := by
      have h1 : z / (Real.pi : ℂ) = (n : ℂ) + 1 / 2 := by
        dsimp only [x] at hn
        linear_combination -hn
      field_simp [hpi_ne] at h1 ⊢
      linear_combination h1
    by_cases hnn : 0 ≤ n
    · set k : ℕ := n.toNat
      have hk : (k : ℤ) = n := Int.toNat_of_nonneg hnn
      apply hz1
      refine ⟨k, 0, Or.inl ?_⟩
      have hkc : (k : ℂ) = (n : ℂ) := by exact_mod_cast hk
      rw [hkc, hz_eq]
      ring
    · set k : ℕ := (-n - 1).toNat
      have hk : (k : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
      apply hz
      refine ⟨k, 0, Or.inr ?_⟩
      have hkc : (k : ℂ) = -(n : ℂ) - 1 := by exact_mod_cast hk
      rw [hkc, hz_eq]
      ring
  have hcot_tend := tendsto_logDeriv_euler_cot_sub hx_mem
  have htan_eq : Complex.tan z = -(Complex.cot ((Real.pi : ℂ) * x)) := by
    have harg : (Real.pi : ℂ) * x = z - (Real.pi : ℂ) / 2 := by
      dsimp only [x]
      field_simp [hpi_ne]
    rw [harg, Complex.cot, Complex.tan, Complex.cos_sub_pi_div_two, Complex.sin_sub_pi_div_two]
    ring
  have hpart_cot : Tendsto (fun N : ℕ =>
      -(1 / (Real.pi : ℂ)) * (1 / x + ∑ j ∈ Finset.range N, cotTerm x j))
      atTop (nhds (Complex.tan z)) := by
    have h1 := (tendsto_const_nhds (x := 1 / x)).add hcot_tend
    have h2 := h1.const_mul (-(1 / (Real.pi : ℂ)))
    have hlim : -(1 / (Real.pi : ℂ)) * (1 / x + ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / x)) =
        Complex.tan z := by
      rw [htan_eq]
      field_simp [hpi_ne]
      ring
    rwa [hlim] at h2
  have hpart_eq : ∀ N : ℕ,
      -(1 / (Real.pi : ℂ)) * (1 / x + ∑ j ∈ Finset.range N, cotTerm x j) =
        (∑ k ∈ Finset.range N, (f₂Term z k - f₂Term (z + 1) k)) -
          (z - (((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2))⁻¹ := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add, one_mul,
        zero_sub]
      have hx_eq : (Real.pi : ℂ) * x = z - ((Real.pi : ℂ) - (Real.pi : ℂ) / 2) := by
        dsimp only [x]; field_simp [hpi_ne]; ring
      rw [show -(1 / (Real.pi : ℂ)) * (1 / x) = -(((Real.pi : ℂ) * x)⁻¹) by
        rw [one_div, one_div, neg_mul, ← mul_inv, mul_comm]]
      rw [hx_eq]
    | succ N ih =>
      have htermN := hterm N
      have hcotN : -(1 / (Real.pi : ℂ)) * cotTerm x N =
          -((z - ((((N : ℂ) + 1) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2))⁻¹) -
            ((z + (((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2))⁻¹) := by
        simp only [cotTerm, one_div]
        have h1 : (Real.pi : ℂ) * (x - ((N : ℂ) + 1)) =
            z - ((((N : ℂ) + 1) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) := by
          dsimp only [x]; field_simp [hpi_ne]; ring
        have h2 : (Real.pi : ℂ) * (x + ((N : ℂ) + 1)) =
            z + (((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) := by
          dsimp only [x]; field_simp [hpi_ne]; ring
        rw [← h1, ← h2]
        rw [mul_inv, mul_inv]
        ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hsplit : -(1 / (Real.pi : ℂ)) * (1 / x + (∑ j ∈ Finset.range N, cotTerm x j + cotTerm x N)) =
          (-(1 / (Real.pi : ℂ)) * (1 / x + ∑ j ∈ Finset.range N, cotTerm x j)) +
            (-(1 / (Real.pi : ℂ)) * cotTerm x N) := by ring
      rw [hsplit, ih, hcotN, htermN]
      ring
  have hrem_zero : Tendsto (fun N : ℕ =>
      (z - (((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2))⁻¹) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_inv]
    refine tendsto_inv_atTop_zero.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨⌈(|b| + ‖z‖ + 1)⌉₊ + 1, fun N hN => ?_⟩
    have hN1 : |b| + ‖z‖ + 1 ≤ (N : ℝ) := by
      have : |b| + ‖z‖ + 1 ≤ (⌈|b| + ‖z‖ + 1⌉₊ : ℝ) := Nat.le_ceil _
      have : (⌈|b| + ‖z‖ + 1⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have ha_norm : ‖(((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2)‖ =
        ((N : ℝ) + 1 / 2) * Real.pi := by
      rw [a_real_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri : ‖(((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2)‖ - ‖z‖ ≤
        ‖z - (((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2)‖ := by
      rw [norm_sub_rev z]
      exact norm_sub_norm_le _ _
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have : b ≤ |b| := le_abs_self b
    nlinarith [norm_nonneg z]
  have hsum_diff : Summable (fun k : ℕ => f₂Term z k - f₂Term (z + 1) k) :=
    hsum_z.sub hsum_z1
  have hpart_f₂ := hsum_diff.hasSum.tendsto_sum_nat
  have hpart_both : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range N, (f₂Term z k - f₂Term (z + 1) k)) -
        (z - (((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2))⁻¹)
      atTop (nhds (∑' k : ℕ, (f₂Term z k - f₂Term (z + 1) k))) := by
    simpa using hpart_f₂.sub hrem_zero
  simp_rw [hpart_eq] at hpart_cot
  rw [hdiff]
  exact tendsto_nhds_unique hpart_both hpart_cot

private lemma f₂_add_pi_sub {z : ℂ} (hz : z ∉ f₂Poles) (hzpi : z + (Real.pi : ℂ) ∉ f₂Poles) :
    f₂ (z + (Real.pi : ℂ)) - f₂ z =
      -(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * z) := by
  have hsum_z := summable_f₂Term z
  have hsum_zpi := summable_f₂Term (z + (Real.pi : ℂ))
  have hsum_diff : Summable (fun k : ℕ => f₂Term z k - f₂Term (z + (Real.pi : ℂ)) k) :=
    hsum_z.sub hsum_zpi
  have hdiff : f₂ (z + (Real.pi : ℂ)) - f₂ z =
      ∑' k : ℕ, (f₂Term z k - f₂Term (z + (Real.pi : ℂ)) k) := by
    simp only [f₂]
    rw [neg_sub_neg, ← hsum_z.tsum_sub hsum_zpi]
  -- Telescope partial sums for N + 1
  have htele : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + 1), (f₂Term z k - f₂Term (z + (Real.pi : ℂ)) k) =
        (Complex.digamma ((Real.pi : ℂ) / 2 + z) - Complex.digamma (1 - ((Real.pi : ℂ) / 2 + z))) +
        (Complex.digamma ((((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) + 1 - z) -
          Complex.digamma (((((N + 1 : ℕ) : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) + z)) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, f₂Term, Nat.cast_zero, zero_add, one_mul, Nat.cast_one]
      have h1 : (Real.pi : ℂ) - (Real.pi : ℂ) / 2 + 1 - (z + (Real.pi : ℂ)) =
          1 - ((Real.pi : ℂ) / 2 + z) := by ring
      have h2 : (Real.pi : ℂ) - (Real.pi : ℂ) / 2 + z = (Real.pi : ℂ) / 2 + z := by ring
      have h3 : (Real.pi : ℂ) - (Real.pi : ℂ) / 2 + (z + (Real.pi : ℂ)) =
          (1 + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2 + z := by ring
      rw [h1, h2, h3]
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [f₂Term]
      have h1 : (((N + 1 : ℕ) : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2 + 1 - (z + (Real.pi : ℂ)) =
          ((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2 + 1 - z := by push_cast; ring
      have h2 : (((N + 1 : ℕ) : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2 + (z + (Real.pi : ℂ)) =
          (((N + 1 + 1 : ℕ) : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2 + z := by push_cast; ring
      rw [h1, h2]
      ring
  -- Show the tail digamma difference tends to 0
  have htail : Tendsto (fun N : ℕ =>
      Complex.digamma ((((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) + 1 - z) -
        Complex.digamma (((((N + 1 : ℕ) : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) + z))
      atTop (nhds 0) := by
    let K : ℕ := ⌈2 * ‖z‖ + 4⌉₊ + 2
    have hbound : ∀ N ≥ K,
        ‖Complex.digamma ((((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) + 1 - z) -
          Complex.digamma (((((N + 1 : ℕ) : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) + z)‖ ≤
          (4 * ‖1 - (Real.pi : ℂ) - 2 * z‖) / (N : ℝ) := by
      intro N hN
      set aR : ℝ := ((N : ℝ) + 1 / 2) * Real.pi
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hN_ge : 2 * ‖z‖ + 6 ≤ (N : ℝ) := by
        have h1 : 2 * ‖z‖ + 4 ≤ (⌈2 * ‖z‖ + 4⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have h3 : (K : ℝ) = (⌈2 * ‖z‖ + 4⌉₊ : ℝ) + 2 := by simp [K]
        linarith
      have ha_ge : 2 * ‖z‖ + 4 ≤ aR := by
        have : 3 * ((N : ℝ) + 1 / 2) ≤ aR := by dsimp only [aR]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
        linarith [norm_nonneg z]
      have ha_gt1 : 1 < aR := by linarith [norm_nonneg z]
      have hzre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      set s₁ : ℂ := (aR : ℂ) + 1 - z
      set s₂ : ℂ := (aR : ℂ) + (Real.pi : ℂ) + z
      have hs1_eq : (((N : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) + 1 - z = s₁ := by
        rw [a_real_eq]
      have hs2_eq : ((((N + 1 : ℕ) : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2) + z = s₂ := by
        rw [a_real_eq]
        dsimp only [s₂, aR]
        push_cast
        ring
      rw [hs1_eq, hs2_eq]
      have hre1 : 0 < s₁.re := by
        simp only [s₁, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
        linarith [(abs_le.mp hzre).2, norm_nonneg z]
      have hre2 : 0 < s₂.re := by
        simp only [s₂, Complex.add_re, Complex.ofReal_re]
        linarith [(abs_le.mp hzre).1, norm_nonneg z]
      rw [digamma_sub_digamma_of_re_pos hre2 hre1]
      have hsq := tsum_inv_sq_le ha_gt1
      have hterm_le : ∀ m : ℕ, ‖(s₂ + (m : ℂ))⁻¹ - (s₁ + (m : ℂ))⁻¹‖ ≤
          (4 * ‖1 - (Real.pi : ℂ) - 2 * z‖) * ((1 : ℝ) / (aR + (m : ℝ)) ^ 2) := by
        intro m
        have h1ne : s₁ + (m : ℂ) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
        have h2ne : s₂ + (m : ℂ) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hsub : (s₂ + (m : ℂ))⁻¹ - (s₁ + (m : ℂ))⁻¹ =
            (1 - (Real.pi : ℂ) - 2 * z) / ((s₂ + (m : ℂ)) * (s₁ + (m : ℂ))) := by
          have hsdiff : (s₁ + (m : ℂ)) - (s₂ + (m : ℂ)) = 1 - (Real.pi : ℂ) - 2 * z := by
            dsimp only [s₁, s₂]; ring
          field_simp [h1ne, h2ne]
          linear_combination hsdiff
        rw [hsub, norm_div, norm_mul]
        have hb1 : (aR + (m : ℝ)) / 2 ≤ ‖s₁ + (m : ℂ)‖ := by
          have : (aR + (m : ℝ)) / 2 ≤ (s₁ + (m : ℂ)).re := by
            simp only [s₁, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.natCast_re]
            linarith [(abs_le.mp hzre).2, Nat.cast_nonneg (α := ℝ) m]
          exact this.trans (Complex.re_le_norm _)
        have hb2 : (aR + (m : ℝ)) / 2 ≤ ‖s₂ + (m : ℂ)‖ := by
          have : (aR + (m : ℝ)) / 2 ≤ (s₂ + (m : ℂ)).re := by
            simp only [s₂, Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
            linarith [(abs_le.mp hzre).1, Nat.cast_nonneg (α := ℝ) m]
          exact this.trans (Complex.re_le_norm _)
        have hden : ((aR + (m : ℝ)) / 2) * ((aR + (m : ℝ)) / 2) ≤ ‖s₂ + (m : ℂ)‖ * ‖s₁ + (m : ℂ)‖ :=
          mul_le_mul hb2 hb1 (by positivity) (by positivity)
        calc
          ‖1 - (Real.pi : ℂ) - 2 * z‖ / (‖s₂ + (m : ℂ)‖ * ‖s₁ + (m : ℂ)‖)
              ≤ ‖1 - (Real.pi : ℂ) - 2 * z‖ / (((aR + (m : ℝ)) / 2) * ((aR + (m : ℝ)) / 2)) :=
                div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
          _ = 4 * ‖1 - (Real.pi : ℂ) - 2 * z‖ * (1 / (aR + (m : ℝ)) ^ 2) := by
                have : 0 < aR + (m : ℝ) := by positivity
                field_simp [this.ne']
                ring
      have hsum_norm : Summable (fun m : ℕ => ‖(s₂ + (m : ℂ))⁻¹ - (s₁ + (m : ℂ))⁻¹‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hsq.1.mul_left _)
      have ha_sub_ge : (N : ℝ) ≤ aR - 1 := by
        have : 3 * ((N : ℝ) + 1 / 2) ≤ aR := by dsimp only [aR]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
        linarith [norm_nonneg z]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith [norm_nonneg z]
      calc
        ‖∑' m : ℕ, ((s₂ + (m : ℂ))⁻¹ - (s₁ + (m : ℂ))⁻¹)‖
            ≤ ∑' m : ℕ, ‖(s₂ + (m : ℂ))⁻¹ - (s₁ + (m : ℂ))⁻¹‖ :=
              norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' m : ℕ, (4 * ‖1 - (Real.pi : ℂ) - 2 * z‖) * ((1 : ℝ) / (aR + (m : ℝ)) ^ 2) :=
              hsum_norm.tsum_le_tsum hterm_le (hsq.1.mul_left _)
        _ = (4 * ‖1 - (Real.pi : ℂ) - 2 * z‖) * ∑' m : ℕ, (1 : ℝ) / (aR + (m : ℝ)) ^ 2 := tsum_mul_left
        _ ≤ (4 * ‖1 - (Real.pi : ℂ) - 2 * z‖) * (1 / (aR - 1)) :=
              mul_le_mul_of_nonneg_left hsq.2 (by positivity)
        _ ≤ (4 * ‖1 - (Real.pi : ℂ) - 2 * z‖) * (1 / (N : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [one_div, one_div]
              exact inv_anti₀ hN_pos ha_sub_ge
        _ = (4 * ‖1 - (Real.pi : ℂ) - 2 * z‖) / (N : ℝ) := by rw [mul_one_div]
    have hzero : Tendsto (fun N : ℕ => (4 * ‖1 - (Real.pi : ℂ) - 2 * z‖) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact squeeze_zero_norm' (eventually_atTop.mpr ⟨K, hbound⟩) hzero
  -- Check π/2 + z ∉ ℤ
  have hw_not_int : ∀ m : ℤ, (Real.pi : ℂ) / 2 + z ≠ (m : ℂ) := by
    intro m hm
    by_cases hpos : 0 < m
    · apply hzpi
      refine ⟨0, (m - 1).toNat, Or.inl ?_⟩
      have hcast : ((m - 1).toNat : ℂ) = (m : ℂ) - 1 := by
        have : ((m - 1).toNat : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hcast]
      simp only [Nat.cast_zero, zero_add, one_mul]
      linear_combination -hm
    · apply hz
      refine ⟨0, (-m).toNat, Or.inr ?_⟩
      have hcast : ((-m).toNat : ℂ) = -(m : ℂ) := by
        have : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hcast]
      simp only [Nat.cast_zero, zero_add, one_mul]
      linear_combination hm
  have hpart1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
      (f₂Term z k - f₂Term (z + (Real.pi : ℂ)) k)) atTop
      (nhds (∑' k : ℕ, (f₂Term z k - f₂Term (z + (Real.pi : ℂ)) k))) :=
    hsum_diff.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hpart2 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
      (f₂Term z k - f₂Term (z + (Real.pi : ℂ)) k)) atTop
      (nhds (Complex.digamma ((Real.pi : ℂ) / 2 + z) - Complex.digamma (1 - ((Real.pi : ℂ) / 2 + z)))) := by
    simp_rw [htele]
    simpa using tendsto_const_nhds.add htail
  rw [hdiff, tendsto_nhds_unique hpart1 hpart2, digamma_reflection hw_not_int]
  congr 2
  ring

/-! ### Part 4: Radial regularization `f₁Reg` on the upper half-plane -/

private lemma norm_exp_log_r_add_two_I {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖Complex.exp (((Real.log r : ℂ) + 2 * Complex.I) * w)‖ =
      r ^ w.re * Real.exp (-2 * w.im) := by
  rw [Complex.norm_exp]
  have hre : (((Real.log r : ℂ) + 2 * Complex.I) * w).re = Real.log r * w.re + (-2 * w.im) := by
    simp [Complex.mul_re, Complex.add_re, Complex.add_im]
    ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos hr]

private lemma summable_qDigammaTerm_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw : r ^ w.re * Real.exp (-2 * w.im) < 1) :
    Summable (qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) w) := by
  set ρ : ℝ := r ^ w.re * Real.exp (-2 * w.im)
  have hρ_lt : ρ < 1 := hw
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hgeom : Summable (fun n : ℕ => (ρ / (1 - ρ)) * r ^ n) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  refine Summable.of_norm_bounded hgeom fun n => ?_
  set u : ℂ := Complex.exp (((Real.log r : ℂ) + 2 * Complex.I) * ((n : ℂ) + w))
  have hu_norm : ‖u‖ = ρ * r ^ n := by
    dsimp only [u]
    rw [norm_exp_log_r_add_two_I hr0]
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, zero_add]
    rw [Real.rpow_add hr0, Real.rpow_natCast]
    dsimp only [ρ]
    ring
  have hrn_le : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hu_le : ‖u‖ ≤ ρ := by
    rw [hu_norm]
    exact mul_le_of_le_one_right hρ_nonneg hrn_le
  have hden_ge : 1 - ρ ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at this
    linarith
  have hden_pos : 0 < 1 - ρ := by linarith
  rw [qDigammaTerm, norm_div]
  calc
    ‖u‖ / ‖1 - u‖ ≤ ‖u‖ / (1 - ρ) := div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_ge
    _ = (ρ / (1 - ρ)) * r ^ n := by rw [hu_norm]; ring

private lemma eventually_u0_lt_half_add_exp {w : ℂ} (hw : 0 < w.im) :
    ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1),
      0 < r ∧ r < 1 ∧
      r ^ w.re * Real.exp (-2 * w.im) ≤ (1 + Real.exp (-2 * w.im)) / 2 := by
  have he_lt : Real.exp (-2 * w.im) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmid : Real.exp (-2 * w.im) < (1 + Real.exp (-2 * w.im)) / 2 := by linarith
  have hcont : ContinuousAt (fun r : ℝ => r ^ w.re * Real.exp (-2 * w.im)) 1 := by
    have h1 : ContinuousAt (fun r : ℝ => r ^ w.re) 1 :=
      Real.continuousAt_rpow_const 1 w.re (Or.inl one_ne_zero)
    exact h1.mul continuousAt_const
  have htend : Tendsto (fun r : ℝ => r ^ w.re * Real.exp (-2 * w.im))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.exp (-2 * w.im))) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using h
  have h1 : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have h2 : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r < 1 := self_mem_nhdsWithin
  have h3 : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1),
      r ^ w.re * Real.exp (-2 * w.im) < (1 + Real.exp (-2 * w.im)) / 2 :=
    htend.eventually (gt_mem_nhds hmid)
  filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
  exact ⟨hr1, hr2, hr3.le⟩

private lemma tendsto_f₁Reg_add_one_sub {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun r : ℝ => f₁Reg r (z + 1) - f₁Reg r z)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Complex.tan z)) := by
  set a : ℂ := z + (Real.pi : ℂ) / 2
  have ha_im : 0 < a.im := by simp [a, hz]
  have hev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1),
      f₁Reg r (z + 1) - f₁Reg r z =
        Complex.I + ((Real.log r : ℂ) + 2 * Complex.I) *
          qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) a 0 := by
    filter_upwards [eventually_u0_lt_half_add_exp ha_im] with r ⟨hr0, hr1, hρ⟩
    have hρ_lt : r ^ a.re * Real.exp (-2 * a.im) < 1 := by
      have : Real.exp (-2 * a.im) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hsum := summable_qDigammaTerm_of_lt_one hr0 hr1 hρ_lt
    have hshift : (fun n : ℕ => qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) (z + 1 + (Real.pi : ℂ) / 2) n) =
        fun n : ℕ => qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) a (n + 1) := by
      ext n
      simp only [qDigammaTerm, a]
      congr 2 <;> push_cast <;> ring
    have htsum_eq : ∑' n : ℕ, qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) a n =
        qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) a 0 +
          ∑' n : ℕ, qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) a (n + 1) :=
      hsum.tsum_eq_zero_add
    simp only [f₁Reg, qDigammaReg]
    rw [hshift, htsum_eq]
    ring
  rw [tendsto_congr' hev]
  have hlog : Tendsto (fun r : ℝ => ((Real.log r : ℂ) + 2 * Complex.I))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (2 * Complex.I)) := by
    have h1 : Tendsto (fun r : ℝ => (Real.log r : ℂ)) (nhdsWithin 1 (Set.Iio 1)) (nhds (0 : ℂ)) := by
      have h0 := (Real.continuousAt_log one_ne_zero).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h0
    simpa using h1.add tendsto_const_nhds
  have hexp : Tendsto (fun r : ℝ => Complex.exp (((Real.log r : ℂ) + 2 * Complex.I) * ((0 : ℂ) + a)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-Complex.exp (2 * Complex.I * z))) := by
    have hmul := hlog.mul_const ((0 : ℂ) + a)
    have h1 : Tendsto (fun r : ℝ => Complex.exp (((Real.log r : ℂ) + 2 * Complex.I) * ((0 : ℂ) + a)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Complex.exp (2 * Complex.I * ((0 : ℂ) + a)))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp hmul
    have hval : Complex.exp (2 * Complex.I * ((0 : ℂ) + a)) = -Complex.exp (2 * Complex.I * z) := by
      have harg : 2 * Complex.I * ((0 : ℂ) + a) = 2 * Complex.I * z + (Real.pi : ℂ) * Complex.I := by
        dsimp only [a]; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rwa [hval] at h1
  have hden_ne : 1 - (-Complex.exp (2 * Complex.I * z)) ≠ 0 := by
    have hlt : ‖-Complex.exp (2 * Complex.I * z)‖ < 1 := by
      rw [norm_neg, Complex.norm_exp]
      have hre : (2 * Complex.I * z).re = -2 * z.im := by simp [Complex.mul_re]
      rw [hre]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    intro h
    have heq1 : -Complex.exp (2 * Complex.I * z) = 1 := (sub_eq_zero.mp h).symm
    have : ‖-Complex.exp (2 * Complex.I * z)‖ = 1 := by rw [heq1, norm_one]
    linarith
  have hterm : Tendsto (fun r : ℝ => qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) a 0)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((-Complex.exp (2 * Complex.I * z)) / (1 - (-Complex.exp (2 * Complex.I * z))))) := by
    have hsub : Tendsto (fun r : ℝ => 1 - Complex.exp (((Real.log r : ℂ) + 2 * Complex.I) * ((0 : ℂ) + a)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - (-Complex.exp (2 * Complex.I * z)))) :=
      tendsto_const_nhds.sub hexp
    have hdiv : Tendsto (fun r : ℝ =>
        Complex.exp (((Real.log r : ℂ) + 2 * Complex.I) * ((0 : ℂ) + a)) /
          (1 - Complex.exp (((Real.log r : ℂ) + 2 * Complex.I) * ((0 : ℂ) + a))))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds ((-Complex.exp (2 * Complex.I * z)) / (1 - (-Complex.exp (2 * Complex.I * z))))) :=
      hexp.div hsub hden_ne
    simpa only [qDigammaTerm, Nat.cast_zero] using hdiv
  have hfinal : Tendsto (fun r : ℝ => Complex.I + ((Real.log r : ℂ) + 2 * Complex.I) *
        qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) a 0)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Complex.I + 2 * Complex.I *
        ((-Complex.exp (2 * Complex.I * z)) / (1 - (-Complex.exp (2 * Complex.I * z)))))) :=
    tendsto_const_nhds.add (hlog.mul hterm)
  have htan_val : Complex.I + 2 * Complex.I *
      ((-Complex.exp (2 * Complex.I * z)) / (1 - (-Complex.exp (2 * Complex.I * z)))) =
      Complex.tan z := by
    have h1p : 1 + Complex.exp (2 * Complex.I * z) ≠ 0 := by simpa [sub_neg_eq_add] using hden_ne
    rw [Complex.tan, Complex.sin, Complex.cos]
    have he1 : Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I) =
        Complex.exp (-z * Complex.I) * (1 - Complex.exp (2 * Complex.I * z)) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; ring
    have he2 : Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I) =
        Complex.exp (-z * Complex.I) * (Complex.exp (2 * Complex.I * z) + 1) := by
      rw [mul_add, mul_one, ← Complex.exp_add]
      congr 2; ring
    rw [he1, he2]
    set E : ℂ := Complex.exp (2 * Complex.I * z)
    have hexp_ne : Complex.exp (-z * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hadd_ne : E + 1 ≠ 0 := by rwa [add_comm]
    field_simp [hexp_ne, h1p, hden_ne, hadd_ne, h2]
    ring
  rwa [htan_val] at hfinal

private lemma exp_w_pi_eq_rpow {r : ℝ} (hr : 0 < r) :
    Complex.exp (((Real.log r : ℂ) + 2 * Complex.I) * (Real.pi : ℂ)) = ((r ^ Real.pi : ℝ) : ℂ) := by
  have harg : ((Real.log r : ℂ) + 2 * Complex.I) * (Real.pi : ℂ) =
      ((Real.log r * Real.pi : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hr]

private lemma geom_partial_split (u : ℂ) (K : ℕ) (hu : 1 - u ≠ 0) :
    u / (1 - u) = (∑ k ∈ Finset.range K, u ^ (k + 1)) + u ^ (K + 1) / (1 - u) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp [hu]
    ring

private lemma tendsto_f₁Reg_add_pi_sub {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun r : ℝ => f₁Reg r (z + (Real.pi : ℂ)) - f₁Reg r z)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Complex.I * (Real.pi : ℂ))) := by
  set a : ℂ := z + (Real.pi : ℂ) / 2
  have ha_im : 0 < a.im := by simp [a, hz]
  have hdiff_eq : ∀ r : ℝ,
      f₁Reg r (z + (Real.pi : ℂ)) - f₁Reg r z =
        Complex.I * (Real.pi : ℂ) -
          ((Real.log r : ℂ) + 2 * Complex.I) *
            ((∑' n : ℕ, qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) (a + (Real.pi : ℂ)) n) -
              (∑' n : ℕ, qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) a n)) := by
    intro r
    simp only [f₁Reg, qDigammaReg, a]
    have heq : z + (Real.pi : ℂ) + (Real.pi : ℂ) / 2 = z + (Real.pi : ℂ) / 2 + (Real.pi : ℂ) := by ring
    rw [heq]
    ring
  simp_rw [hdiff_eq]
  suffices hzero : Tendsto (fun r : ℝ =>
      ((Real.log r : ℂ) + 2 * Complex.I) *
        ((∑' n : ℕ, qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) (a + (Real.pi : ℂ)) n) -
          (∑' n : ℕ, qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) a n)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) by
    simpa using tendsto_const_nhds.sub hzero
  -- ε-argument with fixed finite expansion order K
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ρ : ℝ := (1 + Real.exp (-2 * a.im)) / 2
  have he_lt : Real.exp (-2 * a.im) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  -- Choose K such that 24 * ρ ^ (K + 1) / (1 - ρ) ^ 2 < ε / 2
  have hρ_tend : Tendsto (fun K : ℕ => 24 * ρ ^ (K + 1) / (1 - ρ) ^ 2) atTop (nhds 0) := by
    have h1 : Tendsto (fun K : ℕ => ρ ^ (K + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).comp (tendsto_add_atTop_nat 1)
    simpa using (h1.const_mul 24).div_const ((1 - ρ) ^ 2)
  rcases (hρ_tend.eventually (gt_mem_nhds (half_pos hε))).exists with ⟨K, hK⟩
  -- For fixed K, the finite sum over k = 0..K-1 tends to 0 as r → 1⁻
  have hfin_tend : Tendsto (fun r : ℝ =>
      ((Real.log r : ℂ) + 2 * Complex.I) *
        ∑ k ∈ Finset.range K,
          ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) *
            Complex.exp (((k + 1 : ℕ) : ℂ) * (((Real.log r : ℂ) + 2 * Complex.I) * a)) /
              (1 - ((r : ℂ) * Complex.exp (2 * Complex.I)) ^ (k + 1))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hlog : Tendsto (fun r : ℝ => ((Real.log r : ℂ) + 2 * Complex.I))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (2 * Complex.I)) := by
      have h1 : Tendsto (fun r : ℝ => (Real.log r : ℂ)) (nhdsWithin 1 (Set.Iio 1)) (nhds (0 : ℂ)) := by
        have h0 := (Real.continuousAt_log one_ne_zero).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      simpa using h1.add tendsto_const_nhds
    have hsum_zero : Tendsto (fun r : ℝ =>
        ∑ k ∈ Finset.range K,
          ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) *
            Complex.exp (((k + 1 : ℕ) : ℂ) * (((Real.log r : ℂ) + 2 * Complex.I) * a)) /
              (1 - ((r : ℂ) * Complex.exp (2 * Complex.I)) ^ (k + 1))))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have heach : ∀ k ∈ Finset.range K,
          Tendsto (fun r : ℝ =>
            ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) *
              Complex.exp (((k + 1 : ℕ) : ℂ) * (((Real.log r : ℂ) + 2 * Complex.I) * a)) /
                (1 - ((r : ℂ) * Complex.exp (2 * Complex.I)) ^ (k + 1))))
            (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        intro k _
        have hrpi : Tendsto (fun r : ℝ => ((r ^ Real.pi : ℝ) : ℂ))
            (nhdsWithin 1 (Set.Iio 1)) (nhds (1 : ℂ)) := by
          have h1 : ContinuousAt (fun r : ℝ => r ^ Real.pi) 1 :=
            Real.continuousAt_rpow_const 1 Real.pi (Or.inl one_ne_zero)
          have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
          simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h2
        have hfac : Tendsto (fun r : ℝ => (((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1))
            (nhdsWithin 1 (Set.Iio 1)) (nhds (0 : ℂ)) := by
          simpa using (hrpi.pow (k + 1)).sub (tendsto_const_nhds (x := (1 : ℂ)))
        have hexp_a : Tendsto (fun r : ℝ =>
            Complex.exp (((k + 1 : ℕ) : ℂ) * (((Real.log r : ℂ) + 2 * Complex.I) * a)))
            (nhdsWithin 1 (Set.Iio 1))
            (nhds (Complex.exp (((k + 1 : ℕ) : ℂ) * (2 * Complex.I * a)))) := by
          exact Complex.continuous_exp.continuousAt.tendsto.comp
            ((hlog.mul_const a).const_mul ((k + 1 : ℕ) : ℂ))
        have hden : Tendsto (fun r : ℝ => 1 - ((r : ℂ) * Complex.exp (2 * Complex.I)) ^ (k + 1))
            (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - Complex.exp (2 * Complex.I) ^ (k + 1))) := by
          have hr_c : Tendsto (fun r : ℝ => (r : ℂ)) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
          simpa using tendsto_const_nhds.sub ((hr_c.mul_const (Complex.exp (2 * Complex.I))).pow (k + 1))
        have hden_ne : 1 - Complex.exp (2 * Complex.I) ^ (k + 1) ≠ 0 := by
          intro h
          have h1 : Complex.exp (2 * Complex.I) ^ (k + 1) = 1 := (sub_eq_zero.mp h).symm
          rw [← Complex.exp_nat_mul] at h1
          have harg : ((k + 1 : ℕ) : ℂ) * (2 * Complex.I) = 2 * Complex.I * ((k + 1 : ℕ) : ℂ) := by ring
          rw [harg] at h1
          exact exp_two_I_nat_ne_one (Nat.succ_ne_zero k) h1
        have hdiv : Tendsto (fun r : ℝ =>
            ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) *
              Complex.exp (((k + 1 : ℕ) : ℂ) * (((Real.log r : ℂ) + 2 * Complex.I) * a))) /
                (1 - ((r : ℂ) * Complex.exp (2 * Complex.I)) ^ (k + 1)))
            (nhdsWithin 1 (Set.Iio 1))
            (nhds (((0 : ℂ) * Complex.exp (((k + 1 : ℕ) : ℂ) * (2 * Complex.I * a))) /
              (1 - Complex.exp (2 * Complex.I) ^ (k + 1)))) :=
          (hfac.mul hexp_a).div hden hden_ne
        simpa only [zero_mul, zero_div] using hdiv
      simpa using tendsto_finsetSum (Finset.range K) heach
    simpa using hlog.mul hsum_zero
  -- Combine eventually conditions on r
  have hev_r_half : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), (1 / 2 : ℝ) < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_fin : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1),
      ‖((Real.log r : ℂ) + 2 * Complex.I) *
        ∑ k ∈ Finset.range K,
          ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) *
            Complex.exp (((k + 1 : ℕ) : ℂ) * (((Real.log r : ℂ) + 2 * Complex.I) * a)) /
              (1 - ((r : ℂ) * Complex.exp (2 * Complex.I)) ^ (k + 1)))‖ < ε / 2 := by
    have := (Metric.tendsto_nhds.mp hfin_tend) (ε / 2) (half_pos hε)
    filter_upwards [this] with r hr
    simpa [dist_zero_right] using hr
  filter_upwards [eventually_u0_lt_half_add_exp ha_im, hev_r_half, hev_fin] with
    r ⟨hr0, hr1, hρ_r⟩ hr_half hfin_r
  -- Setup for this r
  set w : ℂ := (Real.log r : ℂ) + 2 * Complex.I
  have ha_pi_re : (a + (Real.pi : ℂ)).re = a.re + Real.pi := by simp
  have ha_pi_im : (a + (Real.pi : ℂ)).im = a.im := by simp
  have hpi_rpow_le : r ^ Real.pi ≤ 1 := Real.rpow_le_one hr0.le hr1.le Real.pi_pos.le
  have hρ_a_lt : r ^ a.re * Real.exp (-2 * a.im) < 1 := lt_of_le_of_lt hρ_r hρ_lt
  have hρ_api_lt : r ^ (a + (Real.pi : ℂ)).re * Real.exp (-2 * (a + (Real.pi : ℂ)).im) < 1 := by
    rw [ha_pi_re, ha_pi_im, Real.rpow_add hr0]
    have : r ^ a.re * r ^ Real.pi * Real.exp (-2 * a.im) = r ^ Real.pi * (r ^ a.re * Real.exp (-2 * a.im)) := by ring
    rw [this]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hpi_rpow_le) hρ_a_lt
  have hsum1 := summable_qDigammaTerm_of_lt_one hr0 hr1 hρ_api_lt
  have hsum2 := summable_qDigammaTerm_of_lt_one hr0 hr1 hρ_a_lt
  -- Rewrite difference of tsums as tsum of differences
  rw [dist_zero_right, ← hsum1.tsum_sub hsum2]
  -- Split each term n into finite sum (k < K) + remainder
  let u : ℕ → ℂ := fun n => Complex.exp (w * ((n : ℂ) + a))
  have hu_pi : ∀ n : ℕ, Complex.exp (w * ((n : ℂ) + (a + (Real.pi : ℂ)))) = ((r ^ Real.pi : ℝ) : ℂ) * u n := by
    intro n
    dsimp only [u]
    have : w * ((n : ℂ) + (a + (Real.pi : ℂ))) = w * (Real.pi : ℂ) + w * ((n : ℂ) + a) := by ring
    rw [this, Complex.exp_add, exp_w_pi_eq_rpow hr0]
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ ρ * r ^ n := by
    intro n
    dsimp only [u, w]
    rw [norm_exp_log_r_add_two_I hr0]
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, zero_add]
    rw [Real.rpow_add hr0, Real.rpow_natCast]
    calc
      r ^ n * r ^ a.re * Real.exp (-2 * a.im)
          = (r ^ a.re * Real.exp (-2 * a.im)) * r ^ n := by ring
      _ ≤ ρ * r ^ n := mul_le_mul_of_nonneg_right hρ_r (pow_nonneg hr0.le n)
  have hu_lt1 : ∀ n : ℕ, ‖u n‖ ≤ ρ := fun n =>
    (hu_norm n).trans (mul_le_of_le_one_right hρ_pos.le (pow_le_one₀ hr0.le hr1.le))
  have hrpi_u_le : ∀ n : ℕ, ‖((r ^ Real.pi : ℝ) : ℂ) * u n‖ ≤ ρ := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hpi_rpow_le).trans (hu_lt1 n)
  let R : ℕ → ℂ := fun n =>
    (((r ^ Real.pi : ℝ) : ℂ) * u n) ^ (K + 1) / (1 - ((r ^ Real.pi : ℝ) : ℂ) * u n) -
      (u n) ^ (K + 1) / (1 - u n)
  let F : ℕ → ℂ := fun n =>
    ∑ k ∈ Finset.range K, ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) * (u n) ^ (k + 1))
  have hsplit_n : ∀ n : ℕ,
      qDigammaTerm w (a + (Real.pi : ℂ)) n - qDigammaTerm w a n = F n + R n := by
    intro n
    simp only [qDigammaTerm, hu_pi n]
    have h1ne : 1 - u n ≠ 0 := by
      intro h
      have heq1 : u n = 1 := (sub_eq_zero.mp h).symm
      have : ‖u n‖ = 1 := by rw [heq1, norm_one]
      linarith [hu_lt1 n]
    have h2ne : 1 - ((r ^ Real.pi : ℝ) : ℂ) * u n ≠ 0 := by
      intro h
      have heq1 : ((r ^ Real.pi : ℝ) : ℂ) * u n = 1 := (sub_eq_zero.mp h).symm
      have : ‖((r ^ Real.pi : ℝ) : ℂ) * u n‖ = 1 := by rw [heq1, norm_one]
      linarith [hrpi_u_le n]
    rw [geom_partial_split (((r ^ Real.pi : ℝ) : ℂ) * u n) K h2ne, geom_partial_split (u n) K h1ne]
    dsimp only [F, R]
    have hsub_fin : (∑ k ∈ Finset.range K, (((r ^ Real.pi : ℝ) : ℂ) * u n) ^ (k + 1)) -
        (∑ k ∈ Finset.range K, (u n) ^ (k + 1)) =
        ∑ k ∈ Finset.range K, ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) * (u n) ^ (k + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]; ring
    linear_combination hsub_fin
  -- Compute tsum F
  have hsum_uk : ∀ k : ℕ,
      Summable (fun n : ℕ => ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) * (u n) ^ (k + 1))) ∧
      (∑' n : ℕ, ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) * (u n) ^ (k + 1))) =
        ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) *
          Complex.exp (((k + 1 : ℕ) : ℂ) * (w * a)) /
            (1 - ((r : ℂ) * Complex.exp (2 * Complex.I)) ^ (k + 1))) := by
    intro k
    set q : ℂ := ((r : ℂ) * Complex.exp (2 * Complex.I)) ^ (k + 1)
    have hq_norm : ‖q‖ < 1 := by
      dsimp only [q]
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp]
      have hre2I : (2 * Complex.I).re = 0 := by simp
      rw [hre2I, Real.exp_zero, mul_one]
      exact pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k)
    have hu_pow : ∀ n : ℕ, (u n) ^ (k + 1) =
        Complex.exp (((k + 1 : ℕ) : ℂ) * (w * a)) * q ^ n := by
      intro n
      dsimp only [u, q]
      rw [← Complex.exp_nat_mul]
      have hexp_q : ((r : ℂ) * Complex.exp (2 * Complex.I)) = Complex.exp w := by
        dsimp only [w]
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]
      rw [hexp_q, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hgeom_q := summable_geometric_of_norm_lt_one hq_norm
    have hsum_k : Summable (fun n : ℕ => ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) * (u n) ^ (k + 1))) := by
      simp_rw [hu_pow, ← mul_assoc]
      exact hgeom_q.mul_left _
    refine ⟨hsum_k, ?_⟩
    simp_rw [hu_pow, ← mul_assoc]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq_norm, div_eq_mul_inv]
  have hsum_F : Summable F :=
    summable_sum fun k _ => (hsum_uk k).1
  have htsum_F : ∑' n : ℕ, F n =
      ∑ k ∈ Finset.range K,
        ((((r ^ Real.pi : ℝ) : ℂ) ^ (k + 1) - 1) *
          Complex.exp (((k + 1 : ℕ) : ℂ) * (w * a)) /
            (1 - ((r : ℂ) * Complex.exp (2 * Complex.I)) ^ (k + 1))) := by
    dsimp only [F]
    rw [Summable.tsum_finsetSum (fun k _ => (hsum_uk k).1)]
    refine Finset.sum_congr rfl fun k _ => (hsum_uk k).2
  -- Bound R n and tsum R
  set s : ℝ := r ^ (K + 1)
  have hs0 : 0 < s := pow_pos hr0 (K + 1)
  have hs1 : s < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero K)
  have hR_bound : ∀ n : ℕ,
      ‖R n‖ ≤ (2 * (1 - s ^ Real.pi) * ρ ^ (K + 1) / (1 - ρ) ^ 2) * s ^ n := by
    intro n
    have h1ne : 1 - u n ≠ 0 := by
      intro h
      have heq1 : u n = 1 := (sub_eq_zero.mp h).symm
      have : ‖u n‖ = 1 := by rw [heq1, norm_one]
      linarith [hu_lt1 n]
    have h2ne : 1 - ((r ^ Real.pi : ℝ) : ℂ) * u n ≠ 0 := by
      intro h
      have heq1 : ((r ^ Real.pi : ℝ) : ℂ) * u n = 1 := (sub_eq_zero.mp h).symm
      have : ‖((r ^ Real.pi : ℝ) : ℂ) * u n‖ = 1 := by rw [heq1, norm_one]
      linarith [hrpi_u_le n]
    have hR_eq : R n = (u n) ^ (K + 1) *
        ((((s ^ Real.pi : ℝ) : ℂ) - 1) + u n * (((r ^ Real.pi : ℝ) : ℂ) - ((s ^ Real.pi : ℝ) : ℂ))) /
        ((1 - ((r ^ Real.pi : ℝ) : ℂ) * u n) * (1 - u n)) := by
      dsimp only [R]
      have hs_pi : (((r ^ Real.pi : ℝ) : ℂ) ^ (K + 1)) = ((s ^ Real.pi : ℝ) : ℂ) := by
        dsimp only [s]
        norm_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
          mul_comm]
      rw [mul_pow, hs_pi]
      field_simp [h1ne, h2ne]
      ring
    rw [hR_eq, norm_div, norm_mul, norm_mul, norm_pow]
    have hspi_le : s ^ Real.pi ≤ 1 := Real.rpow_le_one hs0.le hs1.le Real.pi_pos.le
    have hspi_le_rpi : s ^ Real.pi ≤ r ^ Real.pi := by
      have hs_le_r : s ≤ r := by
        dsimp only [s]
        calc
          r ^ (K + 1) = r * r ^ K := by rw [pow_succ']
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1.le) hr0.le
          _ = r := mul_one r
      exact Real.rpow_le_rpow hs0.le hs_le_r Real.pi_pos.le
    have hnum1 : ‖((s ^ Real.pi : ℝ) : ℂ) - 1‖ = 1 - s ^ Real.pi := by
      rw [show ((s ^ Real.pi : ℝ) : ℂ) - 1 = ((s ^ Real.pi - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    have hnum2 : ‖u n * (((r ^ Real.pi : ℝ) : ℂ) - ((s ^ Real.pi : ℝ) : ℂ))‖ ≤ 1 - s ^ Real.pi := by
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hu1 : ‖u n‖ ≤ 1 := (hu_lt1 n).trans hρ_lt.le
      calc
        ‖u n‖ * (r ^ Real.pi - s ^ Real.pi) ≤ 1 * (r ^ Real.pi - s ^ Real.pi) :=
          mul_le_mul_of_nonneg_right hu1 (by linarith)
        _ ≤ 1 - s ^ Real.pi := by linarith
    have hnum_le : ‖(((s ^ Real.pi : ℝ) : ℂ) - 1) + u n * (((r ^ Real.pi : ℝ) : ℂ) - ((s ^ Real.pi : ℝ) : ℂ))‖ ≤
        2 * (1 - s ^ Real.pi) := by
      calc
        _ ≤ ‖((s ^ Real.pi : ℝ) : ℂ) - 1‖ + ‖u n * (((r ^ Real.pi : ℝ) : ℂ) - ((s ^ Real.pi : ℝ) : ℂ))‖ :=
          norm_add_le _ _
        _ ≤ (1 - s ^ Real.pi) + (1 - s ^ Real.pi) := add_le_add hnum1.le hnum2
        _ = 2 * (1 - s ^ Real.pi) := by ring
    have hu_pow_le : ‖u n‖ ^ (K + 1) ≤ ρ ^ (K + 1) * s ^ n := by
      calc
        ‖u n‖ ^ (K + 1) ≤ (ρ * r ^ n) ^ (K + 1) := pow_le_pow_left₀ (norm_nonneg _) (hu_norm n) _
        _ = ρ ^ (K + 1) * s ^ n := by
            rw [mul_pow, ← pow_mul, mul_comm n (K + 1), pow_mul]
    have hden1 : 1 - ρ ≤ ‖1 - u n‖ := by
      have := norm_sub_norm_le (1 : ℂ) (u n); rw [norm_one] at this; linarith [hu_lt1 n]
    have hden2 : 1 - ρ ≤ ‖1 - ((r ^ Real.pi : ℝ) : ℂ) * u n‖ := by
      have := norm_sub_norm_le (1 : ℂ) (((r ^ Real.pi : ℝ) : ℂ) * u n)
      rw [norm_one] at this; linarith [hrpi_u_le n]
    have hden_ge : (1 - ρ) ^ 2 ≤ ‖1 - ((r ^ Real.pi : ℝ) : ℂ) * u n‖ * ‖1 - u n‖ := by
      rw [sq]
      exact mul_le_mul hden2 hden1 (by linarith) (norm_nonneg _)
    calc
      ‖u n‖ ^ (K + 1) * ‖(((s ^ Real.pi : ℝ) : ℂ) - 1) + u n * (((r ^ Real.pi : ℝ) : ℂ) - ((s ^ Real.pi : ℝ) : ℂ))‖ /
          (‖1 - ((r ^ Real.pi : ℝ) : ℂ) * u n‖ * ‖1 - u n‖)
          ≤ (ρ ^ (K + 1) * s ^ n * (2 * (1 - s ^ Real.pi))) / (1 - ρ) ^ 2 := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hden_ge
            exact mul_le_mul hu_pow_le hnum_le (norm_nonneg _) (by positivity)
      _ = (2 * (1 - s ^ Real.pi) * ρ ^ (K + 1) / (1 - ρ) ^ 2) * s ^ n := by ring
  have hsum_R_norm : Summable (fun n : ℕ => ‖R n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hR_bound
      ((summable_geometric_of_lt_one hs0.le hs1).mul_left _)
  have hsum_R : Summable R := hsum_R_norm.of_norm
  have hR_tsum_le : ‖∑' n : ℕ, R n‖ ≤ 8 * ρ ^ (K + 1) / (1 - ρ) ^ 2 := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hs4_le : s ^ (4 : ℝ) ≤ s ^ Real.pi :=
      Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le hpi4
    have hratio : (1 - s ^ Real.pi) / (1 - s) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      have hs4 : s ^ (4 : ℝ) = s ^ (4 : ℕ) := Real.rpow_natCast s 4
      rw [hs4] at hs4_le
      have hfac : 1 - s ^ 4 = (1 - s) * (1 + s + s ^ 2 + s ^ 3) := by ring
      have hsum4 : 1 + s + s ^ 2 + s ^ 3 ≤ 4 := by nlinarith
      nlinarith
    calc
      ‖∑' n : ℕ, R n‖ ≤ ∑' n : ℕ, ‖R n‖ := norm_tsum_le_tsum_norm hsum_R_norm
      _ ≤ ∑' n : ℕ, (2 * (1 - s ^ Real.pi) * ρ ^ (K + 1) / (1 - ρ) ^ 2) * s ^ n :=
            hsum_R_norm.tsum_le_tsum hR_bound ((summable_geometric_of_lt_one hs0.le hs1).mul_left _)
      _ = (2 * (1 - s ^ Real.pi) * ρ ^ (K + 1) / (1 - ρ) ^ 2) * (1 - s)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hs0.le hs1]
      _ = 2 * ((1 - s ^ Real.pi) / (1 - s)) * (ρ ^ (K + 1) / (1 - ρ) ^ 2) := by ring
      _ ≤ 2 * 4 * (ρ ^ (K + 1) / (1 - ρ) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
      _ = 8 * ρ ^ (K + 1) / (1 - ρ) ^ 2 := by ring
  -- Bound ‖w‖ ≤ 3 for r ∈ (1/2, 1)
  have hw_le3 : ‖w‖ ≤ 3 := by
    dsimp only [w]
    have hlog_abs : |Real.log r| ≤ 1 := by
      have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1.le
      have hlog_ge : -1 ≤ Real.log r := by
        have he_ge : Real.exp (-1) ≤ r := by
          have : (2 : ℝ) ≤ Real.exp 1 := by
            linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [Real.exp_neg]
          have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) this
          linarith
        calc
          -1 = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
          _ ≤ Real.log r := Real.log_le_log (Real.exp_pos _) he_ge
      rw [abs_of_nonpos hlog_neg]
      linarith
    calc
      ‖(Real.log r : ℂ) + 2 * Complex.I‖ ≤ ‖(Real.log r : ℂ)‖ + ‖(2 * Complex.I : ℂ)‖ := norm_add_le _ _
      _ = |Real.log r| + 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 := by linarith
  -- Put finite part and tail together
  have htsum_split : ∑' n : ℕ, (qDigammaTerm w (a + (Real.pi : ℂ)) n - qDigammaTerm w a n) =
      (∑' n : ℕ, F n) + (∑' n : ℕ, R n) := by
    simp_rw [hsplit_n]
    exact hsum_F.tsum_add hsum_R
  rw [htsum_split, mul_add]
  have htail_lt : ‖w * ∑' n : ℕ, R n‖ < ε / 2 := by
    rw [norm_mul]
    calc
      ‖w‖ * ‖∑' n : ℕ, R n‖ ≤ 3 * (8 * ρ ^ (K + 1) / (1 - ρ) ^ 2) :=
        mul_le_mul hw_le3 hR_tsum_le (norm_nonneg _) (by positivity)
      _ = 24 * ρ ^ (K + 1) / (1 - ρ) ^ 2 := by ring
      _ < ε / 2 := hK
  have hfin_eq : ‖w * ∑' n : ℕ, F n‖ < ε / 2 := by
    rw [htsum_F]
    exact hfin_r
  calc
    ‖w * (∑' n : ℕ, F n) + w * (∑' n : ℕ, R n)‖
        ≤ ‖w * (∑' n : ℕ, F n)‖ + ‖w * (∑' n : ℕ, R n)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfin_eq htail_lt
    _ = ε := add_halves ε

/-! ### Part 5: Properties of the difference Δ on the upper half-plane and non-equality -/

private lemma not_mem_f₂Poles_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∉ f₂Poles := by
  rintro ⟨k, m, h | h⟩
  · have him := congrArg Complex.im h
    simp at him
    linarith
  · have him := congrArg Complex.im h
    simp at him
    linarith

private lemma delta_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.I * (Real.pi : ℂ) +
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * z) ≠ 0 := by
  set u : ℂ := (Real.pi : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * z
  have hu_im : 0 < u.im := by
    dsimp only [u]
    have : ((Real.pi : ℂ) ^ 2 / 2).im = 0 := by
      rw [show (Real.pi : ℂ) ^ 2 / 2 = ((Real.pi ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_im _
    rw [Complex.add_im, this, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact mul_pos Real.pi_pos hz
  have hexp_norm : ‖Complex.exp (2 * Complex.I * u)‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * Complex.I * u).re = -2 * u.im := by simp [Complex.mul_re]
    rw [hre]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1_sub_ne : 1 - Complex.exp (2 * Complex.I * u) ≠ 0 := by
    intro h
    have heq1 : Complex.exp (2 * Complex.I * u) = 1 := (sub_eq_zero.mp h).symm
    have : ‖Complex.exp (2 * Complex.I * u)‖ = 1 := by rw [heq1, norm_one]
    linarith
  have hval : Complex.I * (Real.pi : ℂ) + (Real.pi : ℂ) * Complex.cot u =
      (Real.pi : ℂ) * (2 * Complex.exp (2 * Complex.I * u)) /
        (Complex.I * (1 - Complex.exp (2 * Complex.I * u))) := by
    have h1 : Complex.I + Complex.cot u =
        2 * Complex.exp (2 * Complex.I * u) / (Complex.I * (1 - Complex.exp (2 * Complex.I * u))) := by
      rw [Complex.cot_eq_exp_ratio u]
      have hden : Complex.I * (1 - Complex.exp (2 * Complex.I * u)) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero h1_sub_ne
      rw [add_div' _ _ _ hden, div_eq_div_iff hden hden]
      linear_combination (1 - Complex.exp (2 * Complex.I * u)) * (Complex.I * (1 - Complex.exp (2 * Complex.I * u))) * Complex.I_sq
    calc
      Complex.I * (Real.pi : ℂ) + (Real.pi : ℂ) * Complex.cot u
          = (Real.pi : ℂ) * (Complex.I + Complex.cot u) := by ring
      _ = (Real.pi : ℂ) * (2 * Complex.exp (2 * Complex.I * u) /
            (Complex.I * (1 - Complex.exp (2 * Complex.I * u)))) := by rw [h1]
      _ = (Real.pi : ℂ) * (2 * Complex.exp (2 * Complex.I * u)) /
            (Complex.I * (1 - Complex.exp (2 * Complex.I * u))) := by ring
  rw [hval]
  refine div_ne_zero ?_ (mul_ne_zero Complex.I_ne_zero h1_sub_ne)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))

private lemma delta_fourier_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.I * (Real.pi : ℂ) +
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * z) =
    -2 * (Real.pi : ℂ) * Complex.I *
      ∑' n : ℕ,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((n : ℂ) + 1) * ((Real.pi : ℂ) / 2 + z))) := by
  let w : UpperHalfPlane := ⟨(Real.pi : ℂ) / 2 + z, by simp [hz]⟩
  have hcot := pi_mul_cot_pi_q_exp w
  have hw_arg : (Real.pi : ℂ) * (w : ℂ) = (Real.pi : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * z := by
    dsimp only [w]; ring
  rw [hw_arg] at hcot
  have hq_lt : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ))‖ < 1 :=
    UpperHalfPlane.norm_exp_two_pi_I_lt_one w
  have hsum := summable_geometric_of_norm_lt_one hq_lt
  have hsplit : ∑' n : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) ^ n =
      1 + ∑' n : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) ^ (n + 1) := by
    simpa using hsum.tsum_eq_zero_add
  have hpow : ∀ n : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) ^ (n + 1) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((n : ℂ) + 1) * ((Real.pi : ℂ) / 2 + z))) := by
    intro n
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp only [w]
    push_cast
    ring
  rw [hcot, hsplit]
  simp_rw [hpow]
  ring

end OMA.P_mo_71643

theorem OMA.solution : type_of% @OMA.S_mo_71643.main := by
  refine ⟨OMA.P_mo_71643.not_summable_qDigammaTerm_two_I,
    fun z _ => OMA.P_mo_71643.summable_f₂Term z,
    fun z hz hz1 => OMA.P_mo_71643.f₂_add_one_sub hz hz1,
    fun z hz hzpi => OMA.P_mo_71643.f₂_add_pi_sub hz hzpi,
    fun z hz => OMA.P_mo_71643.tendsto_f₁Reg_add_one_sub hz,
    fun z hz => OMA.P_mo_71643.tendsto_f₁Reg_add_pi_sub hz,
    ?_, ?_, ?_⟩
  · intro z hz
    have hzP : z ∉ f₂Poles := OMA.P_mo_71643.not_mem_f₂Poles_of_im_pos hz
    have hzpiP : z + (Real.pi : ℂ) ∉ f₂Poles :=
      OMA.P_mo_71643.not_mem_f₂Poles_of_im_pos (by simp [hz])
    have hf2 := OMA.P_mo_71643.f₂_add_pi_sub hzP hzpiP
    have hf1 := OMA.P_mo_71643.tendsto_f₁Reg_add_pi_sub hz
    refine ⟨?_, OMA.P_mo_71643.delta_ne_zero_of_im_pos hz,
      OMA.P_mo_71643.delta_fourier_of_im_pos hz⟩
    have hfun : (fun r : ℝ => (f₁Reg r (z + (Real.pi : ℂ)) - f₂ (z + (Real.pi : ℂ))) -
        (f₁Reg r z - f₂ z)) =
      fun r : ℝ => (f₁Reg r (z + (Real.pi : ℂ)) - f₁Reg r z) - (f₂ (z + (Real.pi : ℂ)) - f₂ z) := by
      ext r; ring
    rw [hfun]
    have h := hf1.sub (tendsto_const_nhds (x := f₂ (z + (Real.pi : ℂ)) - f₂ z))
    have hval : Complex.I * (Real.pi : ℂ) - (f₂ (z + (Real.pi : ℂ)) - f₂ z) =
        Complex.I * (Real.pi : ℂ) +
          (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * z) := by
      rw [hf2]
      ring
    rwa [hval] at h
  · rintro ⟨C, hC⟩
    have hz : (0 : ℝ) < Complex.I.im := by simp
    have hzpi : (0 : ℝ) < (Complex.I + (Real.pi : ℂ)).im := by simp
    have h1 := hC Complex.I hz
    have h2 := hC (Complex.I + (Real.pi : ℂ)) hzpi
    have hsub : Tendsto (fun r : ℝ =>
        (f₁Reg r (Complex.I + (Real.pi : ℂ)) + C r) - (f₁Reg r Complex.I + C r))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f₂ (Complex.I + (Real.pi : ℂ)) - f₂ Complex.I)) :=
      h2.sub h1
    have hsimp : (fun r : ℝ =>
        (f₁Reg r (Complex.I + (Real.pi : ℂ)) + C r) - (f₁Reg r Complex.I + C r)) =
      fun r : ℝ => f₁Reg r (Complex.I + (Real.pi : ℂ)) - f₁Reg r Complex.I := by
      ext r; ring
    rw [hsimp] at hsub
    have hf1 := OMA.P_mo_71643.tendsto_f₁Reg_add_pi_sub hz
    have heq : Complex.I * (Real.pi : ℂ) = f₂ (Complex.I + (Real.pi : ℂ)) - f₂ Complex.I :=
      tendsto_nhds_unique hf1 hsub
    have hf2 := OMA.P_mo_71643.f₂_add_pi_sub
      (OMA.P_mo_71643.not_mem_f₂Poles_of_im_pos hz)
      (OMA.P_mo_71643.not_mem_f₂Poles_of_im_pos hzpi)
    rw [hf2] at heq
    have hzero : Complex.I * (Real.pi : ℂ) +
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * Complex.I) = 0 := by
      linear_combination heq
    exact OMA.P_mo_71643.delta_ne_zero_of_im_pos hz hzero
  · intro Ψ hΨ
    rintro ⟨C, hC⟩
    have hz : (0 : ℝ) < Complex.I.im := by simp
    have hzpi : (0 : ℝ) < (Complex.I + (Real.pi : ℂ)).im := by simp
    have h1 := hC Complex.I hz
    have h2 := hC (Complex.I + (Real.pi : ℂ)) hzpi
    have hper : Ψ (Complex.I + (Real.pi : ℂ) + (Real.pi : ℂ) / 2) = Ψ (Complex.I + (Real.pi : ℂ) / 2) := by
      have : Complex.I + (Real.pi : ℂ) + (Real.pi : ℂ) / 2 =
          (Complex.I + (Real.pi : ℂ) / 2) + (Real.pi : ℂ) := by ring
      rw [this]
      exact hΨ (Complex.I + (Real.pi : ℂ) / 2) (by simp)
    have hf2 := OMA.P_mo_71643.f₂_add_pi_sub
      (OMA.P_mo_71643.not_mem_f₂Poles_of_im_pos hz)
      (OMA.P_mo_71643.not_mem_f₂Poles_of_im_pos hzpi)
    have heq : Complex.I * (Real.pi : ℂ) = f₂ (Complex.I + (Real.pi : ℂ)) - f₂ Complex.I := by
      rw [← h1, ← h2, hper]
      ring
    rw [hf2] at heq
    have hzero : Complex.I * (Real.pi : ℂ) +
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * Complex.I) = 0 := by
      linear_combination heq
    exact OMA.P_mo_71643.delta_ne_zero_of_im_pos hz hzero
