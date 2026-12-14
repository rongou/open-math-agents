import OMAStatements.S_mo_249101

/-!
# Regularity of distributions on the torus with square-summable Fourier coefficients

Proves `OMA.S_mo_249101.main`: if `K : TorusDistribution` satisfies
`∑' n : ℤ, ‖K (fourier n)‖ ^ 2 < ∞`, then `K` is represented by `f ∈ Lp ℂ 2 haarAddCircle`,
constructed via `fourierBasis.repr.symm` with Fourier coefficients `K (fourier (-n))`.
By repeated integration by parts (`fourierCoeffOn_of_hasDerivAt`), the Fourier coefficients of
any smooth function `g ∈ C^∞(Torus)` and its derivatives decay super-polynomially, so the
symmetric Fourier partial sums `S_N g` converge to `g` in every `C^m` seminorm. Passing to the
limit `N → ∞` yields `K g = ∫ t, f t * g t ∂haarAddCircle`.
-/

open MeasureTheory AddCircle Filter OMA.S_mo_249101
open scoped Topology

private lemma two_pi_fact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private instance : Fact (0 < 2 * Real.pi) := two_pi_fact

private noncomputable abbrev fc (g : Torus → ℂ) (n : ℤ) : ℂ :=
  @fourierCoeff (2 * Real.pi) two_pi_fact ℂ _ _ g n

private lemma fc_eq (g : Torus → ℂ) (n : ℤ) :
    fc g n = @fourierCoeff (2 * Real.pi) two_pi_fact ℂ _ _ g n := rfl

private noncomputable def liftFun (g : Torus → ℂ) (t : ℝ) : ℂ :=
  g (t : Torus)

private lemma liftFun_periodic (g : Torus → ℂ) :
    Function.Periodic (liftFun g) (2 * Real.pi) := by
  intro t
  exact congr_arg g (coe_add_period (2 * Real.pi) t)

private lemma norm_fourier_pt (n : ℤ) (x : Torus) :
    ‖fourier (T := 2 * Real.pi) n x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private lemma smoothOnTorus_zero : SmoothOnTorus (0 : Torus → ℂ) := by
  simpa [SmoothOnTorus] using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℂ)))

private lemma smoothOnTorus_add {f g : Torus → ℂ} (hf : SmoothOnTorus f) (hg : SmoothOnTorus g) :
    SmoothOnTorus (f + g) := by
  simpa [SmoothOnTorus] using hf.add hg

private lemma smoothOnTorus_sub {f g : Torus → ℂ} (hf : SmoothOnTorus f) (hg : SmoothOnTorus g) :
    SmoothOnTorus (f - g) := by
  simpa [SmoothOnTorus] using hf.sub hg

private lemma smoothOnTorus_smul (c : ℂ) {f : Torus → ℂ} (hf : SmoothOnTorus f) :
    SmoothOnTorus (c • f) := by
  simpa [SmoothOnTorus] using hf.const_smul c

private lemma smoothOnTorus_sum {ι : Type*} (s : Finset ι) (f : ι → Torus → ℂ)
    (hf : ∀ i ∈ s, SmoothOnTorus (f i)) : SmoothOnTorus (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smoothOnTorus_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact smoothOnTorus_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma smoothOnTorus_fourier (n : ℤ) :
    SmoothOnTorus (fourier (T := 2 * Real.pi) n) := by
  have hfn : (fun t : ℝ => (fourier (T := 2 * Real.pi) n (t : Torus))) =
      fun t : ℝ => Complex.exp ((Complex.I * (n : ℂ)) * (t : ℂ)) := by
    ext t
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => fourier (T := 2 * Real.pi) n (t : Torus))
  rw [hfn]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private lemma K_zero (K : TorusDistribution) : K 0 = 0 := by
  have h := K.map_smul' (0 : ℂ) 0 smoothOnTorus_zero
  simpa using h

private lemma K_sub (K : TorusDistribution) {f g : Torus → ℂ}
    (hf : SmoothOnTorus f) (hg : SmoothOnTorus g) :
    K (f - g) = K f - K g := by
  have hsub : f - g = f + (-1 : ℂ) • g := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub, K.map_add' f ((-1 : ℂ) • g) hf (smoothOnTorus_smul (-1) hg),
    K.map_smul' (-1) g hg]
  ring

private lemma K_sum (K : TorusDistribution) {ι : Type*} (s : Finset ι) (f : ι → Torus → ℂ)
    (hf : ∀ i ∈ s, SmoothOnTorus (f i)) :
    K (∑ i ∈ s, f i) = ∑ i ∈ s, K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using K_zero K
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [K.map_add' (f a) (∑ i ∈ s, f i) (hf a (Finset.mem_insert_self a s))
        (smoothOnTorus_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_of_smoothOnTorus {g : Torus → ℂ} (hg : SmoothOnTorus g) :
    Continuous g :=
  continuous_coinduced_dom.mpr hg.continuous

private lemma periodic_deriv {h : ℝ → ℂ} {T : ℝ} (hp : Function.Periodic h T) :
    Function.Periodic (deriv h) T := by
  intro t
  have h_eq : (fun s : ℝ => h (s + T)) = h := funext hp
  have h1 : deriv (fun s : ℝ => h (s + T)) t = deriv h (t + T) := by
    simpa using (deriv_comp_add_const h T t)
  rw [← h1, h_eq]

private lemma periodic_iteratedDeriv {h : ℝ → ℂ} {T : ℝ} (hp : Function.Periodic h T) (k : ℕ) :
    Function.Periodic (iteratedDeriv k h) T := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact periodic_deriv ih

private noncomputable def iterDerivTorus (k : ℕ) (g : Torus → ℂ) : Torus → ℂ :=
  (periodic_iteratedDeriv (liftFun_periodic g) k).lift

private lemma iterDerivTorus_coe (k : ℕ) (g : Torus → ℂ) (t : ℝ) :
    iterDerivTorus k g (t : Torus) = iteratedDeriv k (liftFun g) t :=
  (periodic_iteratedDeriv (liftFun_periodic g) k).lift_coe t

private lemma continuous_iterDerivTorus (k : ℕ) {g : Torus → ℂ} (hg : SmoothOnTorus g) :
    Continuous (iterDerivTorus k g) := by
  refine continuous_coinduced_dom.mpr ?_
  change Continuous (fun t : ℝ => iterDerivTorus k g (t : Torus))
  have h_eq : (fun t : ℝ => iterDerivTorus k g (t : Torus)) = iteratedDeriv k (liftFun g) :=
    funext (iterDerivTorus_coe k g)
  rw [h_eq]
  exact (hg.of_le (by exact_mod_cast le_top)).continuous_iteratedDeriv' k

private lemma exists_bound_iterDerivTorus (k : ℕ) {g : Torus → ℂ} (hg : SmoothOnTorus g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Torus, ‖iterDerivTorus k g x‖ ≤ M := by
  have hc : Continuous (fun t : ℝ => ‖iteratedDeriv k (liftFun g) t‖) :=
    ((hg.of_le (by exact_mod_cast le_top)).continuous_iteratedDeriv' k).norm
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩ hc.continuousOn
  refine ⟨‖iteratedDeriv k (liftFun g) t₀‖, norm_nonneg _, fun x => ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H r =>
      rw [iterDerivTorus_coe]
      let m : ℤ := ⌊r / (2 * Real.pi)⌋
      let s : ℝ := r - (m : ℝ) * (2 * Real.pi)
      have hs_mem : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 : (m : ℝ) ≤ r / (2 * Real.pi) := Int.floor_le _
        have h2 : r / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have hpi := Real.two_pi_pos
        constructor <;> dsimp [s]
        · have := (le_div_iff₀ hpi).mp h1
          linarith
        · have := (div_lt_iff₀ hpi).mp h2
          linarith
      have hper : iteratedDeriv k (liftFun g) s = iteratedDeriv k (liftFun g) r := by
        simpa [s, zsmul_eq_mul] using
          (periodic_iteratedDeriv (liftFun_periodic g) k).sub_zsmul_eq (x := r) m
      rw [← hper]
      exact ht₀ hs_mem

private lemma fourierCoeff_eq_fourierCoeffOn (k : ℕ) (g : Torus → ℂ) (n : ℤ) :
    fc (iterDerivTorus k g) n =
      fourierCoeffOn Real.two_pi_pos (iteratedDeriv k (liftFun g)) n := by
  rw [fc_eq, fourierCoeffOn_eq_integral,
    fourierCoeff_eq_intervalIntegral (iterDerivTorus k g) n 0, zero_add, sub_zero]
  refine congr_arg ((1 / (2 * Real.pi)) • ·) ?_
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [iterDerivTorus_coe]

private lemma fourierCoeff_iterDeriv_zero (k : ℕ) {g : Torus → ℂ} (hg : SmoothOnTorus g) :
    fc (iterDerivTorus (k + 1) g) 0 = 0 := by
  rw [fourierCoeff_eq_fourierCoeffOn, fourierCoeffOn_eq_integral]
  simp only [sub_zero, neg_zero, fourier_zero, one_smul]
  have hdiff : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (iteratedDeriv k (liftFun g)) (iteratedDeriv (k + 1) (liftFun g) x) x := by
    intro x _
    rw [iteratedDeriv_succ]
    have hd : DifferentiableAt ℝ (iteratedDeriv k (liftFun g)) x :=
      ((hg.of_le (by exact_mod_cast le_top)).differentiable_iteratedDeriv' k).differentiableAt
    exact hd.hasDerivAt
  have hint : IntervalIntegrable (iteratedDeriv (k + 1) (liftFun g)) volume 0 (2 * Real.pi) :=
    ((hg.of_le (by exact_mod_cast le_top)).continuous_iteratedDeriv' (k + 1)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint]
  have hper := periodic_iteratedDeriv (liftFun_periodic g) k 0
  rw [zero_add] at hper
  rw [hper, sub_self, smul_zero]

private lemma fourierCoeff_iterDeriv_succ_ne_zero (k : ℕ) {g : Torus → ℂ} (hg : SmoothOnTorus g)
    {n : ℤ} (hn : n ≠ 0) :
    fc (iterDerivTorus k g) n =
      (1 / (Complex.I * (n : ℂ))) *
        fc (iterDerivTorus (k + 1) g) n := by
  rw [fourierCoeff_eq_fourierCoeffOn, fourierCoeff_eq_fourierCoeffOn]
  have hdiff : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (iteratedDeriv k (liftFun g)) (iteratedDeriv (k + 1) (liftFun g) x) x := by
    intro x _
    rw [iteratedDeriv_succ]
    have hd : DifferentiableAt ℝ (iteratedDeriv k (liftFun g)) x :=
      ((hg.of_le (by exact_mod_cast le_top)).differentiable_iteratedDeriv' k).differentiableAt
    exact hd.hasDerivAt
  have hint : IntervalIntegrable (iteratedDeriv (k + 1) (liftFun g)) volume 0 (2 * Real.pi) :=
    ((hg.of_le (by exact_mod_cast le_top)).continuous_iteratedDeriv' (k + 1)).intervalIntegrable _ _
  rw [fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn hdiff hint]
  have hper := periodic_iteratedDeriv (liftFun_periodic g) k 0
  rw [zero_add] at hper
  rw [hper, sub_self, mul_zero, zero_sub]
  simp only [Complex.ofReal_zero, sub_zero]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  field_simp [hpi, hnC, Complex.I_ne_zero]

private lemma fourierCoeff_iterDeriv (k : ℕ) {g : Torus → ℂ} (hg : SmoothOnTorus g) (n : ℤ) :
    fc (iterDerivTorus k g) n =
      (Complex.I * (n : ℂ)) ^ k * fc g n := by
  induction k with
  | zero =>
      have h_eq : iterDerivTorus 0 g = g := by
        ext x
        induction x using QuotientAddGroup.induction_on with
        | H t => exact iterDerivTorus_coe 0 g t
      rw [h_eq, pow_zero, one_mul]
  | succ k ih =>
      by_cases hn : n = 0
      · subst hn
        rw [fourierCoeff_iterDeriv_zero k hg]
        simp
      · have hstep := fourierCoeff_iterDeriv_succ_ne_zero k hg hn
        have hnC : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
        have hsucc : fc (iterDerivTorus (k + 1) g) n =
            (Complex.I * (n : ℂ)) *
              fc (iterDerivTorus k g) n := by
          calc fc (iterDerivTorus (k + 1) g) n
              = (Complex.I * (n : ℂ)) *
                  ((1 / (Complex.I * (n : ℂ))) *
                    fc (iterDerivTorus (k + 1) g) n) := by
                  field_simp [hnC]
            _ = (Complex.I * (n : ℂ)) *
                  fc (iterDerivTorus k g) n := by
                  rw [← hstep]
        rw [hsucc, ih, pow_succ']
        ring

private lemma summable_norm_fourierCoeff_iterDeriv (j : ℕ) {g : Torus → ℂ} (hg : SmoothOnTorus g) :
    Summable (fun n : ℤ => ‖fc (iterDerivTorus j g) n‖) := by
  obtain ⟨M, _, hM⟩ := exists_bound_iterDerivTorus (j + 2) hg
  have hfc_bd : ∀ n : ℤ,
      ‖fc (iterDerivTorus (j + 2) g) n‖ ≤ M := by
    intro n
    rw [fc_eq, fourierCoeff_eq_intervalIntegral (iterDerivTorus (j + 2) g) n 0, zero_add]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div]
    have hint_bd : ‖∫ x in (0 : ℝ)..(2 * Real.pi), fourier (T := 2 * Real.pi) (-n) (x : Torus) •
        iterDerivTorus (j + 2) g (x : Torus)‖ ≤ M * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
      rw [smul_eq_mul, norm_mul, norm_fourier_pt, one_mul]
      exact hM _
    calc (2 * Real.pi)⁻¹ * ‖∫ x in (0 : ℝ)..(2 * Real.pi),
            fourier (T := 2 * Real.pi) (-n) (x : Torus) • iterDerivTorus (j + 2) g (x : Torus)‖
        ≤ (2 * Real.pi)⁻¹ * (M * |2 * Real.pi - 0|) :=
            mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = M := by
            rw [sub_zero, abs_of_pos Real.two_pi_pos]
            have hpi2 : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
            field_simp [hpi2]
  have h_inv2 : Summable (fun n : ℤ => M * (1 / ((n : ℝ) ^ 2))) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left M
  let bound : ℤ → ℝ := Function.update (fun n : ℤ => M * (1 / ((n : ℝ) ^ 2))) 0
    ‖fc (iterDerivTorus j g) 0‖
  have hbound_sum : Summable bound :=
    h_inv2.update 0 ‖fc (iterDerivTorus j g) 0‖
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hbound_sum
  by_cases hn : n = 0
  · subst hn
    simp [bound]
  · simp only [bound, Function.update_of_ne hn]
    have h1 := fourierCoeff_iterDeriv_succ_ne_zero j hg hn
    have h2 := fourierCoeff_iterDeriv_succ_ne_zero (j + 1) hg hn
    rw [h1, h2, norm_mul, norm_mul]
    have hn_norm : ‖(1 / (Complex.I * (n : ℂ)))‖ = (|((n : ℝ))|)⁻¹ := by
      rw [one_div, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    rw [hn_norm]
    have hM2 := hfc_bd n
    calc (|((n : ℝ))|)⁻¹ * ((|((n : ℝ))|)⁻¹ *
            ‖fc (iterDerivTorus (j + 2) g) n‖)
        ≤ (|((n : ℝ))|)⁻¹ * ((|((n : ℝ))|)⁻¹ * M) := by
            gcongr
      _ = M * (1 / ((n : ℝ) ^ 2)) := by
            rw [← mul_assoc, ← sq, inv_pow, sq_abs, one_div]
            ring

private lemma iteratedDeriv_fourier (j : ℕ) (n : ℤ) (t : ℝ) :
    iteratedDeriv j (fun x : ℝ => fourier (T := 2 * Real.pi) n (x : Torus)) t =
      (Complex.I * (n : ℂ)) ^ j * fourier (T := 2 * Real.pi) n (t : Torus) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv j (fun x : ℝ => fourier (T := 2 * Real.pi) n (x : Torus)) =
          fun x : ℝ => (Complex.I * (n : ℂ)) ^ j * fourier (T := 2 * Real.pi) n (x : Torus) :=
        funext ih
      rw [hfun]
      have hderiv : HasDerivAt (fun x : ℝ => fourier (T := 2 * Real.pi) n (x : Torus))
          ((Complex.I * (n : ℂ)) * fourier (T := 2 * Real.pi) n (t : Torus)) t := by
        have h := hasDerivAt_fourier (2 * Real.pi) n t
        convert h using 2
        push_cast
        field_simp [Real.pi_ne_zero]
      rw [(hderiv.const_mul ((Complex.I * (n : ℂ)) ^ j)).deriv, pow_succ']
      ring

private noncomputable def partialFourierSum (N : ℕ) (g : Torus → ℂ) : Torus → ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    fc g n • (fourier (T := 2 * Real.pi) n : Torus → ℂ)

private lemma smoothOnTorus_partialFourierSum (N : ℕ) (g : Torus → ℂ) :
    SmoothOnTorus (partialFourierSum N g) := by
  refine smoothOnTorus_sum _ _ fun n _ => ?_
  exact smoothOnTorus_smul _ (smoothOnTorus_fourier n)

private noncomputable def tailSum (N : ℕ) (a : ℤ → ℝ) : ℝ :=
  ∑' n : ↑((Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ)ᶜ, a n

private lemma iterDeriv_tail_bound (j N : ℕ) {g : Torus → ℂ} (hg : SmoothOnTorus g) (t : ℝ) :
    ‖iteratedDeriv j (liftFun (g - partialFourierSum N g)) t‖ ≤
      tailSum N (fun n => ‖fc (iterDerivTorus j g) n‖) := by
  let coeff := fc (iterDerivTorus j g)
  have hsum_norm : Summable (fun n : ℤ => ‖coeff n‖) :=
    summable_norm_fourierCoeff_iterDeriv j hg
  have hsum_coeff : Summable coeff := hsum_norm.of_norm
  let dfC : C(Torus, ℂ) := ⟨iterDerivTorus j g, continuous_iterDerivTorus j hg⟩
  have hfc_eq : ∀ n : ℤ, fourierCoeff dfC n = coeff n := fun _ => rfl
  have hhas : HasSum (fun n : ℤ => coeff n • fourier (T := 2 * Real.pi) n (t : Torus))
      (iteratedDeriv j (liftFun g) t) := by
    simpa [dfC, hfc_eq, iterDerivTorus_coe] using
      has_pointwise_sum_fourier_series_of_summable (f := dfC) hsum_coeff (t : Torus)
  have hdiff_lift : liftFun (g - partialFourierSum N g) =
      liftFun g - liftFun (partialFourierSum N g) := rfl
  have h_iter_sub : iteratedDeriv j (liftFun (g - partialFourierSum N g)) t =
      iteratedDeriv j (liftFun g) t - iteratedDeriv j (liftFun (partialFourierSum N g)) t := by
    rw [hdiff_lift]
    exact iteratedDeriv_sub (hg.contDiffAt.of_le (by exact_mod_cast le_top))
      ((smoothOnTorus_partialFourierSum N g).contDiffAt.of_le (by exact_mod_cast le_top))
  have h_iter_sum : iteratedDeriv j (liftFun (partialFourierSum N g)) t =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        coeff n • fourier (T := 2 * Real.pi) n (t : Torus) := by
    have hfun : liftFun (partialFourierSum N g) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fun x : ℝ => fc g n *
            fourier (T := 2 * Real.pi) n (x : Torus) := by
      ext x
      simp [liftFun, partialFourierSum, Finset.sum_apply, smul_eq_mul]
    rw [hfun]
    rw [iteratedDeriv_sum fun n _ =>
      (contDiff_const.mul (smoothOnTorus_fourier n)).contDiffAt.of_le (by exact_mod_cast le_top)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [iteratedDeriv_const_mul _ ((smoothOnTorus_fourier n).contDiffAt.of_le (by exact_mod_cast le_top))]
    rw [iteratedDeriv_fourier j n t]
    dsimp only [coeff]
    rw [fourierCoeff_iterDeriv j hg n]
    simp only [smul_eq_mul]
    ring
  rw [h_iter_sub, h_iter_sum]
  let term : ℤ → ℂ := fun n => coeff n • fourier (T := 2 * Real.pi) n (t : Torus)
  have hsum_term : Summable term := hhas.summable
  have hsplit := hsum_term.sum_add_tsum_compl (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
  have h_eq_compl : iteratedDeriv j (liftFun g) t -
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), term n =
      ∑' n : ↑((Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ)ᶜ, term n := by
    rw [← hhas.tsum_eq, ← hsplit]
    ring
  rw [h_eq_compl]
  have hnorm_term : ∀ n : ℤ, ‖term n‖ = ‖coeff n‖ := by
    intro n
    have hfn : ‖fourier (T := 2 * Real.pi) n (t : Torus)‖ = 1 := by
      rw [fourier_apply]
      exact Circle.norm_coe _
    calc ‖term n‖
        = ‖coeff n‖ * ‖fourier (T := 2 * Real.pi) n (t : Torus)‖ :=
            norm_mul (coeff n) (fourier (T := 2 * Real.pi) n (t : Torus))
      _ = ‖coeff n‖ := by rw [hfn, mul_one]
  have hsum_sub : Summable
      (fun n : ↑((Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ)ᶜ => ‖term n‖) :=
    (hsum_norm.congr fun n => (hnorm_term n).symm).subtype _
  dsimp [tailSum]
  calc ‖∑' n : ↑((Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ)ᶜ, term n‖
      ≤ ∑' n : ↑((Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ)ᶜ, ‖term n‖ :=
          norm_tsum_le_tsum_norm hsum_sub
    _ = ∑' n : ↑((Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ)ᶜ, ‖coeff n‖ := by
          refine tsum_congr fun n => hnorm_term n.1

private lemma tendsto_tail_tsum_zero {a : ℤ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a) :
    Tendsto (fun N : ℕ => tailSum N a) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (ha.hasSum (Metric.ball_mem_nhds _ hε))
  refine ⟨F.sup Int.natAbs, fun N hN => ?_⟩
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hFs : F ⊆ s := by
    intro x hx
    rw [Finset.mem_Icc]
    have hle : x.natAbs ≤ N := (Finset.le_sup hx).trans hN
    have habs : |x| ≤ (N : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr hle
    exact abs_le.mp habs
  have h1 : dist (∑ k ∈ s, a k) (∑' k, a k) < ε := hF s hFs
  have hsplit := ha.sum_add_tsum_compl (s := s)
  have htail_nonneg : 0 ≤ tailSum N a := tsum_nonneg fun n => ha0 n.1
  have htail_eq : |tailSum N a| = tailSum N a := abs_of_nonneg htail_nonneg
  have hdist : dist (∑ k ∈ s, a k) (∑' k, a k) = tailSum N a := by
    rw [Real.dist_eq, ← hsplit]
    dsimp [tailSum, s]
    rw [show (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k) -
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k +
          ∑' n : ↑((Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ)ᶜ, a n) =
        -(∑' n : ↑((Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ)ᶜ, a n) by ring]
    rw [abs_neg]
    exact abs_of_nonneg (tsum_nonneg fun n => ha0 n.1)
  rw [hdist] at h1
  rw [Real.dist_eq, sub_zero, htail_eq]
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_249101.main := by
  intro K hc_sum
  let c : ℤ → ℂ := fun n => K (fourier (T := 2 * Real.pi) (-n))
  have hc_sum' : Summable (fun n : ℤ => ‖c n‖ ^ 2) := by
    exact (Equiv.neg ℤ).summable_iff.mpr hc_sum
  have hc_memℓp : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using hc_sum'
  let cL2 : lp (fun _ : ℤ => ℂ) 2 := ⟨c, hc_memℓp⟩
  let f : Lp ℂ 2 (haarAddCircle : Measure Torus) :=
    (@fourierBasis (2 * Real.pi) two_pi_fact).repr.symm cL2
  refine ⟨f, fun g hg => ?_⟩
  have hf_fourier : ∀ n : ℤ,
      ∫ t : Torus, f t * fourier (T := 2 * Real.pi) n t ∂haarAddCircle =
        K (fourier (T := 2 * Real.pi) n) := by
    intro n
    have hcoeff : (@fourierBasis (2 * Real.pi) two_pi_fact).repr f (-n) =
        fourierCoeff f (-n) :=
      fourierBasis_repr f (-n)
    have hrepr : (@fourierBasis (2 * Real.pi) two_pi_fact).repr f (-n) = cL2 (-n) := by
      simp [f]
    have hfc_eq : fourierCoeff f (-n) =
        ∫ t : Torus, f t * fourier (T := 2 * Real.pi) n t ∂haarAddCircle := by
      rw [fourierCoeff]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [neg_neg, smul_eq_mul]
      ring
    rw [← hfc_eq, ← hcoeff, hrepr]
    simp [cL2, c]
  have hf_int_eq : ∀ N : ℕ,
      K (partialFourierSum N g) =
        ∫ t : Torus, f t * partialFourierSum N g t ∂haarAddCircle := by
    intro N
    have hK_eq : K (partialFourierSum N g) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fc g n *
            K (fourier (T := 2 * Real.pi) n) := by
      dsimp [partialFourierSum]
      rw [K_sum K _ _ fun n _ => smoothOnTorus_smul _ (smoothOnTorus_fourier n)]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact K.map_smul' _ _ (smoothOnTorus_fourier n)
    have hf_integrable : ∀ n : ℤ,
        Integrable (fun t : Torus => f t *
          (fc g n •
            fourier (T := 2 * Real.pi) n t)) haarAddCircle := by
      intro n
      have h1 : Integrable (fun t : Torus => f t) haarAddCircle :=
        (Lp.memLp f).integrable one_le_two
      have h2 : Continuous (fun t : Torus =>
          fc g n •
            fourier (T := 2 * Real.pi) n t) :=
        continuous_const.mul (fourier (T := 2 * Real.pi) n).continuous
      exact h1.mul_bdd (c := ‖fc g n‖)
        h2.aestronglyMeasurable
        (ae_of_all _ fun t => by
          rw [norm_smul, norm_fourier_pt, mul_one])
    have hI_eq : ∫ t : Torus, f t * partialFourierSum N g t ∂haarAddCircle =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fc g n *
            ∫ t : Torus, f t * fourier (T := 2 * Real.pi) n t ∂haarAddCircle := by
      have hfun : (fun t : Torus => f t * partialFourierSum N g t) =
          fun t : Torus => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (f t * (fc g n •
              fourier (T := 2 * Real.pi) n t)) := by
        ext t
        simp [partialFourierSum, Finset.sum_apply, Finset.mul_sum]
      rw [hfun, integral_finsetSum _ fun n _ => hf_integrable n]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hmul : (fun t : Torus => f t * (fc g n •
          fourier (T := 2 * Real.pi) n t)) =
          fun t : Torus => fc g n *
            (f t * fourier (T := 2 * Real.pi) n t) := by
        ext t; simp [smul_eq_mul]; ring
      rw [hmul, integral_const_mul]
    rw [hK_eq, hI_eq]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hf_fourier n]
  have hK_tendsto : Tendsto (fun N : ℕ => K (partialFourierSum N g)) atTop (nhds (K g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨m, C, hC, hbd⟩ := K.continuous'
    have h_diff_bd : ∀ N : ℕ, ‖K (partialFourierSum N g) - K g‖ ≤
        C * ∑ j ∈ Finset.range (m + 1),
          tailSum N (fun n => ‖fc (iterDerivTorus j g) n‖) := by
      intro N
      rw [norm_sub_rev, ← K_sub K hg (smoothOnTorus_partialFourierSum N g)]
      have hbd1 := hbd (g - partialFourierSum N g)
        (smoothOnTorus_sub hg (smoothOnTorus_partialFourierSum N g))
      refine hbd1.trans (mul_le_mul_of_nonneg_left ?_ hC)
      refine Finset.sum_le_sum fun j _ => ?_
      exact ciSup_le fun t => iterDeriv_tail_bound j N hg t
    have h_rhs_tendsto : Tendsto (fun N : ℕ =>
        C * ∑ j ∈ Finset.range (m + 1),
          tailSum N (fun n => ‖fc (iterDerivTorus j g) n‖))
        atTop (nhds 0) := by
      have hsum : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (m + 1),
          tailSum N (fun n => ‖fc (iterDerivTorus j g) n‖))
          atTop (nhds 0) := by
        simpa using tendsto_finsetSum (Finset.range (m + 1)) fun j _ =>
          tendsto_tail_tsum_zero (fun _ => norm_nonneg _)
            (summable_norm_fourierCoeff_iterDeriv j hg)
      simpa using hsum.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_tendsto
      (fun _ => norm_nonneg _) h_diff_bd
  have hI_tendsto : Tendsto (fun N : ℕ =>
      ∫ t : Torus, f t * partialFourierSum N g t ∂haarAddCircle)
      atTop (nhds (∫ t : Torus, f t * g t ∂haarAddCircle)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hf1 : Integrable (fun t : Torus => ‖f t‖) haarAddCircle :=
      ((Lp.memLp f).integrable one_le_two).norm
    obtain ⟨M0, _, hM0⟩ := exists_bound_iterDerivTorus 0 hg
    have hg_int : Integrable (fun t : Torus => f t * g t) haarAddCircle :=
      ((Lp.memLp f).integrable one_le_two).mul_bdd
        (continuous_of_smoothOnTorus hg).aestronglyMeasurable
        (ae_of_all _ fun t => by
          have : iterDerivTorus 0 g t = g t := by
            induction t using QuotientAddGroup.induction_on with
            | H r => exact iterDerivTorus_coe 0 g r
          rw [← this]
          exact hM0 t)
    have h_diff_bd : ∀ N : ℕ,
        ‖(∫ t : Torus, f t * partialFourierSum N g t ∂haarAddCircle) -
          ∫ t : Torus, f t * g t ∂haarAddCircle‖ ≤
        (∫ t : Torus, ‖f t‖ ∂haarAddCircle) *
          tailSum N (fun n => ‖fc (iterDerivTorus 0 g) n‖) := by
      intro N
      have hp_int : Integrable (fun t : Torus => f t * partialFourierSum N g t) haarAddCircle :=
        ((Lp.memLp f).integrable one_le_two).mul_bdd
          (c := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ‖fc g n‖)
          (continuous_of_smoothOnTorus (smoothOnTorus_partialFourierSum N g)).aestronglyMeasurable
          (ae_of_all _ fun t => by
            dsimp [partialFourierSum]
            rw [Finset.sum_apply]
            refine (norm_sum_le _ _).trans ?_
            exact Finset.sum_le_sum fun n _ => by
              rw [Pi.smul_apply, norm_smul, norm_fourier_pt, mul_one])
      rw [norm_sub_rev, ← integral_sub hg_int hp_int]
      have hfun_sub : (fun t : Torus => f t * g t - f t * partialFourierSum N g t) =
          fun t : Torus => f t * (g - partialFourierSum N g) t := by
        ext t; simp [mul_sub]
      rw [hfun_sub]
      let tail0 := tailSum N (fun n =>
        ‖fc (iterDerivTorus 0 g) n‖)
      calc ‖∫ t : Torus, f t * (g - partialFourierSum N g) t ∂haarAddCircle‖
          ≤ ∫ t : Torus, ‖f t * (g - partialFourierSum N g) t‖ ∂haarAddCircle :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ t : Torus, ‖f t‖ * tail0 ∂haarAddCircle := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (hf1.mul_const tail0) (ae_of_all _ fun t => ?_)
              dsimp only
              rw [norm_mul]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              induction t using QuotientAddGroup.induction_on with
              | H r =>
                  simpa [liftFun] using iterDeriv_tail_bound 0 N hg r
        _ = (∫ t : Torus, ‖f t‖ ∂haarAddCircle) * tail0 := integral_mul_const tail0 _
    have h_rhs_tendsto : Tendsto (fun N : ℕ =>
        (∫ t : Torus, ‖f t‖ ∂haarAddCircle) *
          tailSum N (fun n => ‖fc (iterDerivTorus 0 g) n‖))
        atTop (nhds 0) := by
      simpa using (tendsto_tail_tsum_zero (fun _ => norm_nonneg _)
        (summable_norm_fourierCoeff_iterDeriv 0 hg)).const_mul _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_tendsto
      (fun _ => norm_nonneg _) h_diff_bd
  have h_eq : (fun N : ℕ => K (partialFourierSum N g)) =
      fun N : ℕ => ∫ t : Torus, f t * partialFourierSum N g t ∂haarAddCircle :=
    funext hf_int_eq
  rw [h_eq] at hK_tendsto
  exact tendsto_nhds_unique hK_tendsto hI_tendsto
