import OMAReductions.R_wp_furstenberg_R1_H2_R1

/-!
# Harmonic-Analysis Reduction of `wp-furstenberg.R1.H2.R1.H2`: `{2, 3}`-Coprime Non-Vanishing Fourier Mode

Reduces `OMA.R_wp_furstenberg_R1_H2_R1.H2` (atomless, Lebesgue-singular, jointly ergodic
`×2, ×3`-invariant probability measures that are ergodic for neither `×2` nor `×3`) via
Fourier analysis on the circle `AddCircle (1 : ℝ)`:

1. **Fourier invariance under `×2` and `×3`**: proves `∫ fourier n x ∂μ = ∫ fourier (k * n) x ∂μ`
   for every `MeasurePreserving (mulBy k) μ μ`, so all Fourier coefficients are invariant along
   multiplicative `⟨2, 3⟩`-orbits.
2. **Fourier uniqueness on `AddCircle (1 : ℝ)`**: using density of trigonometric polynomials
   (`span_fourier_closure_eq_top`) and Riesz–Markov uniqueness
   (`Measure.ext_of_integral_eq_on_compactlySupported`), proves that any probability measure `μ`
   with `∀ n ≠ 0, ∫ fourier n x ∂μ = 0` must equal Haar/Lebesgue measure `volume`, contradicting
   mutual singularity `μ ⟂ₘ volume`. In particular, all Rajchman (`c_n → 0`) and
   irrational-translation-invariant measures are unconditionally discharged.
3. **Extraction of a `{2, 3}`-coprime non-vanishing Fourier mode**: conjugates negative modes
   and strips factors of `2` and `3` to produce an explicit positive integer `k ≥ 1` with
   `¬ 2 ∣ k`, `¬ 3 ∣ k`, and `∫ fourier (k : ℤ) x ∂μ ≠ 0`.

Splits the remaining non-Rajchman singular core cleanly into:
* `H1`: fundamental mode non-vanishing (`∫ fourier (1 : ℤ) x ∂μ ≠ 0`, i.e., `k = 1`);
* `H2`: vanishing fundamental mode with a higher `{2, 3}`-coprime active harmonic
  (`∫ fourier (1 : ℤ) x ∂μ = 0 ∧ ∃ k : ℕ, 1 < k ∧ ¬ 2 ∣ k ∧ ¬ 3 ∣ k ∧ ∫ fourier (k : ℤ) x ∂μ ≠ 0`).
-/

namespace OMA.R_wp_furstenberg_R1_H2_R1_H2_R1

noncomputable section

open MeasureTheory Set Filter OMA.S_wp_furstenberg

private lemma fourier_mulBy (k : ℕ) (n : ℤ) (x : Circle1) :
    fourier (T := (1 : ℝ)) n (mulBy k x) = fourier (T := (1 : ℝ)) ((k : ℤ) * n) x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    have hmul : mulBy k (r : Circle1) = ((k : ℝ) * r : Circle1) := by
      simp only [mulBy, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [hmul, fourier_coe_apply, fourier_coe_apply]
    congr 1
    push_cast
    ring

private lemma integral_fourier_mulBy {μ : Measure Circle1} {k : ℕ}
    (hk : MeasurePreserving (mulBy k) μ μ) (n : ℤ) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) =
      ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * n) x ∂μ := by
  have hcont : Continuous (fun x : Circle1 => fourier (T := (1 : ℝ)) n x) := (fourier n).continuous
  have h1 : (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) =
      ∫ x : Circle1, fourier (T := (1 : ℝ)) n (mulBy k x) ∂μ := by
    conv_lhs => rw [← hk.map_eq]
    exact integral_map hk.measurable.aemeasurable hcont.aestronglyMeasurable
  rw [h1]
  congr 1
  ext x
  exact fourier_mulBy k n x

private lemma integral_fourier_volume_ne_zero (n : ℤ) (hn : n ≠ 0) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂(volume : Measure Circle1)) = 0 := by
  set a : Circle1 := (((1 : ℝ) / (2 * (n : ℝ)) : ℝ) : Circle1)
  have hshift : ∀ x : Circle1,
      fourier (T := (1 : ℝ)) n (x + a) = -fourier (T := (1 : ℝ)) n x := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      have hadd : (r : Circle1) + a = ((r + 1 / (2 * (n : ℝ)) : ℝ) : Circle1) := rfl
      rw [hadd, fourier_coe_apply, fourier_coe_apply]
      have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hexp : 2 * Real.pi * Complex.I * (n : ℂ) * ((r + 1 / (2 * (n : ℝ)) : ℝ) : ℂ) / (1 : ℝ) =
          2 * Real.pi * Complex.I * (n : ℂ) * (r : ℂ) / (1 : ℝ) + (Real.pi : ℂ) * Complex.I := by
        push_cast
        field_simp
      rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
  have hinv : (∫ x : Circle1, fourier (T := (1 : ℝ)) n (x + a) ∂(volume : Measure Circle1)) =
      ∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂(volume : Measure Circle1) :=
    integral_add_right_eq_self (fun x : Circle1 => fourier (T := (1 : ℝ)) n x) a
  have hneg : (∫ x : Circle1, fourier (T := (1 : ℝ)) n (x + a) ∂(volume : Measure Circle1)) =
      -(∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂(volume : Measure Circle1)) := by
    simp_rw [hshift, integral_neg]
  have h2 : (2 : ℂ) * (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂(volume : Measure Circle1)) = 0 := by
    linear_combination hneg - hinv
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma isProbabilityMeasure_volume_circle1 :
    IsProbabilityMeasure (volume : Measure Circle1) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact ⟨by simp [Circle1]⟩

private lemma eq_volume_of_integral_fourier_eq_zero (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (hzero : ∀ n : ℤ, n ≠ 0 → (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) = 0) :
    μ = volume := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure (volume : Measure Circle1) := isProbabilityMeasure_volume_circle1
  have hfourier_eq : ∀ n : ℤ,
      (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) =
        ∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂(volume : Measure Circle1) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : (fun x : Circle1 => fourier (T := (1 : ℝ)) 0 x) = fun _ => (1 : ℂ) := by
        ext x; simp
      rw [h0, integral_const, integral_const]
      simp
    · rw [hzero n hn, integral_fourier_volume_ne_zero n hn]
  have hspan_eq : ∀ g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
      (∫ x : Circle1, g x ∂μ) = ∫ x : Circle1, g x ∂(volume : Measure Circle1) := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨n, rfl⟩
      exact hfourier_eq n
    · simp
    · intro u v _ _ hu hv
      have huμ : Integrable u μ := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hvμ : Integrable v μ := v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have huν : Integrable u volume := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hvν : Integrable v volume := v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simpa [ContinuousMap.add_apply] using
        (integral_add huμ hvμ).trans ((congrArg₂ (· + ·) hu hv).trans (integral_add huν hvν).symm)
    · intro c u _ hu
      simpa [ContinuousMap.smul_apply] using
        (integral_smul c u).trans ((congrArg (c • ·) hu).trans (integral_smul c u).symm)
  have hallC : ∀ g : C(Circle1, ℂ),
      (∫ x : Circle1, g x ∂μ) = ∫ x : Circle1, g x ∂(volume : Measure Circle1) := by
    intro g
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hdense : g ∈ closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) : Set C(Circle1, ℂ)) := by
      have hmem : g ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
        rw [span_fourier_closure_eq_top]
        trivial
      exact hmem
    obtain ⟨h, hh_mem, hdist⟩ := Metric.mem_closure_iff.mp hdense (ε / 2) (by positivity)
    have hbd : ∀ (ν : Measure Circle1) [IsProbabilityMeasure ν] (u : C(Circle1, ℂ)),
        ‖∫ x : Circle1, u x ∂ν‖ ≤ ‖u‖ := by
      intro ν _ u
      calc
        ‖∫ x : Circle1, u x ∂ν‖ ≤ ∫ x : Circle1, ‖u x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _x : Circle1, ‖u‖ ∂ν := by
          refine integral_mono
            (u.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun x => ContinuousMap.norm_coe_le_norm u x
        _ = ‖u‖ := by simp
    have hdiff_μ : (∫ x : Circle1, g x ∂μ) - (∫ x : Circle1, h x ∂μ) =
        ∫ x : Circle1, (g - h) x ∂μ := by
      have hgμ : Integrable g μ := g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hhμ : Integrable h μ := h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simpa [ContinuousMap.sub_apply] using (integral_sub hgμ hhμ).symm
    have hdiff_ν : (∫ x : Circle1, g x ∂(volume : Measure Circle1)) -
        (∫ x : Circle1, h x ∂(volume : Measure Circle1)) =
        ∫ x : Circle1, (g - h) x ∂(volume : Measure Circle1) := by
      have hgν : Integrable g volume := g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hhν : Integrable h volume := h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simpa [ContinuousMap.sub_apply] using (integral_sub hgν hhν).symm
    have hnorm_gh : ‖g - h‖ < ε / 2 := by simpa [dist_eq_norm] using hdist
    rw [dist_eq_norm]
    have hrew : (∫ x : Circle1, g x ∂μ) - (∫ x : Circle1, g x ∂(volume : Measure Circle1)) =
        (∫ x : Circle1, (g - h) x ∂μ) - (∫ x : Circle1, (g - h) x ∂(volume : Measure Circle1)) := by
      rw [← hdiff_μ, ← hdiff_ν, hspan_eq h hh_mem]
      ring
    rw [hrew]
    calc
      ‖(∫ x : Circle1, (g - h) x ∂μ) - (∫ x : Circle1, (g - h) x ∂(volume : Measure Circle1))‖
          ≤ ‖∫ x : Circle1, (g - h) x ∂μ‖ + ‖∫ x : Circle1, (g - h) x ∂(volume : Measure Circle1)‖ :=
        norm_sub_le _ _
      _ ≤ ‖g - h‖ + ‖g - h‖ := add_le_add (hbd μ (g - h)) (hbd volume (g - h))
      _ ≤ ε := by linarith
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  let g : C(Circle1, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have heq := hallC g
  have hre := congrArg Complex.re heq
  have h1 : Complex.re (∫ x : Circle1, g x ∂μ) = ∫ x : Circle1, f x ∂μ := by
    have hfμ : Integrable (fun x : Circle1 => (f x : ℂ)) μ :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have := ContinuousLinearMap.integral_comp_comm Complex.reCLM hfμ
    simpa [g] using this.symm
  have h2 : Complex.re (∫ x : Circle1, g x ∂(volume : Measure Circle1)) =
      ∫ x : Circle1, f x ∂(volume : Measure Circle1) := by
    have hfν : Integrable (fun x : Circle1 => (f x : ℂ)) volume :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have := ContinuousLinearMap.integral_comp_comm Complex.reCLM hfν
    simpa [g] using this.symm
  linarith

private lemma integral_fourier_neg (μ : Measure Circle1) (n : ℤ) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) (-n) x ∂μ) =
      starRingEnd ℂ (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) := by
  have hpt : (fun x : Circle1 => fourier (T := (1 : ℝ)) (-n) x) =
      fun x => starRingEnd ℂ (fourier (T := (1 : ℝ)) n x) := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      push_cast
      ring
  rw [hpt, integral_conj]

private lemma strip_two_three {μ : Measure Circle1}
    (h2 : MeasurePreserving (mulBy 2) μ μ) (h3 : MeasurePreserving (mulBy 3) μ μ) :
    ∀ m : ℕ, 0 < m → (∫ x : Circle1, fourier (T := (1 : ℝ)) (m : ℤ) x ∂μ) ≠ 0 →
      ∃ k : ℕ, 0 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
        (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hne
    by_cases hdiv2 : 2 ∣ m
    · rcases hdiv2 with ⟨q, rfl⟩
      have hq_pos : 0 < q := by omega
      have hq_lt : q < 2 * q := by omega
      have hq_ne : (∫ x : Circle1, fourier (T := (1 : ℝ)) (q : ℤ) x ∂μ) ≠ 0 := by
        rw [integral_fourier_mulBy h2 (q : ℤ)]
        simpa [Nat.cast_mul] using hne
      exact ih q hq_lt hq_pos hq_ne
    · by_cases hdiv3 : 3 ∣ m
      · rcases hdiv3 with ⟨q, rfl⟩
        have hq_pos : 0 < q := by omega
        have hq_lt : q < 3 * q := by omega
        have hq_ne : (∫ x : Circle1, fourier (T := (1 : ℝ)) (q : ℤ) x ∂μ) ≠ 0 := by
          rw [integral_fourier_mulBy h3 (q : ℤ)]
          simpa [Nat.cast_mul] using hne
        exact ih q hq_lt hq_pos hq_ne
      · exact ⟨m, hm, hdiv2, hdiv3, hne⟩

private lemma exists_coprime_fourier_mode (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h2 : MeasurePreserving (mulBy 2) μ μ) (h3 : MeasurePreserving (mulBy 3) μ μ)
    (hsing : μ ⟂ₘ volume) :
    ∃ k : ℕ, 0 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 := by
  have hne_vol : μ ≠ volume := by
    intro heq
    rw [heq] at hsing
    obtain ⟨S, hSm, hS1, hS2⟩ := hsing
    have h1 : (volume : Measure Circle1) Set.univ = 0 := by
      rw [← Set.union_compl_self S]
      exact le_antisymm ((measure_union_le S Sᶜ).trans (by rw [hS1, hS2]; simp)) bot_le
    have : IsProbabilityMeasure (volume : Measure Circle1) := isProbabilityMeasure_volume_circle1
    have h2 : (volume : Measure Circle1) Set.univ = 1 := measure_univ
    rw [h2] at h1
    exact one_ne_zero h1
  have hex : ∃ n : ℤ, n ≠ 0 ∧ (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_vol (eq_volume_of_integral_fourier_eq_zero μ hall)
  obtain ⟨n, hn0, hn_ne⟩ := hex
  have hpos_mode : ∃ m : ℕ, 0 < m ∧ (∫ x : Circle1, fourier (T := (1 : ℝ)) (m : ℤ) x ∂μ) ≠ 0 := by
    by_cases hnonneg : 0 ≤ n
    · refine ⟨n.toNat, by omega, ?_⟩
      simpa [Int.toNat_of_nonneg hnonneg] using hn_ne
    · refine ⟨(-n).toNat, by omega, ?_⟩
      have heq : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      rw [heq, integral_fourier_neg]
      intro h0
      exact hn_ne (by simpa using congrArg (starRingEnd ℂ) h0)
  obtain ⟨m, hm_pos, hm_ne⟩ := hpos_mode
  exact strip_two_three h2 h3 m hm_pos hm_ne

/-- Non-ergodic singular core with non-vanishing fundamental Fourier mode `c₁(μ) ≠ 0`
(hence `c_{2^a 3^b}(μ) = c₁(μ) ≠ 0` for all `a, b`). -/
def H1 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    ¬ Ergodic (mulBy 2) μ → ¬ Ergodic (mulBy 3) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    (∫ x : Circle1, fourier (T := (1 : ℝ)) (1 : ℤ) x ∂μ) ≠ 0 → False

/-- Non-ergodic singular core with vanishing fundamental mode `c₁(μ) = 0` and an explicit
higher `{2, 3}`-coprime active Fourier harmonic `k > 1` (`¬ 2 ∣ k`, `¬ 3 ∣ k`, `c_k(μ) ≠ 0`). -/
def H2 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    ¬ Ergodic (mulBy 2) μ → ¬ Ergodic (mulBy 3) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    (∫ x : Circle1, fourier (T := (1 : ℝ)) (1 : ℤ) x ∂μ) = 0 →
    (∃ k : ℕ, 1 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0) → False

theorem main : H1 → H2 → OMA.R_wp_furstenberg_R1_H2_R1.H2 := by
  intro h1 h2 μ hprob hmul2 hmul3 hjerg hne2 hne3 hatom hsing
  have : IsProbabilityMeasure μ := hprob
  by_cases hc1 : (∫ x : Circle1, fourier (T := (1 : ℝ)) (1 : ℤ) x ∂μ) = 0
  · obtain ⟨k, hk_pos, hk2, hk3, hkne⟩ := exists_coprime_fourier_mode μ hmul2 hmul3 hsing
    have hk_gt1 : 1 < k := by
      by_contra hle
      have hk1 : k = 1 := by omega
      subst hk1
      exact hkne (by simpa using hc1)
    exact h2 μ hprob hmul2 hmul3 hjerg hne2 hne3 hatom hsing hc1 ⟨k, hk_gt1, hk2, hk3, hkne⟩
  · exact h1 μ hprob hmul2 hmul3 hjerg hne2 hne3 hatom hsing hc1

end

end OMA.R_wp_furstenberg_R1_H2_R1_H2_R1
