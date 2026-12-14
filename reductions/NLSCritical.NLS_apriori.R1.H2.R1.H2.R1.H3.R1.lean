import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1` of the minimal-energy rigidity step
`NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3` for the 3D energy-critical defocusing NLS.
Credit: @ssydyc2

- `H1` (Simultaneous continuous-scale tightness): under the minimal blowup hypotheses at `E > 0`,
  extract a uniform tightness modulus `R : ℝ → ℝ` and local Schwartz solutions of energy in
  `[(4/5)*E, (6/5)*E]` with continuous positive frequency scale `N` carrying arbitrarily large
  scale-invariant time `∫ N^2` and simultaneous tightness for all `η ≥ η₀`.
- `H2` (No exponential scale blowup / finite-time blowup exclusion): rules out families of
  simultaneously tight local Schwartz solutions with exponentially growing scale `N` in
  scale-invariant time `∫ N^2` (forward or backward).
- `H3` (No unbounded inverse-scale integral / soliton and slow-cascade exclusion): rules out
  families of simultaneously tight local Schwartz solutions with `N ≥ N₀ > 0` and arbitrarily
  large scale-invariant integral `N₀^3 * ∫ N⁻¹`.
- `H4` (No rapid frequency cascade): rules out families of simultaneously tight local Schwartz
  solutions with `N ≥ N₀ > 0`, `N(t₀) ≤ e * N₀`, arbitrarily large two-sided scale-invariant
  time `∫ N^2`, and uniformly bounded `N₀^3 * ∫ N⁻¹ ≤ K₁`.
- `main`: applies a scale-invariant minimum-value induction on `N` to classify into exponential
  scale blowup (`H2`), unbounded inverse-scale integral (`H3`), or rapid frequency cascade (`H4`),
  yielding a contradiction (`False.elim`).
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1

/-- Simultaneous continuous-scale tightness with arbitrarily large scale-invariant time `∫ N^2`. -/
def H1 : Prop :=
  ∀ E : ℝ, 0 < E →
    (∀ e : ℝ, e < E → ∃ M : ℝ, ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ e → NLSCritical.L10_local l s.u ≤ M) →
    (∀ ε > 0, ∀ M : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ E + ε ∧ M < NLSCritical.L10_local l s.u) →
    (∀ η > 0, ∃ R : ℝ, 1 ≤ R ∧ ∃ ε > 0, ∃ B > 0,
      ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
        NLSCritical.energy (s.u 0) ≤ E + ε →
        ∀ t ∈ Set.Icc (-l) l,
          B ≤ ∫ τ in Set.Icc (-l) t, ∫ y, ‖s.u τ y‖ ^ 10 →
          B ≤ ∫ τ in Set.Icc t l, ∫ y, ‖s.u τ y‖ ^ 10 →
          ∃ x : EuclideanSpace ℝ (Fin 3), ∃ N : ℝ, 0 < N ∧
            (∫ y in {y | R / N ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
    ∃ R : ℝ → ℝ, (∀ η > 0, 1 ≤ R η) ∧
      ∀ η₀ > 0, ∀ L : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
        ∃ a b : ℝ, -l ≤ a ∧ a < b ∧ b ≤ l ∧
        ∃ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) ∧ (∀ t ∈ Set.Icc a b, 0 < N t) ∧
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
          L ≤ ∫ t in Set.Icc a b, N t ^ 2 ∧
          ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)

/-- Finite-time blowup exclusion: no simultaneously tight family has exponential scale growth in
scale-invariant time `∫ N^2` (forward or backward). -/
def H2 : Prop :=
  ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > 0, 1 ≤ R η) → ∀ K₀ > 0,
    ¬ (∀ η₀ > 0, ∀ L : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      ∃ a b : ℝ, -l ≤ a ∧ a < b ∧ b ≤ l ∧
      ∃ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) ∧ (∀ t ∈ Set.Icc a b, 0 < N t) ∧
        (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
        L ≤ ∫ t in Set.Icc a b, N t ^ 2 ∧
        ((∀ t ∈ Set.Icc a b,
            N a * Real.exp ((∫ τ in Set.Icc a t, N τ ^ 2) / K₀ - 1) ≤ N t) ∨
         (∀ t ∈ Set.Icc a b,
            N b * Real.exp ((∫ τ in Set.Icc t b, N τ ^ 2) / K₀ - 1) ≤ N t)) ∧
        ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
          (∫ y in {y | R η / N t ≤ ‖y - x‖},
            ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
              (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
          (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
            ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η))

/-- Soliton and slow-cascade exclusion: no simultaneously tight family with scale bounded below
by `N₀ > 0` has arbitrarily large scale-invariant integral `N₀^3 * ∫ N⁻¹`. -/
def H3 : Prop :=
  ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > 0, 1 ≤ R η) →
    ¬ (∀ η₀ > 0, ∀ K : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      ∃ a b : ℝ, -l ≤ a ∧ a < b ∧ b ≤ l ∧
      ∃ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) ∧ ∃ N₀ > 0, (∀ t ∈ Set.Icc a b, N₀ ≤ N t) ∧
        (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
        K ≤ N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹ ∧
        ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
          (∫ y in {y | R η / N t ≤ ‖y - x‖},
            ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
              (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
          (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
            ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η))

/-- Rapid frequency cascade exclusion: no simultaneously tight family with scale bounded below by
`N₀ > 0`, `N(t₀) ≤ e * N₀`, and arbitrarily large two-sided scale-invariant time `∫ N^2` can have
uniformly bounded `N₀^3 * ∫ N⁻¹ ≤ K₁`. -/
def H4 : Prop :=
  ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > 0, 1 ≤ R η) → ∀ K₁ > 0,
    ¬ (∀ η₀ > 0, ∀ L : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      ∃ a t₀ b : ℝ, -l ≤ a ∧ a < t₀ ∧ t₀ < b ∧ b ≤ l ∧
      ∃ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) ∧ ∃ N₀ > 0, (∀ t ∈ Set.Icc a b, N₀ ≤ N t) ∧
        (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
        N t₀ ≤ Real.exp 1 * N₀ ∧
        L ≤ ∫ t in Set.Icc a t₀, N t ^ 2 ∧ L ≤ ∫ t in Set.Icc t₀ b, N t ^ 2 ∧
        N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹ ≤ K₁ ∧
        ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
          (∫ y in {y | R η / N t ≤ ‖y - x‖},
            ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
              (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
          (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
            ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η))

lemma scale_exp_growth_dichotomy {a b K₀ : ℝ} {n : ℕ} (hab : a < b) (hK₀ : 0 < K₀) (hn : 2 ≤ n)
    {N : ℝ → ℝ} (hN_cont : ContinuousOn N (Set.Icc a b)) (hN_pos : ∀ t ∈ Set.Icc a b, 0 < N t)
    (hS_large : 2 * (n : ℝ) * K₀ ≤ ∫ τ in Set.Icc a b, N τ ^ 2)
    (hno_window : ∀ u t₀ v : ℝ, a ≤ u → u < t₀ → t₀ < v → v ≤ b →
      K₀ ≤ ∫ τ in Set.Icc u t₀, N τ ^ 2 → K₀ ≤ ∫ τ in Set.Icc t₀ v, N τ ^ 2 →
      ∃ t' ∈ Set.Icc u v, N t' < N t₀ / Real.exp 1) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      ((n : ℝ) - 1) * K₀ ≤ ∫ τ in Set.Icc a' b', N τ ^ 2 ∧
      ((∀ t ∈ Set.Icc a' b',
          N a' * Real.exp ((∫ τ in Set.Icc a' t, N τ ^ 2) / K₀ - 1) ≤ N t) ∨
       (∀ t ∈ Set.Icc a' b',
          N b' * Real.exp ((∫ τ in Set.Icc t b', N τ ^ 2) / K₀ - 1) ≤ N t)) := by
  have hN2_cont : ContinuousOn (fun τ => N τ ^ 2) (Set.Icc a b) := hN_cont.pow 2
  have hN2_int : MeasureTheory.IntegrableOn (fun τ => N τ ^ 2) (Set.Icc a b) :=
    hN2_cont.integrableOn_Icc
  have hN2_ii : IntervalIntegrable (fun τ => N τ ^ 2) MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hN2_int
  let F : ℝ → ℝ := fun t => ∫ τ in a..t, N τ ^ 2
  have hF_eq : ∀ t ∈ Set.Icc a b, F t = ∫ τ in Set.Icc a t, N τ ^ 2 := by
    intro t ht
    rw [show F t = ∫ τ in a..t, N τ ^ 2 from rfl,
      intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hF_sub : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      ∫ τ in Set.Icc u v, N τ ^ 2 = F v - F u := by
    intro u v hu hv huv
    have h1 : IntervalIntegrable (fun τ => N τ ^ 2) MeasureTheory.volume a u :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
        (hN2_int.mono_set (Set.Icc_subset_Icc le_rfl hu.2))
    have h2 : IntervalIntegrable (fun τ => N τ ^ 2) MeasureTheory.volume u v :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
        (hN2_int.mono_set (Set.Icc_subset_Icc hu.1 hv.2))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
    dsimp only [F]
    linarith
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hN2_ii
      (Set.left_mem_uIcc (a := a) (b := b))
    simpa only [Set.uIcc_of_le hab.le, F] using h
  have hF_a : F a = 0 := intervalIntegral.integral_same
  have hF_b : F b = ∫ τ in Set.Icc a b, N τ ^ 2 := hF_eq b ⟨hab.le, le_rfl⟩
  have hF_strictMono : StrictMonoOn F (Set.Icc a b) := by
    intro u hu v hv huv
    have hdiff : F v - F u = ∫ τ in Set.Icc u v, N τ ^ 2 := (hF_sub hu hv huv.le).symm
    have hpos : 0 < ∫ τ in Set.Icc u v, N τ ^ 2 := by
      have hne : (Set.Icc u v).Nonempty := ⟨u, le_rfl, huv.le⟩
      obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn hne
        (hN2_cont.mono (Set.Icc_subset_Icc hu.1 hv.2))
      have hc_ab : c ∈ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2 hc_mem
      have hc_pos : 0 < N c ^ 2 := sq_pos_of_pos (hN_pos c hc_ab)
      have hle : ∫ _ in Set.Icc u v, N c ^ 2 ≤ ∫ τ in Set.Icc u v, N τ ^ 2 := by
        apply MeasureTheory.setIntegral_mono_on
        · exact MeasureTheory.integrableOn_const (by simp)
        · exact hN2_int.mono_set (Set.Icc_subset_Icc hu.1 hv.2)
        · exact measurableSet_Icc
        · intro τ hτ; exact hc_min hτ
      have hconst : ∫ _ in Set.Icc u v, N c ^ 2 = (v - u) * N c ^ 2 := by
        rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      rw [hconst] at hle
      exact lt_of_lt_of_le (mul_pos (by linarith) hc_pos) hle
    linarith
  have hF_mono : MonotoneOn F (Set.Icc a b) := hF_strictMono.monotoneOn
  have hIVT : ∀ s ∈ Set.Icc (0 : ℝ) (F b), ∃ t ∈ Set.Icc a b, F t = s := by
    intro s hs
    have hs' : s ∈ Set.Icc (F a) (F b) := by rwa [hF_a]
    exact intermediate_value_Icc hab.le hF_cont hs'
  let s_mid : ℝ := F b / 2
  have hnK_le : (n : ℝ) * K₀ ≤ s_mid := by dsimp only [s_mid]; linarith
  have hmid_mem : s_mid ∈ Set.Icc (0 : ℝ) (F b) := by
    have hnn : 0 ≤ (n : ℝ) * K₀ := by positivity
    dsimp only [s_mid]; exact ⟨by linarith, by linarith⟩
  obtain ⟨t_mid, ht_mid_mem, hFt_mid⟩ := hIVT s_mid hmid_mem
  let I : ℕ → Set ℝ := fun j =>
    {t ∈ Set.Icc a b | s_mid - ((n : ℝ) - (j : ℝ)) * K₀ ≤ F t ∧
      F t ≤ s_mid + ((n : ℝ) - (j : ℝ)) * K₀}
  have hI_sub : ∀ j, I j ⊆ Set.Icc a b := fun j _ ht => ht.1
  have hI_nonempty : ∀ j ≤ n, (I j).Nonempty := by
    intro j hj
    refine ⟨t_mid, ht_mid_mem, ?_, ?_⟩
    · have hle : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
      rw [hFt_mid]; nlinarith
    · have hle : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
      rw [hFt_mid]; nlinarith
  have hI_compact : ∀ j, IsCompact (I j) := by
    intro j
    have hclosed : IsClosed {t ∈ Set.Icc a b |
        s_mid - ((n : ℝ) - (j : ℝ)) * K₀ ≤ F t ∧ F t ≤ s_mid + ((n : ℝ) - (j : ℝ)) * K₀} := by
      have h1 : IsClosed (Set.Icc a b ∩ F ⁻¹' Set.Icc (s_mid - ((n : ℝ) - (j : ℝ)) * K₀)
          (s_mid + ((n : ℝ) - (j : ℝ)) * K₀)) :=
        hF_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
      have heq : {t ∈ Set.Icc a b |
          s_mid - ((n : ℝ) - (j : ℝ)) * K₀ ≤ F t ∧ F t ≤ s_mid + ((n : ℝ) - (j : ℝ)) * K₀} =
          Set.Icc a b ∩ F ⁻¹' Set.Icc (s_mid - ((n : ℝ) - (j : ℝ)) * K₀)
            (s_mid + ((n : ℝ) - (j : ℝ)) * K₀) := by
        ext t; simp [Set.mem_Icc]
      rw [heq]; exact h1
    exact isCompact_Icc.of_isClosed_subset hclosed (hI_sub j)
  have hex_min : ∀ j ≤ n, ∃ t_j ∈ I j, IsMinOn N (I j) t_j := by
    intro j hj
    exact (hI_compact j).exists_isMinOn (hI_nonempty j hj) (hN_cont.mono (hI_sub j))
  have hmin_step : ∀ j, 1 ≤ j → j ≤ n →
      ∀ t_prev ∈ I (j - 1), IsMinOn N (I (j - 1)) t_prev →
      ∀ t_curr ∈ I j, IsMinOn N (I j) t_curr →
      Real.exp 1 * N t_prev < N t_curr := by
    intro j hj1 hjn t_prev ht_prev hmin_prev t_curr ht_curr _
    have hcurr_ab : t_curr ∈ Set.Icc a b := ht_curr.1
    have hlo_mem : F t_curr - K₀ ∈ Set.Icc (0 : ℝ) (F b) := by
      have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
      have h1 : 0 ≤ s_mid - ((n : ℝ) - ((j : ℝ) - 1)) * K₀ := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        nlinarith
      have h2 : s_mid - ((n : ℝ) - ((j : ℝ) - 1)) * K₀ ≤ F t_curr - K₀ := by linarith [ht_curr.2.1]
      have h3 : F t_curr ≤ F b := hF_mono hcurr_ab ⟨hab.le, le_rfl⟩ hcurr_ab.2
      exact ⟨by linarith, by linarith⟩
    have hhi_mem : F t_curr + K₀ ∈ Set.Icc (0 : ℝ) (F b) := by
      have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
      have h1 : 0 ≤ F t_curr := by rw [← hF_a]; exact hF_mono ⟨le_rfl, hab.le⟩ hcurr_ab hcurr_ab.1
      have h2 : F t_curr + K₀ ≤ s_mid + ((n : ℝ) - ((j : ℝ) - 1)) * K₀ := by linarith [ht_curr.2.2]
      have h3 : s_mid + ((n : ℝ) - ((j : ℝ) - 1)) * K₀ ≤ F b := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        dsimp only [s_mid]; nlinarith
      exact ⟨by linarith, by linarith⟩
    obtain ⟨u, hu_ab, hFu⟩ := hIVT (F t_curr - K₀) hlo_mem
    obtain ⟨v, hv_ab, hFv⟩ := hIVT (F t_curr + K₀) hhi_mem
    have hut : u < t_curr := by
      by_contra hge; push Not at hge
      have := hF_mono hcurr_ab hu_ab hge
      linarith
    have htv : t_curr < v := by
      by_contra hge; push Not at hge
      have := hF_mono hv_ab hcurr_ab hge
      linarith
    have hInt_ut : ∫ τ in Set.Icc u t_curr, N τ ^ 2 = K₀ := by
      rw [hF_sub hu_ab hcurr_ab hut.le, hFu]; ring
    have hInt_tv : ∫ τ in Set.Icc t_curr v, N τ ^ 2 = K₀ := by
      rw [hF_sub hcurr_ab hv_ab htv.le, hFv]; ring
    obtain ⟨t', ht'_uv, hNt'⟩ :=
      hno_window u t_curr v hu_ab.1 hut htv hv_ab.2 hInt_ut.ge hInt_tv.ge
    have ht'_ab : t' ∈ Set.Icc a b := ⟨le_trans hu_ab.1 ht'_uv.1, le_trans ht'_uv.2 hv_ab.2⟩
    have ht'_prev : t' ∈ I (j - 1) := by
      refine ⟨ht'_ab, ?_, ?_⟩
      · have h1 : F u ≤ F t' := hF_mono hu_ab ht'_ab ht'_uv.1
        have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
        rw [hcast]; linarith [ht_curr.2.1, hFu]
      · have h1 : F t' ≤ F v := hF_mono ht'_ab hv_ab ht'_uv.2
        have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
        rw [hcast]; linarith [ht_curr.2.2, hFv]
    have hle_prev : N t_prev ≤ N t' := hmin_prev ht'_prev
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlt : N t_prev < N t_curr / Real.exp 1 := lt_of_le_of_lt hle_prev hNt'
    exact (lt_div_iff₀ he_pos).mp hlt |> fun h => by linarith
  obtain ⟨t_star, ht_star_I0, hmin0⟩ := hex_min 0 (Nat.zero_le n)
  have ht_star_ab : t_star ∈ Set.Icc a b := ht_star_I0.1
  have hlower : ∀ j ≤ n, ∀ t ∈ I j, N t_star * Real.exp (j : ℝ) ≤ N t := by
    intro j
    induction j with
    | zero =>
      intro _ t ht
      simp only [Nat.cast_zero, Real.exp_zero, mul_one]
      exact hmin0 ht
    | succ k ih =>
      intro hkn t ht
      obtain ⟨t_k, ht_k_mem, hmin_k⟩ := hex_min k (Nat.le_of_succ_le hkn)
      obtain ⟨t_k1, ht_k1_mem, hmin_k1⟩ := hex_min (k + 1) hkn
      have hstep := hmin_step (k + 1) (Nat.succ_pos k) hkn t_k ht_k_mem hmin_k t_k1 ht_k1_mem hmin_k1
      have hih := ih (Nat.le_of_succ_le hkn) t_k ht_k_mem
      have hle_t : N t_k1 ≤ N t := hmin_k1 ht
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast, Real.exp_add]
      have h1 : N t_star * (Real.exp (k : ℝ) * Real.exp 1) = Real.exp 1 * (N t_star * Real.exp (k : ℝ)) := by ring
      rw [h1]
      have h2 : Real.exp 1 * (N t_star * Real.exp (k : ℝ)) ≤ Real.exp 1 * N t_k :=
        mul_le_mul_of_nonneg_left hih (Real.exp_pos 1).le
      linarith
  have hnot_I1 : t_star ∉ I 1 := by
    intro hmem1
    have h1 := hlower 1 (by omega) t_star hmem1
    simp only [Nat.cast_one] at h1
    have hN_pos_star : 0 < N t_star := hN_pos t_star ht_star_ab
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have : N t_star * 1 < N t_star * Real.exp 1 := mul_lt_mul_of_pos_left he1 hN_pos_star
    linarith
  by_cases hside : F t_star ≤ s_mid
  · -- Left half: [t_star, t_mid]
    have hFt_star_lt : F t_star < s_mid - ((n : ℝ) - 1) * K₀ := by
      by_contra hge; push Not at hge
      apply hnot_I1
      refine ⟨ht_star_ab, by simpa using hge, ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      simp only [Nat.cast_one]; nlinarith
    have hlt_mid : t_star < t_mid := by
      by_contra hge; push Not at hge
      have := hF_mono ht_mid_mem ht_star_ab hge
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    refine ⟨t_star, t_mid, ht_star_ab.1, hlt_mid, ht_mid_mem.2, ?_, Or.inl ?_⟩
    · rw [hF_sub ht_star_ab ht_mid_mem hlt_mid.le, hFt_mid]; linarith
    · intro t ht
      have ht_ab : t ∈ Set.Icc a b := ⟨le_trans ht_star_ab.1 ht.1, le_trans ht.2 ht_mid_mem.2⟩
      have hσ_eq : ∫ τ in Set.Icc t_star t, N τ ^ 2 = F t - F t_star :=
        hF_sub ht_star_ab ht_ab ht.1
      have hσ_nn : 0 ≤ (F t - F t_star) / K₀ := by
        have : F t_star ≤ F t := hF_mono ht_star_ab ht_ab ht.1
        exact div_nonneg (by linarith) hK₀.le
      let j : ℕ := Nat.floor ((F t - F t_star) / K₀)
      have hj_le_val : (j : ℝ) ≤ (F t - F t_star) / K₀ := Nat.floor_le hσ_nn
      have hval_lt : (F t - F t_star) / K₀ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_le_n : j ≤ n := by
        have hFt_le : F t ≤ s_mid := by rw [← hFt_mid]; exact hF_mono ht_ab ht_mid_mem ht.2
        have hFstar_ge : s_mid - (n : ℝ) * K₀ ≤ F t_star := by
          simpa using ht_star_I0.2.1
        have hdiv_le : (F t - F t_star) / K₀ ≤ (n : ℝ) :=
          (div_le_iff₀ hK₀).mpr (by linarith)
        exact_mod_cast le_trans hj_le_val hdiv_le
      have ht_Ij : t ∈ I j := by
        refine ⟨ht_ab, ?_, ?_⟩
        · have hFstar_ge : s_mid - (n : ℝ) * K₀ ≤ F t_star := by simpa using ht_star_I0.2.1
          have hjK : (j : ℝ) * K₀ ≤ F t - F t_star := (le_div_iff₀ hK₀).mp hj_le_val
          linarith
        · have hFt_le : F t ≤ s_mid := by rw [← hFt_mid]; exact hF_mono ht_ab ht_mid_mem ht.2
          have hj_le_r : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_le_n
          nlinarith
      have hlow := hlower j hj_le_n t ht_Ij
      rw [hσ_eq]
      have hexp_le : Real.exp ((F t - F t_star) / K₀ - 1) ≤ Real.exp (j : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left hexp_le (hN_pos t_star ht_star_ab).le) hlow
  · -- Right half: [t_mid, t_star]
    push Not at hside
    have hFt_star_gt : s_mid + ((n : ℝ) - 1) * K₀ < F t_star := by
      by_contra hle; push Not at hle
      apply hnot_I1
      refine ⟨ht_star_ab, ?_, by simpa using hle⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      simp only [Nat.cast_one]; nlinarith
    have hmid_lt : t_mid < t_star := by
      by_contra hge; push Not at hge
      have := hF_mono ht_star_ab ht_mid_mem hge
      linarith
    refine ⟨t_mid, t_star, ht_mid_mem.1, hmid_lt, ht_star_ab.2, ?_, Or.inr ?_⟩
    · rw [hF_sub ht_mid_mem ht_star_ab hmid_lt.le, hFt_mid]; linarith
    · intro t ht
      have ht_ab : t ∈ Set.Icc a b := ⟨le_trans ht_mid_mem.1 ht.1, le_trans ht.2 ht_star_ab.2⟩
      have hσ_eq : ∫ τ in Set.Icc t t_star, N τ ^ 2 = F t_star - F t :=
        hF_sub ht_ab ht_star_ab ht.2
      have hσ_nn : 0 ≤ (F t_star - F t) / K₀ := by
        have : F t ≤ F t_star := hF_mono ht_ab ht_star_ab ht.2
        exact div_nonneg (by linarith) hK₀.le
      let j : ℕ := Nat.floor ((F t_star - F t) / K₀)
      have hj_le_val : (j : ℝ) ≤ (F t_star - F t) / K₀ := Nat.floor_le hσ_nn
      have hval_lt : (F t_star - F t) / K₀ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_le_n : j ≤ n := by
        have hFt_ge : s_mid ≤ F t := by rw [← hFt_mid]; exact hF_mono ht_mid_mem ht_ab ht.1
        have hFstar_le : F t_star ≤ s_mid + (n : ℝ) * K₀ := by simpa using ht_star_I0.2.2
        have hdiv_le : (F t_star - F t) / K₀ ≤ (n : ℝ) :=
          (div_le_iff₀ hK₀).mpr (by linarith)
        exact_mod_cast le_trans hj_le_val hdiv_le
      have ht_Ij : t ∈ I j := by
        refine ⟨ht_ab, ?_, ?_⟩
        · have hFt_ge : s_mid ≤ F t := by rw [← hFt_mid]; exact hF_mono ht_mid_mem ht_ab ht.1
          have hj_le_r : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_le_n
          nlinarith
        · have hFstar_le : F t_star ≤ s_mid + (n : ℝ) * K₀ := by simpa using ht_star_I0.2.2
          have hjK : (j : ℝ) * K₀ ≤ F t_star - F t := (le_div_iff₀ hK₀).mp hj_le_val
          linarith
      have hlow := hlower j hj_le_n t ht_Ij
      rw [hσ_eq]
      have hexp_le : Real.exp ((F t_star - F t) / K₀ - 1) ≤ Real.exp (j : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left hexp_le (hN_pos t_star ht_star_ab).le) hlow

theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 E hE hIH hfail hbulk
  exfalso
  obtain ⟨R, hR1, htight⟩ := h1 E hE hIH hfail hbulk
  by_cases hP :
      ∀ η₀ > 0, ∀ L : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
        ∃ a t₀ b : ℝ, -l ≤ a ∧ a < t₀ ∧ t₀ < b ∧ b ≤ l ∧
        ∃ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) ∧ ∃ N₀ > 0, (∀ t ∈ Set.Icc a b, N₀ ≤ N t) ∧
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
          N t₀ ≤ Real.exp 1 * N₀ ∧
          L ≤ ∫ t in Set.Icc a t₀, N t ^ 2 ∧ L ≤ ∫ t in Set.Icc t₀ b, N t ^ 2 ∧
          ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)
  · -- Case P: two-sided global lower-bounded scale exists
    by_cases hQ :
        ∀ η₀ > 0, ∀ K : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
          ∃ a b : ℝ, -l ≤ a ∧ a < b ∧ b ≤ l ∧
          ∃ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) ∧ ∃ N₀ > 0, (∀ t ∈ Set.Icc a b, N₀ ≤ N t) ∧
            (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
            K ≤ N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹ ∧
            ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
              (∫ y in {y | R η / N t ≤ ‖y - x‖},
                ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                  (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
              (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
                ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)
    · exact h3 E hE R hR1 hQ
    · push Not at hQ
      obtain ⟨η₁, hη₁, K₁_raw, hQ_bound⟩ := hQ
      let K₁ : ℝ := max K₁_raw 1
      have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      apply h4 E hE R hR1 K₁ hK₁_pos
      intro η₀ hη₀ L
      let η' : ℝ := min η₀ η₁
      have hη'_pos : 0 < η' := lt_min hη₀ hη₁
      obtain ⟨l, hl, s, a, t₀, b, hla, hat₀, ht₀b, hbl, N, hN_cont, N₀, hN₀, hN_ge,
        hE_lo, hE_hi, hNt₀, hL_left, hL_right, htight_s⟩ := hP η' hη'_pos L
      have hinv_le : N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹ ≤ K₁ := by
        by_contra hgt
        push Not at hgt
        obtain ⟨η, hη, t, ht, hbad⟩ := hQ_bound l hl s a b hla (lt_trans hat₀ ht₀b) hbl N hN_cont
          N₀ hN₀ hN_ge hE_lo hE_hi (le_trans (le_max_left _ _) hgt.le)
        obtain ⟨x, hx1, hx2⟩ := htight_s η (le_trans (min_le_right _ _) hη) t ht
        linarith [hbad x hx1]
      exact ⟨l, hl, s, a, t₀, b, hla, hat₀, ht₀b, hbl, N, hN_cont, N₀, hN₀, hN_ge,
        hE_lo, hE_hi, hNt₀, hL_left, hL_right, hinv_le,
        fun η hη t ht => htight_s η (le_trans (min_le_left _ _) hη) t ht⟩
  · -- Case ¬ P: exponential scale blowup
    push Not at hP
    obtain ⟨η₁, hη₁, K₀_raw, hP_no⟩ := hP
    let K₀ : ℝ := max K₀_raw 1
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    apply h2 E hE R hR1 K₀ hK₀_pos
    intro η₀ hη₀ L
    let η' : ℝ := min η₀ η₁
    have hη'_pos : 0 < η' := lt_min hη₀ hη₁
    let n : ℕ := max 2 (Nat.ceil (max L 0 / K₀) + 1)
    have hn2 : 2 ≤ n := le_max_left _ _
    have hnL : L ≤ ((n : ℝ) - 1) * K₀ := by
      have hceil : max L 0 / K₀ ≤ (Nat.ceil (max L 0 / K₀) : ℝ) := Nat.le_ceil _
      have hn_ge : (Nat.ceil (max L 0 / K₀) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast le_max_right 2 (Nat.ceil (max L 0 / K₀) + 1)
      have h1 : max L 0 ≤ ((n : ℝ) - 1) * K₀ := by
        have := (div_le_iff₀ hK₀_pos).mp (le_trans hceil (by linarith : (Nat.ceil (max L 0 / K₀) : ℝ) ≤ (n : ℝ) - 1))
        exact this
      exact le_trans (le_max_left L 0) h1
    obtain ⟨l, hl, s, a, b, hla, hab, hbl, N, hN_cont, hN_pos, hE_lo, hE_hi, hS_large, htight_s⟩ :=
      htight η' hη'_pos (2 * (n : ℝ) * K₀)
    have hno_window : ∀ u t₀ v : ℝ, a ≤ u → u < t₀ → t₀ < v → v ≤ b →
        K₀ ≤ ∫ τ in Set.Icc u t₀, N τ ^ 2 → K₀ ≤ ∫ τ in Set.Icc t₀ v, N τ ^ 2 →
        ∃ t' ∈ Set.Icc u v, N t' < N t₀ / Real.exp 1 := by
      intro u t₀ v hau hut htv hvb hInt_l hInt_r
      by_contra hge
      push Not at hge
      have ht₀_ab : t₀ ∈ Set.Icc a b := ⟨le_trans hau hut.le, le_trans htv.le hvb⟩
      have hN₀_pos : 0 < N t₀ / Real.exp 1 := div_pos (hN_pos t₀ ht₀_ab) (Real.exp_pos 1)
      have huv_sub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
      have hNt₀_eq : N t₀ ≤ Real.exp 1 * (N t₀ / Real.exp 1) := by
        rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne']
      obtain ⟨η, hη, t, ht, hbad⟩ :=
        hP_no l hl s u t₀ v (le_trans hla hau) hut htv (le_trans hvb hbl) N
          (hN_cont.mono huv_sub) (N t₀ / Real.exp 1) hN₀_pos hge hE_lo hE_hi hNt₀_eq
          (le_trans (le_max_left _ _) hInt_l) (le_trans (le_max_left _ _) hInt_r)
      obtain ⟨x, hx1, hx2⟩ := htight_s η (le_trans (min_le_right _ _) hη) t (huv_sub ht)
      linarith [hbad x hx1]
    obtain ⟨a', b', haa', ha'b', hb'b, hL_sub, hexp⟩ :=
      scale_exp_growth_dichotomy hab hK₀_pos hn2 hN_cont hN_pos hS_large hno_window
    have hsub : Set.Icc a' b' ⊆ Set.Icc a b := Set.Icc_subset_Icc haa' hb'b
    exact ⟨l, hl, s, a', b', le_trans hla haa', ha'b', le_trans hb'b hbl, N,
      hN_cont.mono hsub, fun t ht => hN_pos t (hsub ht), hE_lo, hE_hi,
      le_trans hnL hL_sub, hexp,
      fun η hη t ht => htight_s η (le_trans (min_le_left _ _) hη) t (hsub ht)⟩

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1
