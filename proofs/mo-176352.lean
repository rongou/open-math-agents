import OMAStatements.S_mo_176352
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory

private theorem norm_tendsto_zero_of_lyap_neg {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {lam : ℝ} (hlam : lam < 0)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < ‖g t‖)
    (hlyap : Filter.Tendsto (fun t : ℝ => Real.log ‖g t‖ / t) Filter.atTop (nhds lam)) :
    Filter.Tendsto g Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hhalf : lam < lam / 2 := by linarith
  have hev1 : ∀ᶠ t : ℝ in Filter.atTop, Real.log ‖g t‖ / t < lam / 2 :=
    hlyap.eventually (gt_mem_nhds hhalf)
  have hexp : Filter.Tendsto (fun t : ℝ => Real.exp ((lam / 2) * t)) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    rw [Filter.tendsto_atBot]
    intro b
    filter_upwards [Filter.eventually_ge_atTop (max 0 (b / (lam / 2)))] with t ht
    have h2 : b / (lam / 2) ≤ t := le_trans (le_max_right _ _) ht
    have hneg : lam / 2 < 0 := by linarith
    have := (div_le_iff_of_neg hneg).mp h2
    linarith
  refine squeeze_zero' (Filter.Eventually.of_forall (fun t => norm_nonneg (g t))) ?_ hexp
  filter_upwards [hev1, Filter.eventually_gt_atTop (0 : ℝ)] with t ht htp
  have hlog : Real.log ‖g t‖ ≤ (lam / 2) * t := by
    have := (div_lt_iff₀ htp).mp ht
    linarith
  have h1 := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (hpos t htp.le)] at h1

private theorem norm_tendsto_atTop_of_lyap_pos {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < ‖g t‖)
    (hlyap : Filter.Tendsto (fun t : ℝ => Real.log ‖g t‖ / t) Filter.atTop (nhds lam)) :
    ∀ M : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M < ‖g (n : ℝ)‖ := by
  intro M
  have hhalf : lam / 2 < lam := by linarith
  have hev1 : ∀ᶠ t : ℝ in Filter.atTop, lam / 2 < Real.log ‖g t‖ / t :=
    hlyap.eventually (lt_mem_nhds hhalf)
  rw [Filter.eventually_atTop] at hev1
  rcases hev1 with ⟨T₁, hT₁⟩
  let T : ℝ := max (max T₁ 1) ((Real.log (max M 1) + 1) / (lam / 2))
  refine ⟨Nat.ceil (max T 0) + 1, ?_⟩
  intro n hn
  have hn_gt_T : T < (n : ℝ) := by
    have h1 : max T 0 ≤ (Nat.ceil (max T 0) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max T 0) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 : T ≤ max T 0 := le_max_left _ _
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ max T₁ 1 := le_max_right _ _
    have h2 : max T₁ 1 ≤ T := le_max_left _ _
    linarith
  have hn_T1 : T₁ ≤ (n : ℝ) := by
    have h1 : T₁ ≤ max T₁ 1 := le_max_left _ _
    have h2 : max T₁ 1 ≤ T := le_max_left _ _
    linarith
  have hlt1 : lam / 2 < Real.log ‖g (n : ℝ)‖ / (n : ℝ) := hT₁ (n : ℝ) hn_T1
  have hlog : (lam / 2) * (n : ℝ) < Real.log ‖g (n : ℝ)‖ := by
    have := (lt_div_iff₀ hn_pos).mp hlt1
    linarith
  have hlogM : Real.log (max M 1) < (lam / 2) * (n : ℝ) := by
    have h1 : (Real.log (max M 1) + 1) / (lam / 2) ≤ T := le_max_right _ _
    have h2 : (Real.log (max M 1) + 1) / (lam / 2) < (n : ℝ) := lt_of_le_of_lt h1 hn_gt_T
    have h3 := (div_lt_iff₀ (by linarith : 0 < lam / 2)).mp h2
    linarith
  have hlt2 : Real.log (max M 1) < Real.log ‖g (n : ℝ)‖ := lt_trans hlogM hlog
  have hexp := Real.exp_lt_exp.mpr hlt2
  rw [Real.exp_log (by positivity), Real.exp_log (hpos (n : ℝ) hn_pos.le)] at hexp
  exact lt_of_le_of_lt (le_max_left M 1) hexp

theorem OMA.solution : type_of% @OMA.S_mo_176352.main := by
  intro Ω E _ _ μ _ u lam hlyap
  constructor
  · -- Part 1: lam < 0 implies u(t) → 0 a.s. and weak convergence to δ_0
    intro hlam
    have hae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun t : ℝ => u t ω) Filter.atTop (nhds 0) := by
      filter_upwards [hlyap] with ω ⟨hpos, hl⟩
      exact norm_tendsto_zero_of_lyap_neg hlam hpos hl
    refine ⟨hae, ?_⟩
    intro f C hcont hbound hmeas
    have hconst : ∫ _ω : Ω, f 0 ∂μ = f 0 := by
      simp [measure_univ]
    rw [← hconst]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Filter.Eventually.of_forall hmeas)
      (Filter.Eventually.of_forall (fun t => Filter.Eventually.of_forall (fun ω => hbound (u t ω))))
      (integrable_const C) ?_
    filter_upwards [hae] with ω hω
    exact (hcont.continuousAt.tendsto).comp hω
  · -- Part 2: tightness forces lam ≤ 0
    intro htight
    by_contra hgt
    have hlam : 0 < lam := lt_of_not_ge hgt
    rcases htight (1 / 2 : ENNReal) (by norm_num) with ⟨M, hM⟩
    let B : ℕ → Set Ω := fun N => ⋂ (n : ℕ) (_ : N ≤ n), {ω : Ω | M < ‖u (n : ℝ) ω‖}
    have hB_mono : Monotone B := by
      intro N₁ N₂ h12 ω hω
      simp only [B, Set.mem_iInter] at hω ⊢
      intro n hn
      exact hω n (le_trans h12 hn)
    have hB_le : ∀ N : ℕ, μ (B N) ≤ 1 / 2 := by
      intro N
      have hsub : B N ⊆ {ω : Ω | M < ‖u (N : ℝ) ω‖} := by
        intro ω hω
        simp only [B, Set.mem_iInter] at hω
        exact hω N le_rfl
      exact (measure_mono hsub).trans (hM (N : ℝ) (Nat.cast_nonneg N))
    have hU_le : μ (⋃ N : ℕ, B N) ≤ 1 / 2 := by
      rw [hB_mono.measure_iUnion]
      exact iSup_le hB_le
    have hae_mem : ∀ᵐ ω ∂μ, ω ∈ ⋃ N : ℕ, B N := by
      filter_upwards [hlyap] with ω ⟨hpos, hl⟩
      rcases norm_tendsto_atTop_of_lyap_pos hlam hpos hl M with ⟨N, hN⟩
      exact Set.mem_iUnion.mpr ⟨N, by simp only [B, Set.mem_iInter]; exact hN⟩
    have hU_one : μ (⋃ N : ℕ, B N) = 1 := by
      have hcompl : μ ((⋃ N : ℕ, B N)ᶜ) = 0 := ae_iff.mp hae_mem
      have h1 : μ Set.univ ≤ μ (⋃ N : ℕ, B N) + μ ((⋃ N : ℕ, B N)ᶜ) := by
        calc μ Set.univ = μ ((⋃ N : ℕ, B N) ∪ (⋃ N : ℕ, B N)ᶜ) := by rw [Set.union_compl_self]
          _ ≤ μ (⋃ N : ℕ, B N) + μ ((⋃ N : ℕ, B N)ᶜ) := measure_union_le _ _
      rw [measure_univ, hcompl, add_zero] at h1
      exact le_antisymm (by calc μ (⋃ N : ℕ, B N) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ) h1
    rw [hU_one] at hU_le
    have hlt : (1 / 2 : ENNReal) < 1 := by norm_num
    exact not_lt_of_ge hU_le hlt
