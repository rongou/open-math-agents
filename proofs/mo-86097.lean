import OMAStatements.S_mo_86097
import Mathlib

open Filter Topology Finset

theorem cz_mean_cast (a : ℕ → ℚ) (n : ℕ) :
    ((OMA.S_mo_86097.cesaroMean a n : ℚ) : ℝ) = (∑ k ∈ range (n + 1), (a k : ℝ)) / (n + 1 : ℝ) := by
  simp [OMA.S_mo_86097.cesaroMean]

theorem cz_cesaro {u : ℕ → ℚ} {l : ℝ} (h : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n => ((OMA.S_mo_86097.cesaroMean u n : ℚ) : ℝ)) atTop (𝓝 l) := by
  have := h.cesaro.comp (tendsto_add_atTop_nat 1)
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, cz_mean_cast]
  push_cast
  rw [div_eq_inv_mul]

noncomputable def czL : OMA.S_mo_86097.cesaroSpace →ₗ[ℚ] ℝ where
  toFun a := limUnder atTop (fun n => ((OMA.S_mo_86097.cesaroMean a.1 n : ℚ) : ℝ))
  map_add' a b := by
    obtain ⟨La, ha⟩ := a.2
    obtain ⟨Lb, hb⟩ := b.2
    have hab : Tendsto (fun n => ((OMA.S_mo_86097.cesaroMean (a + b).1 n : ℚ) : ℝ)) atTop
        (𝓝 (La + Lb)) := by
      refine (ha.add hb).congr fun n => ?_
      simp only [cz_mean_cast, Submodule.coe_add, Pi.add_apply]
      push_cast
      rw [Finset.sum_add_distrib, add_div]
    rw [hab.limUnder_eq, ha.limUnder_eq, hb.limUnder_eq]
  map_smul' c a := by
    obtain ⟨La, ha⟩ := a.2
    have hca : Tendsto (fun n => ((OMA.S_mo_86097.cesaroMean (c • a).1 n : ℚ) : ℝ)) atTop
        (𝓝 ((c : ℝ) * La)) := by
      refine (ha.const_mul (c : ℝ)).congr fun n => ?_
      simp only [cz_mean_cast, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hca.limUnder_eq, ha.limUnder_eq]
    simp [Rat.smul_def]

theorem czL_tendsto (a : OMA.S_mo_86097.cesaroSpace) :
    Tendsto (fun n => ((OMA.S_mo_86097.cesaroMean a.1 n : ℚ) : ℝ)) atTop (𝓝 (czL a)) := by
  obtain ⟨La, ha⟩ := a.2
  have : czL a = La := ha.limUnder_eq
  rw [this]; exact ha

theorem czL_ker : LinearMap.ker czL = OMA.S_mo_86097.cesaroZeroSubmodule := by
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have := czL_tendsto a
    rw [h] at this
    exact this
  · intro h
    exact tendsto_nhds_unique (czL_tendsto a) h

theorem czL_surj : Function.Surjective czL := by
  intro r
  set q : ℕ → ℚ := fun n => (⌊r * (n + 1)⌋ : ℚ) / (n + 1) with hq
  have hq_t : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 r) := by
    have h1 : Tendsto (fun n : ℕ => r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · have hn : (0 : ℝ) < n + 1 := by positivity
      simp only [hq]
      push_cast
      have := Int.lt_floor_add_one (r * (n + 1))
      rw [show r - 1 / ((n : ℝ) + 1) = (r * (n + 1) - 1) / (n + 1) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hn.le
    · have hn : (0 : ℝ) < n + 1 := by positivity
      simp only [hq]
      push_cast
      rw [div_le_iff₀ hn]
      exact Int.floor_le _
  have hmem : q ∈ OMA.S_mo_86097.cesaroSpace := ⟨r, cz_cesaro hq_t⟩
  exact ⟨⟨q, hmem⟩, tendsto_nhds_unique (czL_tendsto _) (cz_cesaro hq_t)⟩

-- the special family
open Classical in
noncomputable def czc (ω : Set ℕ) (m : ℕ) : ℚ := if (Nat.unpair m).1 ∈ ω then 1 else 0

noncomputable def cza (ω : Set ℕ) (n : ℕ) : ℚ := if n % 2 = 0 then czc ω (n / 2) else -czc ω (n / 2)

theorem cza_even (ω : Set ℕ) (m : ℕ) : cza ω (2 * m) = czc ω m := by
  simp [cza]

theorem cza_odd (ω : Set ℕ) (m : ℕ) : cza ω (2 * m + 1) = -czc ω m := by
  simp only [cza]
  rw [if_neg (by omega)]
  congr 2
  omega

theorem cza_sum_even (ω : Set ℕ) (m : ℕ) : ∑ k ∈ range (2 * m), (cza ω k : ℝ) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      cza_even, cza_odd]
    push_cast; ring

theorem czc_bound (ω : Set ℕ) (m : ℕ) : 0 ≤ (czc ω m : ℝ) ∧ (czc ω m : ℝ) ≤ 1 := by
  unfold czc; split_ifs <;> norm_num

theorem cza_psum (ω : Set ℕ) (n : ℕ) : |∑ k ∈ range (n + 1), (cza ω k : ℝ)| ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Finset.sum_range_succ, cza_sum_even, zero_add, cza_even]
    have := czc_bound ω m
    rw [abs_le]; constructor <;> linarith
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, cza_sum_even]
    simp

theorem cza_tendsto (ω : Set ℕ) :
    Tendsto (fun n => ((OMA.S_mo_86097.cesaroMean (cza ω) n : ℚ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero_norm (fun n => ?_) h1
  rw [Real.norm_eq_abs, cz_mean_cast, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  exact div_le_div_of_nonneg_right (cza_psum ω n) (by positivity)

theorem cza_mem (ω : Set ℕ) : cza ω ∈ OMA.S_mo_86097.cesaroSpace := ⟨0, cza_tendsto ω⟩

noncomputable def czv (ω : Set ℕ) : OMA.S_mo_86097.cesaroSpace := ⟨cza ω, cza_mem ω⟩

theorem czc_ne {ω ω' : Set ℕ} {j : ℕ} (h : ¬ (j ∈ ω ↔ j ∈ ω')) (t : ℕ) :
    |(czc ω (Nat.pair j t) : ℝ) - czc ω' (Nat.pair j t)| = 1 := by
  unfold czc
  rw [Nat.unpair_pair]
  by_cases h1 : j ∈ ω <;> by_cases h2 : j ∈ ω' <;> simp_all

theorem cz_exists_ne {ω ω' : Set ℕ} (hne : ω ≠ ω') : ∃ j, ¬ (j ∈ ω ↔ j ∈ ω') := by
  by_contra hc
  push Not at hc
  exact hne (Set.ext hc)

theorem cz_uncountable : Uncountable (Set ℕ) :=
  ⟨fun hc => by
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf⟩

theorem czv_diff_null {ω ω' : Set ℕ} (hne : ω ≠ ω')
    (h : Tendsto (fun n => ((cza ω n : ℚ) : ℝ) - cza ω' n) atTop (𝓝 0)) : False := by
  obtain ⟨j, hj⟩ := cz_exists_ne hne
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  have hle : N ≤ 2 * Nat.pair j N := by
    have := Nat.right_le_pair j N; omega
  have := hN _ hle
  rw [Real.dist_eq, sub_zero, cza_even, cza_even, czc_ne hj] at this
  norm_num at this

theorem czv_diff_conv {ω ω' : Set ℕ} (hne : ω ≠ ω') (L : ℝ)
    (h : Tendsto (fun n => ((cza ω n : ℚ) : ℝ) - cza ω' n) atTop (𝓝 L)) : False := by
  obtain ⟨j, hj⟩ := cz_exists_ne hne
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  have hle : N ≤ 2 * Nat.pair j N := by
    have := Nat.right_le_pair j N; omega
  have h1 := hN _ hle
  have h2 := hN (2 * Nat.pair j N + 1) (by omega)
  rw [Real.dist_eq, cza_even, cza_even] at h1
  rw [Real.dist_eq, cza_odd, cza_odd] at h2
  have h3 := czc_ne hj N
  push_cast at h2
  rw [abs_lt] at h1 h2
  rw [abs_eq (by norm_num)] at h3
  rcases h3 with h3 | h3 <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem OMA.solution : type_of% @OMA.S_mo_86097.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(Submodule.quotEquivOfEq _ _ czL_ker.symm).trans (czL.quotKerEquivOfSurjective czL_surj),
      fun a => ?_⟩
    simp only [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    exact czL_tendsto a
  · have hle : OMA.S_mo_86097.nullSeqSubmodule ≤ LinearMap.ker czL := by
      intro a ha
      rw [czL_ker]
      exact cz_cesaro ha
    refine ⟨OMA.S_mo_86097.nullSeqSubmodule.liftQ czL hle, ?_, ?_, fun a => ?_⟩
    · intro r
      obtain ⟨a, ha⟩ := czL_surj r
      exact ⟨Submodule.Quotient.mk a, by simp [ha]⟩
    · let φ : Set ℕ → LinearMap.ker (OMA.S_mo_86097.nullSeqSubmodule.liftQ czL hle) :=
        fun ω => ⟨Submodule.Quotient.mk (czv ω), by
          rw [LinearMap.mem_ker, Submodule.liftQ_apply]
          exact tendsto_nhds_unique (czL_tendsto _) (cza_tendsto ω)⟩
      have hφ : Function.Injective φ := by
        intro ω ω' h
        by_contra hne
        have h1 := congrArg Subtype.val h
        simp only [φ] at h1
        rw [Submodule.Quotient.eq] at h1
        apply czv_diff_null hne
        refine h1.congr fun n => ?_
        simp [czv]
      exact @Function.Injective.uncountable _ _ cz_uncountable _ hφ
    · simp only [Submodule.liftQ_apply]
      exact czL_tendsto a
  · let φ : Set ℕ → OMA.S_mo_86097.cesaroSpace ⧸ OMA.S_mo_86097.cauchySubmodule :=
      fun ω => Submodule.Quotient.mk (czv ω)
    have hφ : Function.Injective φ := by
      intro ω ω' h
      by_contra hne
      simp only [φ] at h
      rw [Submodule.Quotient.eq] at h
      obtain ⟨L, hL⟩ := h
      apply czv_diff_conv hne L
      refine hL.congr fun n => ?_
      simp [czv]
    exact @Function.Injective.uncountable _ _ cz_uncountable _ hφ
