import OMAStatements.S_mo_220696
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.P_mo_220696

open MeasureTheory Set Filter

private lemma lintegral_Ioc_eq_ofReal_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_nonneg : ∀ x ∈ Set.Ioc a b, 0 ≤ g x)
    (hg_int : IntervalIntegrable g volume a b) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (g x) = ENNReal.ofReal (∫ x in a..b, g x) := by
  rw [intervalIntegral.integral_of_le hab]
  exact (ofReal_integral_eq_lintegral_ofReal hg_int.1
    (ae_restrict_of_forall_mem measurableSet_Ioc hg_nonneg)).symm

private lemma setLIntegral_iUnion_of_monotone {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    (hmono : Monotone s) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ x in ⋃ n, s n, f x = ⨆ n, ∫⁻ x in s n, f x := by
  have hmeas_u : MeasurableSet (⋃ n, s n) := MeasurableSet.iUnion hs
  rw [← lintegral_indicator hmeas_u]
  have hind : (⋃ n, s n).indicator f = fun x => ⨆ n, (s n).indicator f x := by
    ext x
    by_cases hx : x ∈ ⋃ n, s n
    · rw [Set.indicator_of_mem hx]
      rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
      refine le_antisymm ?_ ?_
      · exact le_iSup_of_le m (by rw [Set.indicator_of_mem hm])
      · refine iSup_le fun k => ?_
        by_cases hk : x ∈ s k
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk]; exact bot_le
    · rw [Set.indicator_of_notMem hx]
      symm
      refine iSup_eq_bot.mpr fun k => ?_
      have hnk : x ∉ s k := fun hk => hx (Set.mem_iUnion.mpr ⟨k, hk⟩)
      rw [Set.indicator_of_notMem hnk]
      rfl
  rw [hind, lintegral_iSup (fun n => hf.indicator (hs n))]
  · congr 1; ext n; exact lintegral_indicator (hs n) f
  · intro m n hmn x
    dsimp only
    by_cases hm : x ∈ s m
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmono hmn hm)]
    · rw [Set.indicator_of_notMem hm]; exact bot_le

private lemma lintegral_Ioi_rpow_neg_le {α : ℝ} (hα : 1 < α) :
    ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal (x ^ (-α)) ≤ ENNReal.ofReal (1 / (α - 1)) := by
  have hUnion : Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc (1 : ℝ) ((n : ℝ) + 1) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hx; refine ⟨Nat.ceil x, hx, ?_⟩; linarith [Nat.le_ceil x]
    · rintro ⟨n, hx, _⟩; exact hx
  have hmono : Monotone (fun n : ℕ => Set.Ioc (1 : ℝ) ((n : ℝ) + 1)) := by
    intro m n hmn x hx; exact ⟨hx.1, le_trans hx.2 (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩
  rw [hUnion, setLIntegral_iUnion_of_monotone (f := fun x : ℝ => ENNReal.ofReal (x ^ (-α)))
    (fun _ => measurableSet_Ioc) hmono
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-α)))]
  refine iSup_le fun n => ?_
  have hle : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-α)) (Set.uIcc 1 ((n : ℝ) + 1)) := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx.1
    exact (Real.continuousAt_rpow_const x (-α) (Or.inl hxpos.ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) ((n : ℝ) + 1),
      HasDerivAt (fun t : ℝ => t ^ (1 - α) / (1 - α)) (x ^ (-α)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx.1
    have h1α : 1 - α ≠ 0 := by linarith
    have hr := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxpos.ne')).div_const (1 - α)
    refine hr.congr_deriv ?_
    have hexp : 1 - α - 1 = -α := by ring
    rw [hexp]
    field_simp [h1α]
  have hint : ∫ x in (1 : ℝ)..((n : ℝ) + 1), x ^ (-α) =
      (((n : ℝ) + 1) ^ (1 - α) - 1) / (1 - α) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [sub_div]
  rw [lintegral_Ioc_eq_ofReal_intervalIntegral hle
    (fun x hx => Real.rpow_nonneg (lt_trans one_pos hx.1).le _) hcont.intervalIntegrable, hint]
  apply ENNReal.ofReal_le_ofReal
  have hpos : 0 < α - 1 := by linarith
  have hrew : (((n : ℝ) + 1) ^ (1 - α) - 1) / (1 - α) =
      (1 - ((n : ℝ) + 1) ^ (1 - α)) / (α - 1) := by
    have h1 : 1 - α = -(α - 1) := by ring
    rw [h1, div_neg]
    ring
  rw [hrew]
  apply div_le_div_of_nonneg_right _ hpos.le
  linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (1 - α)]

private lemma lintegral_one_add_sq_rpow_ne_top {β : ℝ} (hβ : 1 / 2 < β) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≠ ⊤ := by
  have hsplit : (Set.univ : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi 1 ∪ Set.Iio (-1 : ℝ) := by
    intro x _
    by_cases h1 : 1 < x
    · exact Or.inl (Or.inr h1)
    · by_cases h2 : x < -1
      · exact Or.inr h2
      · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
  have hle_sum :
      ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≤
        (∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal ((1 + x ^ 2) ^ (-β))) +
        (∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β))) +
        (∫⁻ x in Set.Iio (-1 : ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β))) := by
    calc ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-β))
        = ∫⁻ x in (Set.univ : Set ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) :=
          (setLIntegral_univ _).symm
      _ ≤ ∫⁻ x in (Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi 1 ∪ Set.Iio (-1 : ℝ)),
            ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) := lintegral_mono_set hsplit
      _ ≤ (∫⁻ x in (Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi 1), ENNReal.ofReal ((1 + x ^ 2) ^ (-β))) +
            (∫⁻ x in Set.Iio (-1 : ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β))) :=
          lintegral_union_le _ _ _
      _ ≤ _ := add_le_add (lintegral_union_le _ _ _) le_rfl
  have hmid : ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≠ ⊤ := by
    have hle1 : ∀ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≤ 1 := by
      intro x
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
      calc (1 + x ^ 2) ^ (-β) ≤ 1 ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos one_pos h1 (by linarith)
        _ = 1 := Real.one_rpow _
    have hbound : ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≤
        volume (Set.Icc (-1 : ℝ) 1) := by
      calc ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal ((1 + x ^ 2) ^ (-β))
          ≤ ∫⁻ _ in Set.Icc (-1 : ℝ) 1, (1 : ENNReal) := lintegral_mono hle1
        _ = volume (Set.Icc (-1 : ℝ) 1) := by simp
    refine ne_top_of_le_ne_top ?_ hbound
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hpos_bound : ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≤
      ENNReal.ofReal (1 / (2 * β - 1)) := by
    have hpt : ∀ x ∈ Set.Ioi (1 : ℝ),
        ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≤ ENNReal.ofReal (x ^ (-(2 * β))) := by
      intro x hx
      have hxpos : 0 < x := lt_trans one_pos hx
      apply ENNReal.ofReal_le_ofReal
      have h1 : x ^ 2 ≤ 1 + x ^ 2 := by linarith
      calc (1 + x ^ 2) ^ (-β)
          ≤ (x ^ 2) ^ (-β) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxpos) h1 (by linarith)
        _ = x ^ (-(2 * β)) := by
            rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hxpos.le]
            congr 1; ring
    calc ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β))
        ≤ ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal (x ^ (-(2 * β))) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ ≤ ENNReal.ofReal (1 / (2 * β - 1)) := lintegral_Ioi_rpow_neg_le (by linarith)
  have hright : ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpos_bound
  have hleft : ∫⁻ x in Set.Iio (-1 : ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≠ ⊤ := by
    have hsub : Set.Iio (-1 : ℝ) ⊆ ⋃ n : ℕ, Set.Ioc (-((n : ℝ) + 1)) (-1 : ℝ) := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨Nat.ceil (-x), ?_, hx.le⟩
      linarith [Nat.le_ceil (-x)]
    have hmono : Monotone (fun n : ℕ => Set.Ioc (-((n : ℝ) + 1)) (-1 : ℝ)) := by
      intro m n hmn x hx
      exact ⟨lt_of_le_of_lt (by linarith [Nat.cast_le (α := ℝ).mpr hmn]) hx.1, hx.2⟩
    have hbound : ∫⁻ x in Set.Iio (-1 : ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≤
        ENNReal.ofReal (1 / (2 * β - 1)) := by
      calc ∫⁻ x in Set.Iio (-1 : ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β))
          ≤ ∫⁻ x in ⋃ n : ℕ, Set.Ioc (-((n : ℝ) + 1)) (-1 : ℝ),
              ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) := lintegral_mono_set hsub
        _ = ⨆ n : ℕ, ∫⁻ x in Set.Ioc (-((n : ℝ) + 1)) (-1 : ℝ),
              ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) :=
            setLIntegral_iUnion_of_monotone (f := fun x : ℝ => ENNReal.ofReal ((1 + x ^ 2) ^ (-β)))
              (fun _ => measurableSet_Ioc) hmono
              (ENNReal.measurable_ofReal.comp
                ((continuous_const.add (continuous_pow 2)).measurable.pow_const (-β)))
        _ ≤ ENNReal.ofReal (1 / (2 * β - 1)) := by
            refine iSup_le fun n => ?_
            have hle : -((n : ℝ) + 1) ≤ -1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hpt : ∀ x ∈ Set.Ioc (-((n : ℝ) + 1)) (-1 : ℝ),
                ENNReal.ofReal ((1 + x ^ 2) ^ (-β)) ≤ ENNReal.ofReal ((-x) ^ (-(2 * β))) := by
              intro x hx
              have hnx : 0 < -x := by linarith [hx.2]
              apply ENNReal.ofReal_le_ofReal
              have h1 : (-x) ^ 2 ≤ 1 + x ^ 2 := by nlinarith
              calc (1 + x ^ 2) ^ (-β)
                  ≤ ((-x) ^ 2) ^ (-β) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnx) h1 (by linarith)
                _ = (-x) ^ (-(2 * β)) := by
                    rw [show ((-x) ^ 2 : ℝ) = (-x) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hnx.le]
                    congr 1; ring
            have hcont : ContinuousOn (fun x : ℝ => (-x) ^ (-(2 * β)))
                (Set.uIcc (-((n : ℝ) + 1)) (-1 : ℝ)) := by
              intro x hx
              rw [Set.uIcc_of_le hle] at hx
              have hnx : 0 < -x := by linarith [hx.2]
              exact ((Real.continuousAt_rpow_const (-x) (-(2 * β)) (Or.inl hnx.ne')).comp
                continuous_neg.continuousAt).continuousWithinAt
            have hderiv : ∀ x ∈ Set.uIcc (-((n : ℝ) + 1)) (-1 : ℝ),
                HasDerivAt (fun t : ℝ => (-t) ^ (1 - 2 * β) / (2 * β - 1)) ((-x) ^ (-(2 * β))) x := by
              intro x hx
              rw [Set.uIcc_of_le hle] at hx
              have hnx : 0 < -x := by linarith [hx.2]
              have h2β : 2 * β - 1 ≠ 0 := by linarith
              have hr := Real.hasDerivAt_rpow_const (p := 1 - 2 * β) (Or.inl hnx.ne')
              have hcomp := (hr.comp x (hasDerivAt_neg x)).div_const (2 * β - 1)
              refine hcomp.congr_deriv ?_
              have hexp : 1 - 2 * β - 1 = -(2 * β) := by ring
              rw [hexp]
              field_simp [h2β]
              ring
            have hint : ∫ x in (-((n : ℝ) + 1))..(-1 : ℝ), (-x) ^ (-(2 * β)) =
                (1 - ((n : ℝ) + 1) ^ (1 - 2 * β)) / (2 * β - 1) := by
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
              simp [sub_div]
            calc ∫⁻ x in Set.Ioc (-((n : ℝ) + 1)) (-1 : ℝ), ENNReal.ofReal ((1 + x ^ 2) ^ (-β))
                ≤ ∫⁻ x in Set.Ioc (-((n : ℝ) + 1)) (-1 : ℝ), ENNReal.ofReal ((-x) ^ (-(2 * β))) :=
                  setLIntegral_mono' measurableSet_Ioc hpt
              _ = ENNReal.ofReal (∫ x in (-((n : ℝ) + 1))..(-1 : ℝ), (-x) ^ (-(2 * β))) :=
                  lintegral_Ioc_eq_ofReal_intervalIntegral hle
                    (fun x hx => Real.rpow_nonneg (by linarith [hx.2]) _) hcont.intervalIntegrable
              _ = ENNReal.ofReal ((1 - ((n : ℝ) + 1) ^ (1 - 2 * β)) / (2 * β - 1)) := by rw [hint]
              _ ≤ ENNReal.ofReal (1 / (2 * β - 1)) := by
                  apply ENNReal.ofReal_le_ofReal
                  apply div_le_div_of_nonneg_right _ (by linarith)
                  linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (1 - 2 * β)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hmid, hright⟩, hleft⟩)
    hle_sum

private lemma lintegral_Ioi_log_rpow_ne_top {α : ℝ} (hα : 1 < α) :
    ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-α)) ≠ ⊤ := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hUnion : Set.Ioi (Real.exp 1) = ⋃ n : ℕ, Set.Ioc (Real.exp 1) (Real.exp 1 + (n : ℝ)) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hx; refine ⟨Nat.ceil (x - Real.exp 1), hx, ?_⟩; linarith [Nat.le_ceil (x - Real.exp 1)]
    · rintro ⟨n, hx, _⟩; exact hx
  have hmono : Monotone (fun n : ℕ => Set.Ioc (Real.exp 1) (Real.exp 1 + (n : ℝ))) := by
    intro m n hmn x hx; exact ⟨hx.1, le_trans hx.2 (by linarith [Nat.cast_le (α := ℝ).mpr hmn])⟩
  have hle_bound : ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-α)) ≤
      ENNReal.ofReal (1 / (α - 1)) := by
    rw [hUnion, setLIntegral_iUnion_of_monotone
      (f := fun x : ℝ => ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-α)))
      (fun _ => measurableSet_Ioc) hmono
      (ENNReal.measurable_ofReal.comp (measurable_inv.mul (Real.measurable_log.pow_const (-α))))]
    refine iSup_le fun n => ?_
    have hle : Real.exp 1 ≤ Real.exp 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcont : ContinuousOn (fun x : ℝ => x⁻¹ * (Real.log x) ^ (-α))
        (Set.uIcc (Real.exp 1) (Real.exp 1 + (n : ℝ))) := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      have hx_gt1 : 1 < x := lt_of_lt_of_le he1 hx.1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
      have h1 : ContinuousAt (fun t : ℝ => t⁻¹) x := continuousAt_inv₀ (lt_trans one_pos hx_gt1).ne'
      have h2 : ContinuousAt (fun t : ℝ => (Real.log t) ^ (-α)) x :=
        (Real.continuousAt_rpow_const (Real.log x) (-α) (Or.inl hlog_pos.ne')).comp
          (Real.continuousAt_log (lt_trans one_pos hx_gt1).ne')
      exact (h1.mul h2).continuousWithinAt
    have hderiv : ∀ x ∈ Set.uIcc (Real.exp 1) (Real.exp 1 + (n : ℝ)),
        HasDerivAt (fun t : ℝ => (Real.log t) ^ (1 - α) / (1 - α))
          (x⁻¹ * (Real.log x) ^ (-α)) x := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      have hx_gt1 : 1 < x := lt_of_lt_of_le he1 hx.1
      have hx_pos : 0 < x := lt_trans one_pos hx_gt1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
      have h1α : 1 - α ≠ 0 := by linarith
      have hr := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hlog_pos.ne')
      have hcomp := (hr.comp x (Real.hasDerivAt_log hx_pos.ne')).div_const (1 - α)
      refine hcomp.congr_deriv ?_
      have hexp : 1 - α - 1 = -α := by ring
      rw [hexp]
      field_simp [h1α]
    have hint : ∫ x in (Real.exp 1)..(Real.exp 1 + (n : ℝ)), x⁻¹ * (Real.log x) ^ (-α) =
        ((Real.log (Real.exp 1 + (n : ℝ))) ^ (1 - α) - 1) / (1 - α) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      simp [Real.log_exp, sub_div]
    rw [lintegral_Ioc_eq_ofReal_intervalIntegral hle
      (fun x hx => mul_nonneg (inv_nonneg.mpr (lt_trans (Real.exp_pos 1) hx.1).le)
        (Real.rpow_nonneg (Real.log_nonneg (lt_trans he1 hx.1).le) _)) hcont.intervalIntegrable, hint]
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 < α - 1 := by linarith
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 + (n : ℝ)) :=
      Real.log_nonneg (le_trans he1.le hle)
    have hrew : ((Real.log (Real.exp 1 + (n : ℝ))) ^ (1 - α) - 1) / (1 - α) =
        (1 - (Real.log (Real.exp 1 + (n : ℝ))) ^ (1 - α)) / (α - 1) := by
      have h1 : 1 - α = -(α - 1) := by ring
      rw [h1, div_neg]; ring
    rw [hrew]
    apply div_le_div_of_nonneg_right _ hpos.le
    linarith [Real.rpow_nonneg hlog_nn (1 - α)]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_bound

private lemma lintegral_Ioi_inv_mul_inv_log_eq_top' :
    ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹) = ⊤ := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hge : ∀ M : ℝ, 0 < M →
      ENNReal.ofReal M ≤ ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹) := by
    intro M hM
    let R : ℝ := Real.exp (Real.exp M)
    have hR_gt : Real.exp 1 < R := Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr hM)
    have hsub : Set.Ioc (Real.exp 1) R ⊆ Set.Ioi (Real.exp 1) := fun x hx => hx.1
    have hcont : ContinuousOn (fun x : ℝ => x⁻¹ * (Real.log x)⁻¹) (Set.uIcc (Real.exp 1) R) := by
      intro x hx
      rw [Set.uIcc_of_le hR_gt.le] at hx
      have hx_gt1 : 1 < x := lt_of_lt_of_le he1 hx.1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
      have h1 : ContinuousAt (fun t : ℝ => t⁻¹) x := continuousAt_inv₀ (lt_trans one_pos hx_gt1).ne'
      have h2 : ContinuousAt (fun t : ℝ => (Real.log t)⁻¹) x :=
        (continuousAt_inv₀ hlog_pos.ne').comp (Real.continuousAt_log (lt_trans one_pos hx_gt1).ne')
      exact (h1.mul h2).continuousWithinAt
    have hderiv : ∀ x ∈ Set.uIcc (Real.exp 1) R,
        HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (x⁻¹ * (Real.log x)⁻¹) x := by
      intro x hx
      rw [Set.uIcc_of_le hR_gt.le] at hx
      have hx_gt1 : 1 < x := lt_of_lt_of_le he1 hx.1
      have hx_pos : 0 < x := lt_trans one_pos hx_gt1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
      have hcomp := (Real.hasDerivAt_log hlog_pos.ne').comp x (Real.hasDerivAt_log hx_pos.ne')
      exact hcomp.congr_deriv (by ring)
    have hint : ∫ x in (Real.exp 1)..R, x⁻¹ * (Real.log x)⁻¹ = M := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp only [R]
      simp [Real.log_exp]
    calc ENNReal.ofReal M
        = ENNReal.ofReal (∫ x in (Real.exp 1)..R, x⁻¹ * (Real.log x)⁻¹) := by rw [hint]
      _ = ∫⁻ x in Set.Ioc (Real.exp 1) R, ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹) :=
          (lintegral_Ioc_eq_ofReal_intervalIntegral hR_gt.le
            (fun x hx => mul_nonneg (inv_nonneg.mpr (lt_trans (Real.exp_pos 1) hx.1).le)
              (inv_nonneg.mpr (Real.log_nonneg (lt_trans he1 hx.1).le))) hcont.intervalIntegrable).symm
      _ ≤ ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹) :=
          lintegral_mono_set hsub
  by_contra hne
  have hlt : (∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹)) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  let M : ℝ := (∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹)).toReal + 1
  have hMpos : 0 < M := by linarith [ENNReal.toReal_nonneg (a := ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹))]
  have h1 := hge M hMpos
  have h2 := ENNReal.toReal_mono hne h1
  rw [ENNReal.toReal_ofReal hMpos.le] at h2
  linarith

end OMA.P_mo_220696

theorem OMA.solution : type_of% @OMA.S_mo_220696.main := by
  open MeasureTheory in
  constructor
  · intro p₁ p₂ μ₁ μ₂ hp₂ hp₂₁ hμ
    have hp₁ : 0 < p₁ := lt_trans hp₂ hp₂₁
    let r : ℝ := p₂ / p₁
    let q : ℝ := 1 - p₂ / p₁
    have hr : 0 < r := div_pos hp₂ hp₁
    have hq : 0 < q := by dsimp only [q]; rw [sub_pos, div_lt_one hp₁]; exact hp₂₁
    have hrq : r + q = 1 := by dsimp only [r, q]; ring
    let β : ℝ := (μ₁ - μ₂) * p₁ * p₂ / (2 * (p₁ - p₂))
    have hβ : 1 / 2 < β := by
      dsimp only [β]
      have hpdiff : 0 < p₁ - p₂ := sub_pos.mpr hp₂₁
      rw [div_lt_div_iff₀ two_pos (by positivity)]
      have hμ' : 1 / p₂ - 1 / p₁ < μ₁ - μ₂ := by linarith
      have hmul : (p₁ - p₂) / (p₁ * p₂) < μ₁ - μ₂ := by
        have : 1 / p₂ - 1 / p₁ = (p₁ - p₂) / (p₁ * p₂) := by field_simp
        linarith
      have hmul2 := (div_lt_iff₀ (mul_pos hp₁ hp₂)).mp hmul
      nlinarith
    let W : ENNReal := ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-β))
    have hW_ne : W ≠ ⊤ := OMA.P_mo_220696.lintegral_one_add_sq_rpow_ne_top hβ
    refine ⟨W ^ (q / p₂), ENNReal.rpow_ne_top_of_nonneg (by positivity) hW_ne, ?_⟩
    intro f hf
    unfold OMA.S_mo_220696.weightedLpEnergy
    let F : ℝ → ENNReal := fun x => ENNReal.ofReal (((1 + x ^ 2) ^ (μ₁ / 2) * |f x|) ^ p₁)
    let G : ℝ → ENNReal := fun x => ENNReal.ofReal ((1 + x ^ 2) ^ (-β))
    have hF_meas : Measurable F := by
      have h1 : Measurable (fun x : ℝ => (1 + x ^ 2) ^ (μ₁ / 2)) :=
        (continuous_const.add (continuous_pow 2)).measurable.pow_const _
      exact ENNReal.measurable_ofReal.comp ((h1.mul (continuous_abs.measurable.comp hf)).pow_const p₁)
    have hG_meas : Measurable G :=
      ENNReal.measurable_ofReal.comp ((continuous_const.add (continuous_pow 2)).measurable.pow_const (-β))
    have hpoint : ∀ x : ℝ,
        ENNReal.ofReal (((1 + x ^ 2) ^ (μ₂ / 2) * |f x|) ^ p₂) = F x ^ r * G x ^ q := by
      intro x
      dsimp only [F, G]
      have h1x : 0 < 1 + x ^ 2 := by positivity
      have hnn1 : 0 ≤ ((1 + x ^ 2) ^ (μ₁ / 2) * |f x|) ^ p₁ :=
        Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg h1x.le _) (abs_nonneg _)) _
      have hnn2 : 0 ≤ (1 + x ^ 2) ^ (-β) := Real.rpow_nonneg h1x.le _
      rw [ENNReal.ofReal_rpow_of_nonneg hnn1 hr.le,
        ENNReal.ofReal_rpow_of_nonneg hnn2 hq.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hnn1 _)]
      congr 1
      rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg h1x.le _) (abs_nonneg _)),
        ← Real.rpow_mul h1x.le]
      have hp1r : p₁ * r = p₂ := by dsimp only [r]; field_simp
      rw [hp1r, Real.mul_rpow (Real.rpow_nonneg h1x.le _) (abs_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg h1x.le _) (abs_nonneg _)]
      rw [← Real.rpow_mul h1x.le, ← Real.rpow_mul h1x.le]
      have hexp : μ₁ / 2 * p₂ + -β * q = μ₂ / 2 * p₂ := by
        dsimp only [β, q]
        have hpdiff : p₁ - p₂ ≠ 0 := (sub_pos.mpr hp₂₁).ne'
        field_simp
        ring
      calc (1 + x ^ 2) ^ (μ₂ / 2 * p₂) * |f x| ^ p₂
          = (1 + x ^ 2) ^ (μ₁ / 2 * p₂ + -β * q) * |f x| ^ p₂ := by rw [hexp]
        _ = (1 + x ^ 2) ^ (μ₁ / 2 * p₂) * (1 + x ^ 2) ^ (-β * q) * |f x| ^ p₂ := by
            rw [Real.rpow_add h1x]
        _ = (1 + x ^ 2) ^ (μ₁ / 2 * p₂) * |f x| ^ p₂ * (1 + x ^ 2) ^ (-β * q) := by ring
    have hholder : (∫⁻ x : ℝ, ENNReal.ofReal (((1 + x ^ 2) ^ (μ₂ / 2) * |f x|) ^ p₂)) ≤
        (∫⁻ x : ℝ, F x) ^ r * W ^ q := by
      simp_rw [hpoint]
      exact ENNReal.lintegral_mul_norm_pow_le hF_meas.aemeasurable hG_meas.aemeasurable hr.le hq.le hrq
    have hrpow := ENNReal.rpow_le_rpow hholder (show (0 : ℝ) ≤ 1 / p₂ by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hrpow
    have h1 : r * (1 / p₂) = 1 / p₁ := by dsimp only [r]; field_simp
    have h2 : q * (1 / p₂) = q / p₂ := by ring
    rw [h1, h2, mul_comm] at hrpow
    exact hrpow
  · intro p₁ p₂ μ₁ hp₂ hp₂₁
    have hp₁ : 0 < p₁ := lt_trans hp₂ hp₂₁
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    let f : ℝ → ℝ := Set.indicator (Set.Ioi (Real.exp 1))
      (fun x => (1 + x ^ 2) ^ (-μ₁ / 2) * x ^ (-(1 / p₁)) * (Real.log x) ^ (-(1 / p₂)))
    have hf_meas : Measurable f := by
      refine Measurable.indicator ?_ measurableSet_Ioi
      have h1 : Measurable (fun x : ℝ => (1 + x ^ 2) ^ (-μ₁ / 2)) :=
        (continuous_const.add (continuous_pow 2)).measurable.pow_const _
      have h2 : Measurable (fun x : ℝ => x ^ (-(1 / p₁))) := measurable_id.pow_const _
      have h3 : Measurable (fun x : ℝ => (Real.log x) ^ (-(1 / p₂))) :=
        Real.measurable_log.pow_const _
      exact (h1.mul h2).mul h3
    refine ⟨f, hf_meas, ?_, ?_⟩
    · unfold OMA.S_mo_220696.weightedLpEnergy
      have hpt : ∀ x : ℝ,
          ENNReal.ofReal (((1 + x ^ 2) ^ (μ₁ / 2) * |f x|) ^ p₁) =
            Set.indicator (Set.Ioi (Real.exp 1))
              (fun x => ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-(p₁ / p₂)))) x := by
        intro x
        by_cases hx : x ∈ Set.Ioi (Real.exp 1)
        · have hx_gt1 : 1 < x := lt_trans he1 hx
          have hx_pos : 0 < x := lt_trans one_pos hx_gt1
          have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
          have h1x : 0 < 1 + x ^ 2 := by positivity
          simp only [f, Set.indicator_of_mem hx]
          have hnn : 0 ≤ (1 + x ^ 2) ^ (-μ₁ / 2) * x ^ (-(1 / p₁)) * (Real.log x) ^ (-(1 / p₂)) :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg h1x.le _) (Real.rpow_nonneg hx_pos.le _))
              (Real.rpow_nonneg hlog_pos.le _)
          rw [abs_of_nonneg hnn]
          congr 1
          have hcancel : (1 + x ^ 2) ^ (μ₁ / 2) *
              ((1 + x ^ 2) ^ (-μ₁ / 2) * x ^ (-(1 / p₁)) * (Real.log x) ^ (-(1 / p₂))) =
              x ^ (-(1 / p₁)) * (Real.log x) ^ (-(1 / p₂)) := by
            rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add h1x]
            have : μ₁ / 2 + -μ₁ / 2 = 0 := by ring
            rw [this, Real.rpow_zero, one_mul]
          rw [hcancel, Real.mul_rpow (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hlog_pos.le _),
            ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hlog_pos.le]
          have h1 : -(1 / p₁) * p₁ = -1 := by field_simp
          have h2 : -(1 / p₂) * p₁ = -(p₁ / p₂) := by ring
          rw [h1, h2, Real.rpow_neg_one]
        · simp [f, Set.indicator_of_notMem hx, Real.zero_rpow hp₁.ne']
      simp_rw [hpt]
      rw [lintegral_indicator measurableSet_Ioi]
      exact OMA.P_mo_220696.lintegral_Ioi_log_rpow_ne_top ((one_lt_div hp₂).mpr hp₂₁)
    · unfold OMA.S_mo_220696.weightedLpEnergy
      let δ : ℝ := 1 / p₂ - 1 / p₁
      have hδ : 0 < δ := by
        dsimp only [δ]
        rw [sub_pos]
        exact one_div_lt_one_div_of_lt hp₂ hp₂₁
      let c : ℝ := (2 : ℝ) ^ (-(δ * p₂ / 2))
      have hc_pos : 0 < c := by positivity
      have hge : ENNReal.ofReal c *
          ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹) ≤
          ∫⁻ x : ℝ, ENNReal.ofReal (((1 + x ^ 2) ^ ((μ₁ - δ) / 2) * |f x|) ^ p₂) := by
        have hmul_int :
            ENNReal.ofReal c * ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹) =
            ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal c * ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹) :=
          (lintegral_const_mul (ENNReal.ofReal c)
            (f := fun x : ℝ => ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹))
            (ENNReal.measurable_ofReal.comp
              (measurable_inv.mul (measurable_inv.comp Real.measurable_log)))).symm
        rw [hmul_int]
        calc ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal c * ENNReal.ofReal (x⁻¹ * (Real.log x)⁻¹)
            ≤ ∫⁻ x in Set.Ioi (Real.exp 1),
                ENNReal.ofReal (((1 + x ^ 2) ^ ((μ₁ - δ) / 2) * |f x|) ^ p₂) := by
              refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
              have hx_gt1 : 1 < x := lt_trans he1 hx
              have hx_pos : 0 < x := lt_trans one_pos hx_gt1
              have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
              have h1x : 0 < 1 + x ^ 2 := by positivity
              rw [← ENNReal.ofReal_mul hc_pos.le]
              apply ENNReal.ofReal_le_ofReal
              simp only [f, Set.indicator_of_mem hx]
              have hnn : 0 ≤ (1 + x ^ 2) ^ (-μ₁ / 2) * x ^ (-(1 / p₁)) * (Real.log x) ^ (-(1 / p₂)) :=
                mul_nonneg (mul_nonneg (Real.rpow_nonneg h1x.le _) (Real.rpow_nonneg hx_pos.le _))
                  (Real.rpow_nonneg hlog_pos.le _)
              rw [abs_of_nonneg hnn]
              have hcomb : (1 + x ^ 2) ^ ((μ₁ - δ) / 2) *
                  ((1 + x ^ 2) ^ (-μ₁ / 2) * x ^ (-(1 / p₁)) * (Real.log x) ^ (-(1 / p₂))) =
                  (1 + x ^ 2) ^ (-δ / 2) * x ^ (-(1 / p₁)) * (Real.log x) ^ (-(1 / p₂)) := by
                rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add h1x]
                congr 2; ring
              rw [hcomb]
              have h1x_le : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
              have hw_ge : (2 : ℝ) ^ (-δ / 2) * x ^ (-δ) ≤ (1 + x ^ 2) ^ (-δ / 2) := by
                calc (2 : ℝ) ^ (-δ / 2) * x ^ (-δ)
                    = (2 : ℝ) ^ (-δ / 2) * (x ^ 2) ^ (-δ / 2) := by
                        rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hx_pos.le]
                        congr 2; ring
                  _ = (2 * x ^ 2) ^ (-δ / 2) := (Real.mul_rpow two_pos.le (sq_nonneg x)).symm
                  _ ≤ (1 + x ^ 2) ^ (-δ / 2) :=
                        Real.rpow_le_rpow_of_nonpos h1x h1x_le (by linarith)
              have hbase_ge : (2 : ℝ) ^ (-δ / 2) * x ^ (-(1 / p₂)) * (Real.log x) ^ (-(1 / p₂)) ≤
                  (1 + x ^ 2) ^ (-δ / 2) * x ^ (-(1 / p₁)) * (Real.log x) ^ (-(1 / p₂)) := by
                have hprod_x : x ^ (-δ) * x ^ (-(1 / p₁)) = x ^ (-(1 / p₂)) := by
                  rw [← Real.rpow_add hx_pos]
                  congr 1; dsimp only [δ]; ring
                have h1 : (2 : ℝ) ^ (-δ / 2) * x ^ (-(1 / p₂)) ≤
                    (1 + x ^ 2) ^ (-δ / 2) * x ^ (-(1 / p₁)) := by
                  rw [← hprod_x, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_right hw_ge (Real.rpow_nonneg hx_pos.le _)
                exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlog_pos.le _)
              have hrpow_ge := Real.rpow_le_rpow (by positivity) hbase_ge hp₂.le
              have hlhs : ((2 : ℝ) ^ (-δ / 2) * x ^ (-(1 / p₂)) * (Real.log x) ^ (-(1 / p₂))) ^ p₂ =
                  c * (x⁻¹ * (Real.log x)⁻¹) := by
                rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_pos.le _),
                  Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg hx_pos.le _),
                  ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hx_pos.le,
                  ← Real.rpow_mul hlog_pos.le]
                have e1 : -δ / 2 * p₂ = -(δ * p₂ / 2) := by ring
                have e2 : -(1 / p₂) * p₂ = -1 := by field_simp
                rw [e1, e2, Real.rpow_neg_one, Real.rpow_neg_one]
                dsimp only [c]; ring
              linarith
          _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (((1 + x ^ 2) ^ ((μ₁ - δ) / 2) * |f x|) ^ p₂) :=
              setLIntegral_le_lintegral _ _
      rw [OMA.P_mo_220696.lintegral_Ioi_inv_mul_inv_log_eq_top',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hge
      exact top_unique hge
