import OMAStatements.S_mo_364845
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology OMA.S_mo_364845

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364845.main) := by
  intro h
  let Q := gaussianReal 0 1
  let P := Measure.infinitePi (fun _ : ℕ => Q)
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hZ : ∀ i, MeasurePreserving (Z i) P Q := measurePreserving_eval_infinitePi (fun _ : ℕ => Q)
  have hi : iIndepFun Z P := iIndepFun_infinitePi (X := fun _ : ℕ => id (α := ℝ)) (fun _ => measurable_id)
  let G : Set (ℝ → ℝ) := {g | Measurable g ∧ BddAbove (range fun x => |g x|) ∧ Integrable g Q ∧ (∫ x, g x ∂Q) = 0}
  have h0 : (0 : ℝ → ℝ) ∈ G := by
    refine ⟨measurable_const, ?_, integrable_zero ℝ ℝ Q, integral_zero ℝ ℝ⟩
    exact ⟨0, by simp⟩
  let δ : ℕ → ℝ := fun n => if n = 0 then 1 else (Real.sqrt n)⁻¹
  have hd : ∀ n, 0 < δ n := by
    intro n
    by_cases hn : n = 0
    · simp [δ, hn]
    · have : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      simp [δ, hn, Real.sqrt_pos.2 this]
  have ht : Tendsto δ atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [δ, Nat.ne_of_gt hn, Function.comp_def]
  obtain ⟨ω, hw⟩ := (h (ℕ → ℝ) ℝ P Q Z hZ hi G h0 (fun _ hg => hg) δ hd ht).exists
  have small := hw.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨n, hn, hsmall⟩ := ((eventually_gt_atTop 0).and small).exists
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let s := (Finset.range n).image ω
  let f : ℝ → ℝ := (s : Set ℝ).indicator (fun _ => δ n)
  have hfabs (x : ℝ) : |f x| ≤ δ n := by
    by_cases hx : x ∈ s <;> simp [f, hx, abs_of_pos (hd n), (hd n).le]
  have hfb : BddAbove (range fun x => |f x|) := ⟨δ n, by rintro _ ⟨x,rfl⟩; exact hfabs x⟩
  have hfg : f ∈ G := by
    refine ⟨measurable_const.indicator s.measurableSet, hfb, integrable_const _ |>.indicator s.measurableSet, ?_⟩
    have hQ : Q ≪ volume := gaussianReal_absolutelyContinuous 0 (by norm_num)
    have hsvol : volume (s : Set ℝ) = 0 := s.finite_toSet.measure_zero (μ := volume)
    have hsQ : Q (s : Set ℝ) = 0 := hQ hsvol
    change (∫ x, (s : Set ℝ).indicator (fun _ => δ n) x ∂Q) = 0
    rw [integral_indicator_const (δ n) s.measurableSet]
    simp [MeasureTheory.measureReal_def, hsQ]
  have hfn : uniformNorm f ≤ δ n := csSup_le (range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hfabs x)
  let A := (fun g : ℝ → ℝ => |(∑ i ∈ Finset.range n, g (Z i ω)) / Real.sqrt n|) '' {g ∈ G | uniformNorm g ≤ δ n}
  have hbound : BddAbove A := by
    refine ⟨(n * δ n) / Real.sqrt n, ?_⟩
    rintro _ ⟨g, ⟨hg, hgn⟩, rfl⟩
    change |(∑ i ∈ Finset.range n, g (Z i ω)) / Real.sqrt n| ≤ _
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc
      _ ≤ ∑ i ∈ Finset.range n, |g (Z i ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range n, δ n := Finset.sum_le_sum fun i _ => (le_csSup hg.2.1 (mem_range_self (Z i ω))).trans hgn
      _ = _ := by simp
  have hle := le_csSup hbound (show |(∑ i ∈ Finset.range n, f (Z i ω)) / Real.sqrt n| ∈ A from ⟨f, ⟨hfg,hfn⟩,rfl⟩)
  have hsum : (∑ i ∈ Finset.range n, f (Z i ω)) = n * δ n := by
    calc
      _ = ∑ _i ∈ Finset.range n, δ n := Finset.sum_congr rfl fun i hi' => Set.indicator_of_mem (Finset.mem_image_of_mem ω hi') _
      _ = _ := by simp
  have heq : (n : ℝ) * δ n / Real.sqrt n = 1 := by
    simp only [δ, if_neg (Nat.ne_of_gt hn)]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hn')]
    nlinarith [Real.sq_sqrt hn'.le]
  rw [hsum, heq, abs_one] at hle
  exact (not_lt_of_ge hle) hsmall
