import OMAStatements.S_mo_366757
import Mathlib

/-!
# Equidistribution of the square roots of the primes modulo 1

Source: https://mathoverflow.net/questions/366757

The exponential-sum bound for `Λ(n) e(α √n)`, the Weyl criterion for half-open intervals and the passage from
von Mangoldt weights to the `n`-th prime are adapted from proofs/PartitionParity.bellaiche_nicolas.even.R3.H1.lean
of the Left to Solve repository (Apache License 2.0; proof PR 165356 by GitHub account apullin). That file states
that its analytic lemmas are adapted from the Lean formalization by AxiomProver accompanying Liuquan Wang,
"New lower bounds for even and odd values of the partition function", arXiv:2611.10899, published at
https://github.com/mathlqwang/Partition-Parity-Lean (release v1.0.0).
We copied donor lines 12–50 (section `Formalization_Analytic_Defs`) and 1362–4218 (sections
`Analytic.WeylCriterion` through `Analytic.SqrtPrimeEquidistribution`). The only edits within those ranges were to
26 `namespace` and `end` lines, replacing the `Formalization` prefix with `OMA.Mo366757`.
New here: the passage from half-open to closed intervals (`ico_to_icc`) and `OMA.solution`.
-/

section Formalization_Analytic_Defs

namespace OMA.Mo366757

open Filter Topology

open scoped Classical in
def IsEquidistributedModOne (x : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => Int.fract (x n) ∈ Set.Ico a b).card
      : ℝ) / N) atTop (𝓝 (b - a))

open scoped Classical in
theorem isEquidistributedModOne_iff (x : ℕ → ℝ) : IsEquidistributedModOne x ↔
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => Int.fract (x n) ∈ Set.Ico a b).card
        : ℝ) / N) atTop (𝓝 (b - a)) := Iff.rfl

noncomputable def primeCountingAP (m r : ℕ) (x : ℝ) : ℕ :=
  ((Finset.range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p % m = r % m).card

theorem primeCountingAP_def (m r : ℕ) (x : ℝ) : primeCountingAP m r x =
    ((Finset.range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p % m = r % m).card := (rfl)

noncomputable def primesIcc (Y : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter Nat.Prime

theorem primesIcc_def (Y : ℝ) :
    primesIcc Y = (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter Nat.Prime := (rfl)

theorem mem_primesIcc {Y : ℝ} (hY : 0 ≤ Y) {t : ℕ} :
    t ∈ primesIcc Y ↔ t.Prime ∧ Y ≤ t ∧ (t : ℝ) ≤ 2 * Y := by
  rw [primesIcc, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (by linarith)]
  tauto

end OMA.Mo366757

end Formalization_Analytic_Defs

section Formalization_Analytic_WeylCriterion

namespace OMA.Mo366757

open Filter Topology Complex

def WeylCriterion : Prop :=
  ∀ x : ℕ → ℝ, IsEquidistributedModOne x ↔
    ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop (𝓝 0)

namespace WeylCriterionProof

lemma tendsto_of_forall_approx {a : ℕ → ℂ} {L : ℂ}
    (h : ∀ ε > 0, ∃ b : ℕ → ℂ, ∃ L' : ℂ, Tendsto b atTop (𝓝 L') ∧
      (∀ N, ‖a N - b N‖ ≤ ε) ∧ ‖L - L'‖ ≤ ε) : Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b, L', hb, hab, hL⟩ := h (ε / 3) (by positivity)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hb (ε / 3) (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have h1 := hN0 N hN
  rw [dist_eq_norm] at h1 ⊢
  calc ‖a N - L‖ = ‖(a N - b N) + (b N - L') + (L' - L)‖ := by congr 1; ring
    _ ≤ ‖a N - b N‖ + ‖b N - L'‖ + ‖L' - L‖ := norm_add₃_le
    _ < ε := by rw [norm_sub_rev L']; linarith [hab N]

lemma norm_avg_sub_avg_le {g g' : ℕ → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ n, ‖g n - g' n‖ ≤ ε)
    (N : ℕ) : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g n -
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g' n‖ ≤ ε := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hε
  · calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, (g n - g' n)‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ε := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => h n)
      _ = ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp

lemma continuous_comp_coe (F : C(AddCircle (1 : ℝ), ℂ)) :
    Continuous fun t : ℝ => F (t : AddCircle (1 : ℝ)) :=
  F.continuous.comp continuous_quotient_mk'

lemma intervalIntegrable_comp_coe (F : C(AddCircle (1 : ℝ), ℂ)) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => F (t : AddCircle (1 : ℝ))) MeasureTheory.volume a b :=
  (continuous_comp_coe F).intervalIntegrable a b

lemma tendsto_avg_fourier {x : ℕ → ℝ}
    (hx : ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop (𝓝 0))
    (h : ℤ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, fourier h ((x n : ℝ) : AddCircle (1 : ℝ))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, fourier h (t : AddCircle (1 : ℝ)))) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [fourier_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      intervalIntegral.integral_const, sub_zero, one_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  · have hint : ∫ t in (0 : ℝ)..1, fourier h (t : AddCircle (1 : ℝ)) = 0 := by
      have hc : (2 * Real.pi * Complex.I * h : ℂ) ≠ 0 := by
        have : (h : ℂ) ≠ 0 := by exact_mod_cast hh
        simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
      simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one]
      rw [integral_exp_mul_complex hc]
      have h1 : cexp (2 * Real.pi * Complex.I * h) = 1 := by
        rw [← Complex.exp_int_mul_two_pi_mul_I h]
        congr 1
        ring
      simp [h1]
    rw [hint]
    refine (hx h hh).congr fun N => ?_
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [fourier_coe_apply, Complex.ofReal_one, div_one]
    congr 1
    ring

lemma tendsto_avg_continuousMap {x : ℕ → ℝ}
    (hx : ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop (𝓝 0))
    (F : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, F ((x n : ℝ) : AddCircle (1 : ℝ))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, F (t : AddCircle (1 : ℝ)))) := by
  have hspan : ∀ P ∈ Submodule.span ℂ (Set.range (@fourier 1)),
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
        ∑ n ∈ Finset.range N, P ((x n : ℝ) : AddCircle (1 : ℝ))) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ)))) := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨h, rfl⟩ := hP
      exact tendsto_avg_fourier hx h
    | zero => simp
    | add P P' _ _ hP hP' =>
      simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
      rw [intervalIntegral.integral_add (intervalIntegrable_comp_coe P 0 1)
        (intervalIntegrable_comp_coe P' 0 1)]
      exact hP.add hP'
    | smul c P _ hP =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        intervalIntegral.integral_const_mul]
      simp_rw [mul_left_comm _ c]
      exact hP.const_mul c
  have hF : F ∈ closure (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(AddCircle (1 : ℝ), ℂ))
      := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    trivial
  refine tendsto_of_forall_approx fun ε hε => ?_
  obtain ⟨P, hP, hFP⟩ := Metric.mem_closure_iff.1 hF ε hε
  have hpt : ∀ y, ‖F y - P y‖ ≤ ε := fun y => by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist y).trans hFP.le
  refine ⟨_, _, hspan P hP, norm_avg_sub_avg_le hε.le (fun n => hpt _), ?_⟩
  rw [← intervalIntegral.integral_sub (intervalIntegrable_comp_coe F 0 1)
    (intervalIntegrable_comp_coe P 0 1)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hpt _).trans ?_
  simp

noncomputable def trapezoid (a b δ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - (a - δ)) / δ) ((b + δ - t) / δ)))

lemma continuous_trapezoid (a b δ : ℝ) : Continuous (trapezoid a b δ) := by
  unfold trapezoid
  fun_prop

lemma trapezoid_nonneg (a b δ t : ℝ) : 0 ≤ trapezoid a b δ t := le_max_left _ _

lemma trapezoid_le_one (a b δ t : ℝ) : trapezoid a b δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma trapezoid_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc a b) :
    trapezoid a b δ t = 1 := by
  have h1 : 1 ≤ (t - (a - δ)) / δ := by rw [le_div_iff₀ hδ]; linarith [ht.1]
  have h2 : 1 ≤ (b + δ - t) / δ := by rw [le_div_iff₀ hδ]; linarith [ht.2]
  rw [trapezoid, min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

lemma trapezoid_eq_zero {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ ∨ b + δ ≤ t) :
    trapezoid a b δ t = 0 := by
  have : min ((t - (a - δ)) / δ) ((b + δ - t) / δ) ≤ 0 := by
    rcases ht with ht | ht
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  exact max_eq_left ((min_le_right _ _).trans this)

lemma integral_trapezoid_le {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b) (hlo : -1 ≤ a - δ)
    (hhi : b + δ ≤ 2) : ∫ t in (-1 : ℝ)..2, trapezoid a b δ t ≤ b - a + 2 * δ := by
  have hi : ∀ u v, IntervalIntegrable (trapezoid a b δ) MeasureTheory.volume u v :=
    fun u v => (continuous_trapezoid a b δ).intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (a - δ)) (hi (a - δ) 2),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (a - δ) (b + δ)) (hi (b + δ) 2)]
  have h1 : ∫ t in (-1 : ℝ)..(a - δ), trapezoid a b δ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    intro t ht
    rw [Set.uIcc_of_le hlo] at ht
    exact trapezoid_eq_zero hδ (Or.inl ht.2)
  have h3 : ∫ t in (b + δ)..2, trapezoid a b δ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    intro t ht
    rw [Set.uIcc_of_le hhi] at ht
    exact trapezoid_eq_zero hδ (Or.inr ht.1)
  have h2 : ∫ t in (a - δ)..(b + δ), trapezoid a b δ t ≤ ∫ t in (a - δ)..(b + δ), (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const
      fun t _ => trapezoid_le_one a b δ t
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

noncomputable def periodicTrapezoid (a b δ t : ℝ) : ℝ :=
  trapezoid a b δ (t - 1) + trapezoid a b δ t + trapezoid a b δ (t + 1)

lemma continuous_periodicTrapezoid (a b δ : ℝ) : Continuous (periodicTrapezoid a b δ) := by
  have hc := continuous_trapezoid a b δ
  unfold periodicTrapezoid
  fun_prop

lemma integral_periodicTrapezoid (a b δ : ℝ) :
    ∫ t in (0 : ℝ)..1, periodicTrapezoid a b δ t = ∫ t in (-1 : ℝ)..2, trapezoid a b δ t := by
  have hc := continuous_trapezoid a b δ
  have hi : ∀ u v, IntervalIntegrable (trapezoid a b δ) MeasureTheory.volume u v :=
    fun u v => hc.intervalIntegrable u v
  have hs : ∀ u v, IntervalIntegrable (fun t => trapezoid a b δ (t - 1))
      MeasureTheory.volume u v :=
    fun u v => (hc.comp (by fun_prop : Continuous fun t : ℝ => t - 1)).intervalIntegrable u v
  have ha : ∀ u v, IntervalIntegrable (fun t => trapezoid a b δ (t + 1))
      MeasureTheory.volume u v :=
    fun u v => (hc.comp (by fun_prop : Continuous fun t : ℝ => t + 1)).intervalIntegrable u v
  unfold periodicTrapezoid
  rw [intervalIntegral.integral_add ((hs 0 1).add (hi 0 1)) (ha 0 1),
    intervalIntegral.integral_add (hs 0 1) (hi 0 1),
    intervalIntegral.integral_comp_sub_right (trapezoid a b δ),
    intervalIntegral.integral_comp_add_right (trapezoid a b δ)]
  norm_num
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

lemma exists_continuousMap_eq_comp_fract {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (h01 : Φ 0 = Φ 1) :
    ∃ F : C(AddCircle (1 : ℝ), ℂ), ∀ t : ℝ, F t = (Φ (Int.fract t) : ℂ) := by
  refine ⟨⟨AddCircle.liftIco 1 0 (fun t => (Φ t : ℂ)), AddCircle.liftIco_zero_continuous
    (by simp [h01]) (Complex.continuous_ofReal.comp hΦ).continuousOn⟩, fun t => ?_⟩
  change AddCircle.liftIco 1 0 (fun t => (Φ t : ℂ)) (t : AddCircle (1 : ℝ)) = _
  rw [← AddCircle.coe_fract t, AddCircle.liftIco_coe_apply]
  simp [Int.fract_nonneg, Int.fract_lt_one]

lemma eventually_card_div_lt {x : ℕ → ℝ}
    (hx : ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {c : ℝ} (hc : b - a < c) :
    ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter fun n => Int.fract (x n) ∈ Set.Ico a b).card : ℝ) / N < c := by
  set δ := min ((c - (b - a)) / 4) 1 with hδdef
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδc : δ ≤ (c - (b - a)) / 4 := min_le_left _ _
  set Φ := periodicTrapezoid a b δ with hΦdef
  have e1 : trapezoid a b δ (0 - 1) = 0 := trapezoid_eq_zero hδ (Or.inl (by linarith))
  have e2 : trapezoid a b δ (1 + 1) = 0 := trapezoid_eq_zero hδ (Or.inr (by linarith))
  have h01 : Φ 0 = Φ 1 := by
    simp only [Φ, periodicTrapezoid, e1, e2, sub_self]
    ring
  obtain ⟨F, hF⟩ := exists_continuousMap_eq_comp_fract (continuous_periodicTrapezoid a b δ) h01
  have hint : ∫ t in (0 : ℝ)..1, F t = ((∫ t in (0 : ℝ)..1, Φ t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [hF]
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1, Int.fract_one]
      exact congrArg _ h01
    · rw [Int.fract_eq_self.2 ⟨ht.1, h1⟩]
  have hlim := tendsto_avg_continuousMap hx F
  rw [hint] at hlim
  have hreal : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, Φ (Int.fract (x n)))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, Φ t)) := by
    rw [← Filter.tendsto_ofReal_iff]
    refine hlim.congr fun N => ?_
    simp only [hF]
    push_cast
    rfl
  have hI : ∫ t in (0 : ℝ)..1, Φ t ≤ b - a + 2 * δ := by
    rw [hΦdef, integral_periodicTrapezoid]
    exact integral_trapezoid_le hδ hab (by linarith) (by linarith)
  filter_upwards [Filter.Tendsto.eventually_lt_const (show ∫ t in (0 : ℝ)..1, Φ t < c by linarith)
    hreal] with N hN
  refine lt_of_le_of_lt ?_ hN
  rw [div_eq_inv_mul, Finset.natCast_card_filter]
  gcongr with n hn
  split_ifs with hmem
  · have h1 : trapezoid a b δ (Int.fract (x n)) = 1 :=
      trapezoid_eq_one hδ (Set.Ico_subset_Icc_self hmem)
    simp only [Φ, periodicTrapezoid, h1]
    linarith [trapezoid_nonneg a b δ (Int.fract (x n) - 1),
      trapezoid_nonneg a b δ (Int.fract (x n) + 1)]
  · simp only [Φ, periodicTrapezoid]
    linarith [trapezoid_nonneg a b δ (Int.fract (x n) - 1),
      trapezoid_nonneg a b δ (Int.fract (x n) + 1), trapezoid_nonneg a b δ (Int.fract (x n))]

lemma isEquidistributedModOne_of_weyl {x : ℕ → ℝ}
    (hx : ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop (𝓝 0)) :
    IsEquidistributedModOne x := by
  rw [isEquidistributedModOne_iff]
  intro a b ha hab hb
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => eventually_card_div_lt hx ha hab hb hc⟩
  set ε := ((b - a) - c) / 2 with hε
  have h1 := eventually_card_div_lt hx le_rfl ha (by linarith) (c := a + ε) (by linarith)
  have h2 := eventually_card_div_lt hx (by linarith) hb le_rfl (c := 1 - b + ε) (by linarith)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hN1 hN2 hN
  have hsplit : (((Finset.range N).filter fun n => Int.fract (x n) ∈ Set.Ico a b).card : ℝ) =
      N - ((Finset.range N).filter fun n => Int.fract (x n) ∈ Set.Ico 0 a).card -
        ((Finset.range N).filter fun n => Int.fract (x n) ∈ Set.Ico b 1).card := by
    simp only [Finset.natCast_card_filter]
    rw [show (N : ℝ) = ∑ n ∈ Finset.range N, (1 : ℝ) by simp, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h0 := Int.fract_nonneg (x n)
    have h1 := Int.fract_lt_one (x n)
    simp only [Set.mem_Ico]
    split_ifs <;> grind
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hsplit, sub_div, sub_div, div_self hNpos.ne']
  linarith

lemma norm_cexp_sub_cexp_le (u v : ℝ) :
    ‖cexp (2 * Real.pi * Complex.I * (u : ℂ)) - cexp (2 * Real.pi * Complex.I * (v : ℂ))‖ ≤
      2 * Real.pi * |u - v| := by
  have h : cexp (2 * Real.pi * Complex.I * (u : ℂ)) - cexp (2 * Real.pi * Complex.I * (v : ℂ)) =
      cexp (2 * Real.pi * Complex.I * (v : ℂ)) *
        (cexp (Complex.I * ((2 * Real.pi * (u - v) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  have hv : ‖cexp (2 * Real.pi * Complex.I * (v : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [h, norm_mul, hv, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

lemma cexp_intCast_mul_eq_fract (h : ℤ) (y : ℝ) :
    cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (y : ℂ))) =
      cexp (2 * Real.pi * Complex.I * (((h * Int.fract y : ℝ)) : ℂ)) := by
  conv_lhs => rw [← Int.fract_add_floor y]
  have h1 : cexp (2 * Real.pi * Complex.I * ((h : ℂ) * ((⌊y⌋ : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I (h * ⌊y⌋)]
    congr 1
    push_cast
    ring
  rw [Complex.ofReal_add, mul_add, mul_add, Complex.exp_add, h1, mul_one]
  push_cast
  rfl

lemma sum_cexp_div_eq_zero {h : ℤ} (hh : h ≠ 0) {M : ℕ} (hM : |(h : ℝ)| < M) :
    ∑ j ∈ Finset.range M,
      cexp (2 * Real.pi * Complex.I * (((h * ((j : ℝ) / M) : ℝ)) : ℂ)) = 0 := by
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (abs_nonneg _) hM
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  set r := cexp (2 * Real.pi * Complex.I * h / M) with hr
  have hterm : ∀ j : ℕ, cexp (2 * Real.pi * Complex.I * (((h * ((j : ℝ) / M) : ℝ)) : ℂ)) =
      r ^ j := by
    intro j
    rw [hr, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hr1 : r ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hC : (h : ℂ) = n * M := by
      have : 2 * Real.pi * Complex.I * h = (n * M) * (2 * Real.pi * Complex.I) := by
        rw [div_eq_iff hM0] at hn
        rw [hn]
        ring
      exact mul_right_cancel₀ h2pi (by rw [← this]; ring)
    have hZ : h = n * M := by exact_mod_cast hC
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hh (by simpa using hZ)
    have h3 : (M : ℤ) ≤ |h| := by
      rw [hZ, abs_mul, Nat.abs_cast]
      nlinarith [Int.one_le_abs hn0]
    have h4 : ((M : ℤ) : ℝ) ≤ ((|h| : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  have hrM : r ^ M = 1 := by
    rw [hr, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I h]
    congr 1
    field_simp
  simp_rw [hterm]
  rw [geom_sum_eq hr1, hrM, sub_self, zero_div]

lemma tendsto_weyl_of_isEquidistributedModOne {x : ℕ → ℝ} (hx : IsEquidistributedModOne x)
    (h : ℤ) (hh : h ≠ 0) : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop
      (𝓝 0) := by
  refine tendsto_of_forall_approx fun ε hε => ?_
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, |(h : ℝ)| < M ∧ 2 * Real.pi * |(h : ℝ)| / ε ≤ M := by
    refine ⟨⌈2 * Real.pi * |(h : ℝ)| / ε⌉₊ + ⌈|(h : ℝ)|⌉₊ + 1, ?_, ?_⟩
    · push_cast
      linarith [Nat.le_ceil (|(h : ℝ)|), (Nat.ceil (2 * Real.pi * |(h : ℝ)| / ε)).cast_nonneg
        (α := ℝ)]
    · push_cast
      linarith [Nat.le_ceil (2 * Real.pi * |(h : ℝ)| / ε),
        (Nat.ceil (|(h : ℝ)|)).cast_nonneg (α := ℝ)]
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (abs_nonneg _) hM1
  set j : ℕ → ℕ := fun n => ⌊(M : ℝ) * Int.fract (x n)⌋₊ with hj
  set w : ℕ → ℂ := fun k =>
    cexp (2 * Real.pi * Complex.I * (((h * ((k : ℝ) / M) : ℝ)) : ℂ)) with hw
  have hjM : ∀ n, j n < M := fun n => by
    rw [hj, Nat.floor_lt (by have := Int.fract_nonneg (x n); positivity)]
    have := Int.fract_lt_one (x n)
    nlinarith
  have hjeq : ∀ n k, j n = k ↔ Int.fract (x n) ∈ Set.Ico ((k : ℝ) / M) ((k + 1 : ℝ) / M) := by
    intro n k
    rw [hj, Nat.floor_eq_iff (by have := Int.fract_nonneg (x n); positivity), Set.mem_Ico,
      div_le_iff₀ hMpos, lt_div_iff₀ hMpos, mul_comm (Int.fract (x n))]
  have hjle : ∀ n, |Int.fract (x n) - (j n : ℝ) / M| ≤ 1 / M := by
    intro n
    have h1 := (hjeq n (j n)).1 rfl
    rw [abs_le]
    constructor
    · have : (j n : ℝ) / M ≤ Int.fract (x n) := h1.1
      have : (0 : ℝ) ≤ 1 / M := by positivity
      linarith
    · have : Int.fract (x n) < ((j n : ℝ) + 1) / M := h1.2
      rw [add_div] at this
      linarith
  refine ⟨fun N => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, w (j n),
    ∑ k ∈ Finset.range M, w k * ((1 / M : ℝ) : ℂ), ?_, ?_, ?_⟩
  · have hfib : ∀ N : ℕ, (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, w (j n) =
        ∑ k ∈ Finset.range M, w k * (((((Finset.range N).filter fun n =>
          Int.fract (x n) ∈ Set.Ico ((k : ℝ) / M) ((k + 1 : ℝ) / M)).card : ℝ) / N : ℝ) : ℂ) := by
      intro N
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range M)
        (fun n _ => Finset.mem_range.2 (hjM n)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfil : ((Finset.range N).filter fun n => j n = k) = (Finset.range N).filter fun n =>
          Int.fract (x n) ∈ Set.Ico ((k : ℝ) / M) ((k + 1 : ℝ) / M) :=
        Finset.filter_congr fun n _ => hjeq n k
      rw [Finset.sum_congr rfl (g := fun _ => w k) (fun n hn => by
        rw [(Finset.mem_filter.1 hn).2]), Finset.sum_const, hfil, nsmul_eq_mul]
      push_cast
      ring
    simp_rw [hfib]
    refine tendsto_finsetSum _ fun k hk =>
      tendsto_const_nhds.mul (Tendsto.ofReal ?_)
    have hk' : (k : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 hk
    have := (isEquidistributedModOne_iff x).1 hx (k / M) ((k + 1) / M) (by positivity)
      (by gcongr; linarith) (by rw [div_le_one hMpos]; exact hk')
    convert this using 2
    field_simp
    ring
  · intro N
    refine norm_avg_sub_avg_le hε.le (fun n => ?_) N
    rw [cexp_intCast_mul_eq_fract, hw]
    refine (norm_cexp_sub_cexp_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    calc 2 * Real.pi * (|(h : ℝ)| * |Int.fract (x n) - (j n : ℝ) / M|)
        ≤ 2 * Real.pi * (|(h : ℝ)| * (1 / M)) := by gcongr; exact hjle n
      _ = 2 * Real.pi * |(h : ℝ)| / M := by ring
      _ ≤ ε := by rw [div_le_iff₀ hMpos]; rw [div_le_iff₀ hε] at hM2; linarith
  · rw [← Finset.sum_mul, hw, sum_cexp_div_eq_zero hh hM1, zero_mul, sub_zero, norm_zero]
    exact hε.le

end WeylCriterionProof

theorem weylCriterion : WeylCriterion := fun _ =>
  ⟨WeylCriterionProof.tendsto_weyl_of_isEquidistributedModOne,
    WeylCriterionProof.isEquidistributedModOne_of_weyl⟩

end OMA.Mo366757

end Formalization_Analytic_WeylCriterion

/- Formalization.Equidistribution.PrimeSums -/
section Formalization_Equidistribution_PrimeSums

namespace OMA.Mo366757.PrimeSums

open Filter Topology ArithmeticFunction

lemma norm_sum_vonMangoldt_sub_sum_primesLE_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * f n -
      ∑ p ∈ Nat.primesLE N, (Real.log p : ℂ) * f p‖ ≤
        Chebyshev.psi N - Chebyshev.theta N := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) Nat.Prime
    (fun n => (vonMangoldt n : ℂ) * f n)
  have hprime : ∑ n ∈ (Finset.range (N + 1)).filter Nat.Prime, (vonMangoldt n : ℂ) * f n =
      ∑ p ∈ Nat.primesLE N, (Real.log p : ℂ) * f p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]
  rw [← hsplit, hprime, add_sub_cancel_left]
  have hψθ : Chebyshev.psi N - Chebyshev.theta N =
      ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ n.Prime), vonMangoldt n := by
    have h1 : ∑ n ∈ (Finset.Ioc 0 N).filter Nat.Prime, vonMangoldt n =
        ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Real.log p :=
      Finset.sum_congr rfl fun p hp => vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2
    rw [Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 N) Nat.Prime, h1]
    ring
  rw [hψθ]
  calc ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime), (vonMangoldt n : ℂ) * f n‖
      ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime), vonMangoldt n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (hf n)
    _ = ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ n.Prime), vonMangoldt n := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hn ⊢
          exact ⟨by omega, hn.2⟩
        · intro n hn hn'
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hn hn'
          have : n = 0 := by
            by_contra h0
            exact hn' ⟨⟨Nat.pos_of_ne_zero h0, by omega⟩, hn.2⟩
          subst this
          simp

lemma eventually_norm_sum_log_mul_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hΛ : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * f n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ‖∑ p ∈ Nat.primesLE N, (Real.log p : ℂ) * f p‖ ≤ η * N := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h1 : ∀ᶠ N : ℕ in atTop, ‖(N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * f n‖ < η / 2 := by
    have := hΛ.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hη))
  have h2 : ∀ᶠ N : ℕ in atTop, C * Real.sqrt N ≤ η / 2 * N := by
    filter_upwards [eventually_ge_atTop ⌈(2 * |C| / η) ^ 2⌉₊] with N hN
    have hN' : (2 * |C| / η) ^ 2 ≤ N := Nat.ceil_le.1 hN
    have hs : 2 * |C| / η ≤ Real.sqrt N := (le_abs_self _).trans (Real.abs_le_sqrt hN')
    rw [div_le_iff₀ hη] at hs
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    calc C * Real.sqrt N ≤ |C| * Real.sqrt N := mul_le_mul_of_nonneg_right (le_abs_self C) hs0
      _ ≤ η / 2 * Real.sqrt N * Real.sqrt N := by gcongr; linarith
      _ = η / 2 * N := by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hN1 hN2 hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : ‖∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * f n‖ ≤ η / 2 * N := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hNpos] at hN1
    linarith
  have h4 := norm_sum_vonMangoldt_sub_sum_primesLE_le f hf N
  have h5 := hC N
  calc ‖∑ p ∈ Nat.primesLE N, (Real.log p : ℂ) * f p‖
      = ‖∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * f n -
          (∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * f n -
            ∑ p ∈ Nat.primesLE N, (Real.log p : ℂ) * f p)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ η * N := by linarith

lemma eventually_log_le_mul_rpow {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Real.log N ≤ η * (N : ℝ) ^ r := by
  have := (isLittleO_log_rpow_atTop hr).bound hη
  filter_upwards [tendsto_natCast_atTop_atTop.eventually this] with N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hN
  exact (le_abs_self _).trans hN

lemma eventually_mul_le_card_primesLE_mul_log :
    ∀ᶠ N : ℕ in atTop, Real.log 2 / 2 * N ≤ (Nat.primesLE N).card * Real.log N := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev := eventually_log_le_mul_rpow (r := 1) one_pos (η := Real.log 2 / 4) (by positivity)
  have hev' : ∀ᶠ N : ℕ in atTop, Real.log (N + 1) ≤ Real.log 2 / 4 * (N + 1) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hev] with N hN
    simpa [Real.rpow_one] using hN
  filter_upwards [hev', eventually_ge_atTop 2] with N hN hN2
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have h := Chebyshev.pi_ge N
  rw [div_le_iff₀ hlogN, ← Nat.primesLE_card_eq_primeCounting] at h
  nlinarith

lemma eventually_norm_sum_primesLE_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hΛ : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * f n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ p ∈ Nat.primesLE N, f p‖ ≤ ε * (Nat.primesLE N).card := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c := Real.log 2 / 2 with hcdef
  have hc : 0 < c := by positivity
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := half_pos hε
  set η := ε * c / 4 with hηdef
  have hη : 0 < η := by positivity
  filter_upwards [eventually_norm_sum_log_mul_le hf hΛ hη, eventually_mul_le_card_primesLE_mul_log,
    eventually_log_le_mul_rpow hδ (half_pos hη), eventually_log_le_mul_rpow one_pos (half_pos hη),
    eventually_ge_atTop 2] with N hΘ hπ hl1 hl2' hN2
  rw [← hcdef] at hπ
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 0 < L := Real.log_pos hN1
  set S := Nat.primesLE N with hSdef
  set X := (N : ℝ) ^ (1 - δ) with hXdef
  have hX0 : 0 ≤ X := Real.rpow_nonneg hN0.le _
  have hdec : (L : ℂ) * ∑ p ∈ S, f p = ∑ p ∈ S, (Real.log p : ℂ) * f p +
      ∑ p ∈ S, ((L - Real.log p : ℝ) : ℂ) * f p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  have hw : ∀ p ∈ S, 0 ≤ L - Real.log p ∧ L - Real.log p ≤ L := by
    intro p hp
    have hp' := Nat.mem_primesLE.1 hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.2.one_lt.le
    constructor
    · exact sub_nonneg.2 (Real.log_le_log (by linarith) (by exact_mod_cast hp'.1))
    · linarith [Real.log_nonneg h1]
  have hlarge : ∀ p ∈ S, ¬ ((p : ℝ) ≤ X) → L - Real.log p ≤ δ * L := by
    intro p _ hpX
    push Not at hpX
    have h1 : Real.log X < Real.log p := Real.log_lt_log (Real.rpow_pos_of_pos hN0 _) hpX
    rw [hXdef, Real.log_rpow hN0] at h1
    linarith
  have hsmall : ((S.filter fun p : ℕ => (p : ℝ) ≤ X).card : ℝ) ≤ X + 1 := by
    have hsub : S.filter (fun p : ℕ => (p : ℝ) ≤ X) ⊆ Finset.range (⌊X⌋₊ + 1) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.le_floor hp.2)
    calc ((S.filter fun p : ℕ => (p : ℝ) ≤ X).card : ℝ)
        ≤ ((Finset.range (⌊X⌋₊ + 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = ⌊X⌋₊ + 1 := by simp
      _ ≤ X + 1 := by gcongr; exact Nat.floor_le hX0
  have hwsum : ∑ p ∈ S, (L - Real.log p) ≤ (X + 1) * L + δ * L * S.card := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ X)]
    have e1 : ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ X), (L - Real.log p) ≤
        (S.filter fun p : ℕ => (p : ℝ) ≤ X).card * L := by
      calc _ ≤ ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ X), L :=
            Finset.sum_le_sum fun p hp => (hw p (Finset.mem_filter.1 hp).1).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have e2 : ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ X), (L - Real.log p) ≤
        (S.filter fun p : ℕ => ¬ (p : ℝ) ≤ X).card * (δ * L) := by
      calc _ ≤ ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ X), δ * L :=
            Finset.sum_le_sum fun p hp =>
              hlarge p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have e3 : ((S.filter fun p : ℕ => ¬ (p : ℝ) ≤ X).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hδL : 0 ≤ δ * L := by positivity
    have e4 := mul_le_mul_of_nonneg_right hsmall hL.le
    have e5 := mul_le_mul_of_nonneg_right e3 hδL
    linarith
  have hnorm2 : ‖∑ p ∈ S, ((L - Real.log p : ℝ) : ℂ) * f p‖ ≤ ∑ p ∈ S, (L - Real.log p) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw p hp).1]
    exact mul_le_of_le_one_right (hw p hp).1 (hf p)
  have hmain : L * ‖∑ p ∈ S, f p‖ ≤ η * N + ((X + 1) * L + δ * L * S.card) := by
    have h1 : ‖(L : ℂ) * ∑ p ∈ S, f p‖ = L * ‖∑ p ∈ S, f p‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
    rw [← h1, hdec]
    exact (norm_add_le _ _).trans (add_le_add hΘ (hnorm2.trans hwsum))
  have hXN : X * (N : ℝ) ^ δ = N := by
    rw [hXdef, ← Real.rpow_add hN0]
    simp
  have hXL : (X + 1) * L ≤ η * N := by
    rw [Real.rpow_one] at hl2'
    calc (X + 1) * L = X * L + L := by ring
      _ ≤ X * (η / 2 * (N : ℝ) ^ δ) + η / 2 * N := by gcongr
      _ = η * N := by rw [mul_left_comm, hXN]; ring
  have hηN : η * N ≤ ε / 4 * (S.card * L) := by
    rw [hηdef]
    have := mul_le_mul_of_nonneg_left hπ (by positivity : (0 : ℝ) ≤ ε / 4)
    linarith
  have hfinal : L * ‖∑ p ∈ S, f p‖ ≤ L * (ε * S.card) := by
    rw [hδdef] at hmain
    nlinarith
  exact le_of_mul_le_mul_left hfinal hL

lemma primesLE_eq_image_nth (K : ℕ) :
    Nat.primesLE (Nat.nth Nat.Prime K - 1) = (Finset.range K).image (Nat.nth Nat.Prime) := by
  have hPK : K + 2 ≤ Nat.nth Nat.Prime K := Nat.add_two_le_nth_prime K
  ext p
  rw [Nat.mem_primesLE, Finset.mem_image]
  constructor
  · rintro ⟨hpN, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    rw [Finset.mem_range]
    have := Nat.count_strict_mono hp (show p < Nat.nth Nat.Prime K by omega)
    rwa [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at this
  · rintro ⟨k, hk, rfl⟩
    have : Nat.nth Nat.Prime k < Nat.nth Nat.Prime K :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Finset.mem_range.1 hk)
    exact ⟨by omega, Nat.prime_nth_prime k⟩

theorem tendsto_avg_nth_prime_of_vonMangoldt {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hΛ : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * f n) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ => (K : ℂ)⁻¹ * ∑ k ∈ Finset.range K, f (Nat.nth Nat.Prime k)) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (eventually_norm_sum_primesLE_le hf hΛ (half_pos hε))
  refine ⟨N0 + 1, fun K hK => ?_⟩
  have hPK : K + 2 ≤ Nat.nth Nat.Prime K := Nat.add_two_le_nth_prime K
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  have hS := primesLE_eq_image_nth K
  have hsum : ∑ k ∈ Finset.range K, f (Nat.nth Nat.Prime k) =
      ∑ p ∈ Nat.primesLE (Nat.nth Nat.Prime K - 1), f p := by
    rw [hS, Finset.sum_image fun a _ b _ h => hinj h]
  have hcard : (Nat.primesLE (Nat.nth Nat.Prime K - 1)).card = K := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hb := hN0 (Nat.nth Nat.Prime K - 1) (by omega)
  rw [hcard] at hb
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast, hsum]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  calc (K : ℝ)⁻¹ * ‖∑ p ∈ Nat.primesLE (Nat.nth Nat.Prime K - 1), f p‖
      ≤ (K : ℝ)⁻¹ * (ε / 2 * K) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end OMA.Mo366757.PrimeSums

end Formalization_Equidistribution_PrimeSums

/- Formalization.ExpSum.Basic -/
section Formalization_ExpSum_Basic

namespace OMA.Mo366757.ExpSum

open Complex

noncomputable def expPhase (x : ℝ) : ℂ := cexp (2 * Real.pi * I * x)

theorem expPhase_def (x : ℝ) : expPhase x = cexp (2 * Real.pi * I * x) := (rfl)

theorem norm_expPhase (x : ℝ) : ‖expPhase x‖ = 1 := by
  rw [expPhase, show (2 * Real.pi * I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem expPhase_add (x y : ℝ) : expPhase (x + y) = expPhase x * expPhase y := by
  rw [expPhase, expPhase, expPhase, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem expPhase_zero : expPhase 0 = 1 := by simp [expPhase]

theorem expPhase_neg (x : ℝ) : expPhase (-x) = (starRingEnd ℂ) (expPhase x) := by
  rw [expPhase, expPhase, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

theorem expPhase_sub (x y : ℝ) :
    expPhase (x - y) = expPhase x * (starRingEnd ℂ) (expPhase y) := by
  rw [sub_eq_add_neg, expPhase_add, expPhase_neg]

theorem expPhase_intCast (n : ℤ) : expPhase n = 1 := by
  rw [expPhase, show (2 * Real.pi * I * ((n : ℝ) : ℂ)) = n * (2 * Real.pi * I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem expPhase_natCast (n : ℕ) : expPhase n = 1 := by
  exact_mod_cast expPhase_intCast n

theorem expPhase_add_natCast (x : ℝ) (n : ℕ) : expPhase (x + n) = expPhase x := by
  rw [expPhase_add, expPhase_natCast, mul_one]

theorem expPhase_eq_cos_add_sin (x : ℝ) :
    expPhase x = ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * I := by
  rw [expPhase, show (2 * Real.pi * I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_mul_I]
  push_cast; ring

theorem norm_sum_expPhase_neg {ι : Type*} (s : Finset ι) (φ : ι → ℝ) :
    ‖∑ n ∈ s, expPhase (-φ n)‖ = ‖∑ n ∈ s, expPhase (φ n)‖ := by
  simp_rw [expPhase_neg, ← map_sum, Complex.norm_conj]

theorem norm_sum_expPhase_le_card {ι : Type*} (s : Finset ι) (φ : ι → ℝ) :
    ‖∑ n ∈ s, expPhase (φ n)‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_expPhase]

end OMA.Mo366757.ExpSum

end Formalization_ExpSum_Basic

/- Formalization.ExpSum.KusminLandau -/
section Formalization_ExpSum_KusminLandau

namespace OMA.Mo366757.ExpSum

open Complex Finset

noncomputable def klImag (Δ : ℝ) : ℝ :=
  -(1 / 2) * (Real.cos (Real.pi * Δ) / Real.sin (Real.pi * Δ))

theorem expPhase_sub_one_mul_klCoeff (Δ : ℝ) (h : Real.sin (Real.pi * Δ) ≠ 0) :
    (expPhase Δ - 1) * ((-1 / 2 : ℂ) + (klImag Δ : ℂ) * I) = 1 := by
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * Δ)
  have ht : Real.cos (Real.pi * Δ) / Real.sin (Real.pi * Δ) * Real.sin (Real.pi * Δ) =
      Real.cos (Real.pi * Δ) := div_mul_cancel₀ _ h
  rw [expPhase_eq_cos_add_sin, show 2 * Real.pi * Δ = 2 * (Real.pi * Δ) by ring,
    Real.cos_two_mul, Real.sin_two_mul, klImag]
  set s := Real.sin (Real.pi * Δ)
  set c := Real.cos (Real.pi * Δ)
  set t := c / s
  have hsc' : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hsc
  have ht' : (t : ℂ) * s = c := by exact_mod_cast ht
  push_cast
  linear_combination ((c : ℂ) + I * s) * ht' - I * (t : ℂ) * hsc' - (s : ℂ) * c * t * I_sq

theorem sin_pi_mul_pos {δ Δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ Δ) (h2 : Δ ≤ 1 - δ) :
    0 < Real.sin (Real.pi * Δ) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos Real.pi_pos (by linarith)
  · nlinarith [Real.pi_pos]

theorem two_mul_le_sin_pi_mul {δ Δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ Δ) (h2 : Δ ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * Δ) := by
  rcases le_total Δ (1 / 2) with h | h
  · have := Real.mul_le_sin (x := Real.pi * Δ) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    rw [show 2 / Real.pi * (Real.pi * Δ) = 2 * Δ by field_simp] at this
    linarith
  · have := Real.mul_le_sin (x := Real.pi * (1 - Δ)) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    rw [show 2 / Real.pi * (Real.pi * (1 - Δ)) = 2 * (1 - Δ) by field_simp,
      show Real.pi * (1 - Δ) = Real.pi - Real.pi * Δ by ring, Real.sin_pi_sub] at this
    linarith

theorem abs_klImag_le {δ Δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ Δ) (h2 : Δ ≤ 1 - δ) :
    |klImag Δ| ≤ 1 / (4 * δ) := by
  have hs := sin_pi_mul_pos hδ h1 h2
  have hs2 := two_mul_le_sin_pi_mul hδ h1 h2
  have hc := Real.abs_cos_le_one (Real.pi * Δ)
  rw [klImag, abs_mul, abs_div, abs_of_pos hs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 1 / 2 * (|Real.cos (Real.pi * Δ)| / Real.sin (Real.pi * Δ))
      ≤ 1 / 2 * (1 / Real.sin (Real.pi * Δ)) := by gcongr
    _ ≤ 1 / 2 * (1 / (2 * δ)) := by gcongr
    _ = 1 / (4 * δ) := by field_simp; ring

theorem klImag_mono {Δ₁ Δ₂ : ℝ} (h0 : 0 < Δ₁) (h12 : Δ₁ ≤ Δ₂) (h2 : Δ₂ < 1) :
    klImag Δ₁ ≤ klImag Δ₂ := by
  have hs1 : 0 < Real.sin (Real.pi * Δ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (Real.pi * Δ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsub : 0 ≤ Real.sin (Real.pi * Δ₂ - Real.pi * Δ₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  rw [Real.sin_sub] at hsub
  unfold klImag
  have : Real.cos (Real.pi * Δ₂) / Real.sin (Real.pi * Δ₂) ≤
      Real.cos (Real.pi * Δ₁) / Real.sin (Real.pi * Δ₁) := by
    rw [div_le_div_iff₀ hs2 hs1]
    nlinarith
  linarith

theorem norm_sum_expPhase_le_of_monotone_increments (φ : ℕ → ℝ) (p q : ℕ) {δ : ℝ}
    (hδ : 0 < δ)
    (hΔ : ∀ n, p ≤ n → n < q → δ ≤ φ (n + 1) - φ n ∧ φ (n + 1) - φ n ≤ 1 - δ)
    (hmono : ∀ n, p ≤ n → n + 1 < q → φ (n + 1) - φ n ≤ φ (n + 2) - φ (n + 1)) :
    ‖∑ n ∈ Icc p q, expPhase (φ n)‖ ≤ 2 + 1 / δ := by
  have hδ' : 0 ≤ 1 / δ := by positivity
  rcases le_or_gt q p with hqp | hpq
  · refine (norm_sum_expPhase_le_card _ _).trans ?_
    have : (Icc p q).card ≤ 1 := by
      rw [Nat.card_Icc]; omega
    have : ((Icc p q).card : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  set Δ : ℕ → ℝ := fun n => φ (n + 1) - φ n with hΔdef
  set E : ℕ → ℂ := fun n => expPhase (φ n) with hE
  set cc : ℕ → ℂ := fun n => (-1 / 2 : ℂ) + (klImag (Δ n) : ℂ) * I with hcc
  have hkey : ∀ n, p ≤ n → n < q → cc n * (E (n + 1) - E n) = E n := by
    intro n h1 h2
    obtain ⟨hl, hu⟩ := hΔ n h1 h2
    have hs := (sin_pi_mul_pos hδ hl hu).ne'
    have hE1 : E (n + 1) = E n * expPhase (Δ n) := by
      simp only [hE, hΔdef, ← expPhase_add]; congr 1; ring
    have h1 : (expPhase (Δ n) - 1) * cc n = 1 := expPhase_sub_one_mul_klCoeff (Δ n) hs
    rw [hE1]
    linear_combination (E n) * h1
  have hccnorm : ∀ n, p ≤ n → n < q → ‖cc n‖ ≤ 1 / 2 + 1 / (4 * δ) := by
    intro n h1 h2
    obtain ⟨hl, hu⟩ := hΔ n h1 h2
    refine (norm_add_le _ _).trans ?_
    have := abs_klImag_le hδ hl hu
    have h12 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, h12]
    linarith [le_abs_self (klImag (Δ n))]
  
  have hind : ∀ m, p ≤ m → m + 1 ≤ q →
      ‖∑ n ∈ Ico p (m + 1), E n - cc m * E (m + 1) + cc p * E p‖ ≤
        klImag (Δ m) - klImag (Δ p) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro hq
      have := hkey p le_rfl (by omega)
      rw [Nat.Ico_succ_singleton, sum_singleton]
      have : E p - cc p * E (p + 1) + cc p * E p = 0 := by
        linear_combination (-1 : ℂ) * this
      rw [this]; simp
    | succ m hm ih =>
      intro hq
      have ih := ih (by omega)
      have hk := hkey (m + 1) (by omega) (by omega)
      rw [sum_Ico_succ_top (by omega)]
      have : ∑ n ∈ Ico p (m + 1), E n + E (m + 1) - cc (m + 1) * E (m + 1 + 1) + cc p * E p =
          (∑ n ∈ Ico p (m + 1), E n - cc m * E (m + 1) + cc p * E p) +
            (cc m - cc (m + 1)) * E (m + 1) := by
        linear_combination (-1 : ℂ) * hk
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have hdiff : ‖(cc m - cc (m + 1)) * E (m + 1)‖ = klImag (Δ (m + 1)) - klImag (Δ m) := by
        rw [norm_mul, hE]
        simp only [norm_expPhase, mul_one, hcc]
        rw [show (-1 / 2 : ℂ) + (klImag (Δ m) : ℂ) * I -
            ((-1 / 2 : ℂ) + (klImag (Δ (m + 1)) : ℂ) * I) =
              ((klImag (Δ m) - klImag (Δ (m + 1)) : ℝ) : ℂ) * I by push_cast; ring]
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_of_nonpos]
        · ring
        · have h1 := hΔ m hm (by omega)
          have h2 := hΔ (m + 1) (by omega) (by omega)
          have h3 := hmono m hm (by omega)
          have := klImag_mono (Δ₁ := Δ m) (Δ₂ := Δ (m + 1)) (by linarith) h3 (by linarith)
          linarith
      rw [hdiff]
      linarith
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hI := hind m (by omega) le_rfl
  rw [← Finset.Ico_insert_right (by omega), sum_insert (by simp), add_comm]
  have hb1 := hΔ m (by omega) (by omega)
  have hb2 := hΔ p le_rfl (by omega)
  have ht1 := abs_klImag_le hδ hb1.1 hb1.2
  have ht2 := abs_klImag_le hδ hb2.1 hb2.2
  have hc1 := hccnorm m (by omega) (by omega)
  have hc2 := hccnorm p le_rfl (by omega)
  have hEn : ∀ n, ‖E n‖ = 1 := fun n => norm_expPhase _
  calc ‖∑ n ∈ Ico p (m + 1), E n + E (m + 1)‖
      ≤ ‖∑ n ∈ Ico p (m + 1), E n - cc m * E (m + 1) + cc p * E p‖ + ‖cc m * E (m + 1)‖ +
          ‖cc p * E p‖ + ‖E (m + 1)‖ := by
        have : ∑ n ∈ Ico p (m + 1), E n + E (m + 1) =
            (∑ n ∈ Ico p (m + 1), E n - cc m * E (m + 1) + cc p * E p) + cc m * E (m + 1) -
              cc p * E p + E (m + 1) := by ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (klImag (Δ m) - klImag (Δ p)) + (1 / 2 + 1 / (4 * δ)) + (1 / 2 + 1 / (4 * δ)) + 1 := by
        simp only [norm_mul, hEn, mul_one]
        gcongr
    _ ≤ 2 + 1 / δ := by
        have : 1 / (4 * δ) = (1 / δ) / 4 := by field_simp
        rw [abs_le] at ht1 ht2
        linarith

theorem norm_sum_expPhase_le_of_deriv (f f' : ℝ → ℝ) (p q : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x ∈ Set.Icc (p : ℝ) q, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc (p : ℝ) q, δ ≤ f' x ∧ f' x ≤ 1 - δ)
    (hmono : MonotoneOn f' (Set.Icc (p : ℝ) q) ∨ AntitoneOn f' (Set.Icc (p : ℝ) q)) :
    ‖∑ n ∈ Icc p q, expPhase (f n)‖ ≤ 2 + 1 / δ := by
  have hξ : ∀ n : ℕ, p ≤ n → n < q → ∃ ξ ∈ Set.Ioo (n : ℝ) (n + 1),
      f ((n + 1 : ℕ) : ℝ) - f n = f' ξ := by
    intro n h1 h2
    have hsub : Set.Icc (n : ℝ) (n + 1) ⊆ Set.Icc (p : ℝ) q := by
      intro x hx
      have : (p : ℝ) ≤ n := by exact_mod_cast h1
      have : (n : ℝ) + 1 ≤ q := by exact_mod_cast h2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one (n : ℝ))
      (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hf x (hsub (Set.Ioo_subset_Icc_self hx)))
    refine ⟨ξ, hξ, ?_⟩
    rw [heq]; push_cast; ring
  have hmem : ∀ n : ℕ, p ≤ n → n < q → ∀ ξ ∈ Set.Ioo (n : ℝ) (n + 1),
      ξ ∈ Set.Icc (p : ℝ) q := by
    intro n h1 h2 ξ hξ
    have : (p : ℝ) ≤ n := by exact_mod_cast h1
    have : (n : ℝ) + 1 ≤ q := by exact_mod_cast h2
    exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  rcases hmono with hmono | hmono
  · apply norm_sum_expPhase_le_of_monotone_increments (fun n => f n) p q hδ
    · intro n h1 h2
      obtain ⟨ξ, hξ1, heq⟩ := hξ n h1 h2
      rw [heq]
      exact hb ξ (hmem n h1 h2 ξ hξ1)
    · intro n h1 h2
      obtain ⟨ξ, hξ1, heq⟩ := hξ n h1 (by omega)
      obtain ⟨η, hη1, heq'⟩ := hξ (n + 1) (by omega) h2
      rw [heq, heq']
      apply hmono (hmem n h1 (by omega) ξ hξ1) (hmem (n + 1) (by omega) h2 η hη1)
      have := hξ1.2; have := hη1.1; push_cast at *; linarith
  · rw [← norm_sum_expPhase_neg]
    have : ∀ n ∈ Icc p q, expPhase (-f n) = expPhase ((n : ℝ) - f n) := by
      intro n _
      rw [sub_eq_neg_add, expPhase_add_natCast]
    rw [sum_congr rfl this]
    apply norm_sum_expPhase_le_of_monotone_increments (fun n => (n : ℝ) - f n) p q hδ
    · intro n h1 h2
      obtain ⟨ξ, hξ1, heq⟩ := hξ n h1 h2
      have := hb ξ (hmem n h1 h2 ξ hξ1)
      constructor <;> push_cast at heq ⊢ <;> linarith
    · intro n h1 h2
      obtain ⟨ξ, hξ1, heq⟩ := hξ n h1 (by omega)
      obtain ⟨η, hη1, heq'⟩ := hξ (n + 1) (by omega) h2
      have := hmono (hmem n h1 (by omega) ξ hξ1) (hmem (n + 1) (by omega) h2 η hη1)
        (by have := hξ1.2; have := hη1.1; push_cast at *; linarith)
      rw [show n + 1 + 1 = n + 2 from rfl] at heq'
      push_cast at heq heq' ⊢
      linarith

end OMA.Mo366757.ExpSum

end Formalization_ExpSum_KusminLandau

/- Formalization.ExpSum.WeylDifferencing -/
section Formalization_ExpSum_WeylDifferencing

namespace OMA.Mo366757.ExpSum

open Complex Finset

noncomputable def autocorr (z : ℕ → ℂ) (a b j : ℕ) : ℂ :=
  ∑ m ∈ Ioc a b, z (m + j) * (starRingEnd ℂ) (z m)

theorem autocorr_def (z : ℕ → ℂ) (a b j : ℕ) :
    autocorr z a b j = ∑ m ∈ Ioc a b, z (m + j) * (starRingEnd ℂ) (z m) := (rfl)

theorem sq_mul_norm_sq_sum_le (z : ℕ → ℂ) (a b H : ℕ) (hHa : H ≤ a + 1)
    (hz : ∀ n, n ∉ Ioc a b → z n = 0) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ Ioc a b, z n‖ ^ 2 ≤
      (Ioc (a + 1 - H) b).card * (2 * H * ∑ j ∈ range H, ‖autocorr z a b j‖) := by
  set T := Ioc (a + 1 - H) b with hT
  set S := ∑ n ∈ Ioc a b, z n with hS
  
  have hshift : ∀ h < H, ∑ n ∈ T, z (n + h) = S := by
    intro h hh
    refine sum_bij_ne_zero (fun n _ _ => n + h) ?_ ?_ ?_ ?_
    · intro n _ hn
      by_contra hc
      exact hn (hz _ hc)
    · intro n₁ _ _ n₂ _ _ heq; omega
    · intro m hm hzm
      rw [mem_Ioc] at hm
      refine ⟨m - h, ?_, ?_, ?_⟩
      · rw [hT, mem_Ioc]; omega
      · rw [show m - h + h = m by omega]; exact hzm
      · omega
    · intro n _ _; rfl
  have hcorr : ∀ h₁ < H, ∀ h₂ ≤ h₁,
      ∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂)) = autocorr z a b (h₁ - h₂) := by
    intro h₁ hh₁ h₂ hh₂
    rw [autocorr]
    refine sum_bij_ne_zero (fun n _ _ => n + h₂) ?_ ?_ ?_ ?_
    · intro n _ hn
      by_contra hc
      exact hn (by rw [hz _ hc, map_zero, mul_zero])
    · intro n₁ _ _ n₂ _ _ heq; omega
    · intro m hm hzm
      rw [mem_Ioc] at hm
      refine ⟨m - h₂, ?_, ?_, ?_⟩
      · rw [hT, mem_Ioc]; omega
      · rw [show m - h₂ + h₁ = m + (h₁ - h₂) by omega, show m - h₂ + h₂ = m by omega]
        exact hzm
      · omega
    · intro n _ _
      rw [show n + h₁ = n + h₂ + (h₁ - h₂) by omega]
  
  set B : ℕ → ℂ := fun n => ∑ h ∈ range H, z (n + h) with hB
  have hHS : (H : ℂ) * S = ∑ n ∈ T, B n := by
    rw [hB, sum_comm, sum_congr rfl (fun h hh => hshift h (mem_range.1 hh))]
    simp
  
  have hBsq : ((∑ n ∈ T, ‖B n‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₁ ∈ range H, ∑ h₂ ∈ range H,
        ∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂)) := by
    rw [Complex.ofReal_sum]
    have : ∀ n, ((‖B n‖ ^ 2 : ℝ) : ℂ) = B n * (starRingEnd ℂ) (B n) := by
      intro n
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [sum_congr rfl (fun n _ => this n)]
    simp only [hB, map_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun h₁ _ => ?_
    rw [sum_comm]
  have hBle : (∑ n ∈ T, ‖B n‖ ^ 2 : ℝ) ≤
      ∑ h₁ ∈ range H, ∑ h₂ ∈ range H,
        ‖∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂))‖ := by
    have h0 : (0 : ℝ) ≤ ∑ n ∈ T, ‖B n‖ ^ 2 := by positivity
    calc (∑ n ∈ T, ‖B n‖ ^ 2 : ℝ) = ‖((∑ n ∈ T, ‖B n‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg h0]
      _ ≤ _ := by
          rw [hBsq]
          refine (norm_sum_le _ _).trans (sum_le_sum fun h₁ _ => norm_sum_le _ _)
  
  set g : ℕ → ℝ := fun j => ‖autocorr z a b j‖ with hg
  have hA : ∀ h₁ ∈ range H, ∀ h₂ ∈ range H,
      ‖∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂))‖ ≤
        (if h₂ ≤ h₁ then g (h₁ - h₂) else 0) + (if h₁ ≤ h₂ then g (h₂ - h₁) else 0) := by
    intro h₁ hh₁ h₂ hh₂
    rw [mem_range] at hh₁ hh₂
    have hg0 : ∀ j, 0 ≤ g j := fun j => norm_nonneg _
    rcases le_total h₂ h₁ with h | h
    · rw [hcorr h₁ hh₁ h₂ h, ite_cond_eq_true _ _ (eq_true h)]
      split_ifs <;> simp only [hg, add_zero] <;> linarith [hg0 (h₂ - h₁)]
    · have : ∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂)) =
          (starRingEnd ℂ) (∑ n ∈ T, z (n + h₂) * (starRingEnd ℂ) (z (n + h₁))) := by
        rw [map_sum]; simp [mul_comm]
      rw [this, Complex.norm_conj, hcorr h₂ hh₂ h₁ h, ite_cond_eq_true _ _ (eq_true h)]
      split_ifs <;> simp only [hg, zero_add] <;> linarith [hg0 (h₁ - h₂)]
  have hhalf : ∀ h₁ ∈ range H,
      ∑ h₂ ∈ range H, (if h₂ ≤ h₁ then g (h₁ - h₂) else 0) ≤ ∑ j ∈ range H, g j := by
    intro h₁ hh₁
    rw [mem_range] at hh₁
    rw [← sum_filter]
    have hf : (range H).filter (fun h₂ => h₂ ≤ h₁) = range (h₁ + 1) := by
      ext x; simp only [mem_filter, mem_range]; omega
    rw [hf]
    have := sum_range_reflect g (h₁ + 1)
    simp only [add_tsub_cancel_right] at this
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg (by intro x; simp only [mem_range]; omega)
      (fun _ _ _ => norm_nonneg _)
  have hAll : ∑ h₁ ∈ range H, ∑ h₂ ∈ range H,
      ‖∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂))‖ ≤
        2 * H * ∑ j ∈ range H, g j := by
    calc _ ≤ ∑ h₁ ∈ range H, ∑ h₂ ∈ range H,
          ((if h₂ ≤ h₁ then g (h₁ - h₂) else 0) + (if h₁ ≤ h₂ then g (h₂ - h₁) else 0)) :=
          sum_le_sum fun h₁ hh₁ => sum_le_sum fun h₂ hh₂ => hA h₁ hh₁ h₂ hh₂
      _ = ∑ h₁ ∈ range H, ∑ h₂ ∈ range H, (if h₂ ≤ h₁ then g (h₁ - h₂) else 0) +
          ∑ h₁ ∈ range H, ∑ h₂ ∈ range H, (if h₂ ≤ h₁ then g (h₁ - h₂) else 0) := by
          simp_rw [sum_add_distrib]
          congr 1
          exact sum_comm
      _ ≤ ∑ h₁ ∈ range H, ∑ j ∈ range H, g j + ∑ h₁ ∈ range H, ∑ j ∈ range H, g j := by
          exact add_le_add (sum_le_sum hhalf) (sum_le_sum hhalf)
      _ = 2 * H * ∑ j ∈ range H, g j := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
  
  have hCS : ‖∑ n ∈ T, B n‖ ^ 2 ≤ T.card * ∑ n ∈ T, ‖B n‖ ^ 2 := by
    calc ‖∑ n ∈ T, B n‖ ^ 2 ≤ (∑ n ∈ T, ‖B n‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ T.card * ∑ n ∈ T, ‖B n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  calc (H : ℝ) ^ 2 * ‖S‖ ^ 2 = ‖(H : ℂ) * S‖ ^ 2 := by
        rw [norm_mul, Complex.norm_natCast]; ring
    _ = ‖∑ n ∈ T, B n‖ ^ 2 := by rw [hHS]
    _ ≤ T.card * ∑ n ∈ T, ‖B n‖ ^ 2 := hCS
    _ ≤ T.card * (2 * H * ∑ j ∈ range H, g j) := by
        gcongr
        exact hBle.trans hAll

end OMA.Mo366757.ExpSum

end Formalization_ExpSum_WeylDifferencing

/- Formalization.ExpSum.VanDerCorput -/
section Formalization_ExpSum_VanDerCorput

namespace OMA.Mo366757.ExpSum

open Complex Finset

theorem norm_sum_Ioc_le_of_dyadic (g : ℕ → ℂ)
    (a b : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hblk : ∀ a' b', a ≤ a' → b' ≤ b → b' ≤ 2 * a' + 1 → ‖∑ n ∈ Ioc a' b', g n‖ ≤ B) :
    ‖∑ n ∈ Ioc a b, g n‖ ≤ ((Nat.log 2 b : ℝ) + 1) * B := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    by_cases hb : b ≤ 2 * a + 1
    · have := hblk a b le_rfl le_rfl hb
      have : (0 : ℝ) ≤ Nat.log 2 b * B := by positivity
      nlinarith
    · rw [not_le] at hb
      have hm : a ≤ b / 2 := by omega
      have hmb : b / 2 ≤ b := Nat.div_le_self _ _
      rw [← sum_Ioc_consecutive g hm hmb]
      have h1 := ih (b / 2) (by omega)
        (fun a' b' h1 h2 h3 => hblk a' b' h1 (h2.trans hmb) h3)
      have h2 := hblk (b / 2) b hm le_rfl (by omega)
      have hlog : Nat.log 2 (b / 2) + 1 = Nat.log 2 b := by
        rw [Nat.log_div_base]
        have : 0 < Nat.log 2 b := Nat.log_pos (by norm_num) (by omega)
        omega
      calc ‖∑ n ∈ Ioc a (b / 2), g n + ∑ n ∈ Ioc (b / 2) b, g n‖
          ≤ ‖∑ n ∈ Ioc a (b / 2), g n‖ + ‖∑ n ∈ Ioc (b / 2) b, g n‖ := norm_add_le _ _
        _ ≤ ((Nat.log 2 (b / 2) : ℝ) + 1) * B + B := add_le_add h1 h2
        _ = ((Nat.log 2 b : ℝ) + 1) * B := by
          rw [← hlog]; push_cast; ring

theorem natLog_two_add_one_le (b : ℕ) (X : ℝ) (hb : (b : ℝ) ≤ X) (hX : 1 ≤ X) :
    (Nat.log 2 b : ℝ) + 1 ≤ 2 * (1 + Real.log X) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · simp only [Nat.log_zero_right, CharP.cast_eq_zero, zero_add]
    have := Real.log_nonneg hX; linarith
  have hpow : ((2 : ℝ) ^ Nat.log 2 b) ≤ b := by exact_mod_cast Nat.pow_log_le_self 2 hb0.ne'
  have hlog : (Nat.log 2 b : ℝ) * Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (hpow.trans hb)
  have h2 := Real.log_two_gt_d9
  have : (Nat.log 2 b : ℝ) ≤ 2 * Real.log X := by
    have h0 : (0 : ℝ) ≤ Nat.log 2 b := by positivity
    nlinarith
  linarith

theorem hasDerivAt_sqrt_phase_sub (c γ j x : ℝ) (hx : 0 < x) (hj : 0 ≤ j) :
    HasDerivAt (fun y => (c * Real.sqrt y + γ * y) - (c * Real.sqrt (y + j) + γ * (y + j)))
      (c / 2 * (j / (Real.sqrt x * Real.sqrt (x + j) *
        (Real.sqrt x + Real.sqrt (x + j))))) x := by
  have hxj : 0 < x + j := by linarith
  have h1 := (Real.hasDerivAt_sqrt hx.ne').const_mul c
  have h2 := ((Real.hasDerivAt_sqrt hxj.ne').comp x ((hasDerivAt_id x).add_const j)).const_mul c
  have h3 := (hasDerivAt_id x).const_mul γ
  have h4 := ((hasDerivAt_id x).add_const j).const_mul γ
  convert (h1.add h3).sub (h2.add h4) using 1 <;> try rfl
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hs2 : 0 < Real.sqrt (x + j) := Real.sqrt_pos.2 hxj
  have e1 := Real.sq_sqrt hx.le
  have e2 := Real.sq_sqrt hxj.le
  have key : (Real.sqrt (x + j) - Real.sqrt x) * (Real.sqrt x + Real.sqrt (x + j)) = j := by
    linear_combination e2 - e1
  have hjd : (j : ℝ) / (Real.sqrt x * Real.sqrt (x + j) * (Real.sqrt x + Real.sqrt (x + j))) =
      (Real.sqrt (x + j) - Real.sqrt x) / (Real.sqrt x * Real.sqrt (x + j)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(Real.sqrt x * Real.sqrt (x + j))) * key
  rw [hjd]
  field_simp
  ring

noncomputable def sqrtPhaseCutoff (c γ : ℝ) (a b : ℕ) (n : ℕ) : ℂ :=
  if n ∈ Ioc a b then expPhase (c * Real.sqrt n + γ * n) else 0

theorem norm_sqrtPhaseCutoff_le (c γ : ℝ) (a b n : ℕ) : ‖sqrtPhaseCutoff c γ a b n‖ ≤ 1 := by
  unfold sqrtPhaseCutoff
  split_ifs <;> simp [norm_expPhase]

theorem card_Ioc_le_two_mul {M : ℝ} (hM : 1 ≤ M) {a b : ℕ} (hb : (b : ℝ) ≤ 2 * M) :
    ((Ioc a b).card : ℝ) ≤ 2 * M := by
  rw [Nat.card_Ioc]
  rcases le_total b a with h | h
  · rw [Nat.sub_eq_zero_of_le h]; simp; linarith
  · rw [Nat.cast_sub h]; linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]

theorem norm_autocorr_sqrtPhaseCutoff_le_card (c γ : ℝ) (a b j : ℕ) :
    ‖autocorr (sqrtPhaseCutoff c γ a b) a b j‖ ≤ (Ioc a b).card := by
  rw [autocorr_def]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ m ∈ Ioc a b, ‖sqrtPhaseCutoff c γ a b (m + j) *
      (starRingEnd ℂ) (sqrtPhaseCutoff c γ a b m)‖ ≤ 1 := by
    intro m _
    rw [norm_mul, Complex.norm_conj]
    have := norm_sqrtPhaseCutoff_le c γ a b (m + j)
    have := norm_sqrtPhaseCutoff_le c γ a b m
    nlinarith [norm_nonneg (sqrtPhaseCutoff c γ a b (m + j)),
      norm_nonneg (sqrtPhaseCutoff c γ a b m)]
  refine (sum_le_sum this).trans ?_
  simp

theorem norm_autocorr_sqrtPhaseCutoff_le (c γ M : ℝ) (hc : 0 < c) (hM : 1 ≤ M) (a b j : ℕ)
    (ha : M ≤ a + 1) (hb : (b : ℝ) ≤ 2 * M) (hj : 1 ≤ j)
    (hcj : c * j ≤ 2 * M * Real.sqrt M) :
    ‖autocorr (sqrtPhaseCutoff c γ a b) a b j‖ ≤ 2 + 12 * M * Real.sqrt M / (c * j) := by
  set φ : ℝ → ℝ := fun y => (c * Real.sqrt y + γ * y) - (c * Real.sqrt (y + j) + γ * (y + j))
    with hφ
  set φ' : ℝ → ℝ := fun x => c / 2 * (j / (Real.sqrt x * Real.sqrt (x + j) *
      (Real.sqrt x + Real.sqrt (x + j)))) with hφ'
  have hrw : autocorr (sqrtPhaseCutoff c γ a b) a b j =
      ∑ m ∈ Icc (a + 1) (b - j), expPhase (-(φ m)) := by
    rw [autocorr_def]
    rw [show Icc (a + 1) (b - j) = (Ioc a b).filter (fun m => m + j ≤ b) by
      ext m; simp only [mem_Icc, mem_filter, mem_Ioc]; omega, sum_filter]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_Ioc] at hm
    unfold sqrtPhaseCutoff
    rw [if_pos (mem_Ioc.2 hm)]
    by_cases h1 : m + j ≤ b
    · rw [if_pos h1, if_pos (show m + j ∈ Ioc a b by rw [mem_Ioc]; omega),
        ← expPhase_sub, hφ]
      congr 1
      push_cast; ring
    · rw [if_neg h1, if_neg (show m + j ∉ Ioc a b by rw [mem_Ioc]; omega),
        zero_mul]
  rw [hrw, norm_sum_expPhase_neg]
  have hs := Real.sqrt_nonneg M
  have hs1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM
  have hss : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith)
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set δ := c * j / (12 * M * Real.sqrt M) with hδ
  have hδpos : 0 < δ := by positivity
  have hpos : ∀ x ∈ Set.Icc ((a + 1 : ℕ) : ℝ) ((b - j : ℕ) : ℝ), 1 ≤ x := by
    intro x hx
    have := hx.1; push_cast at this
    have : (0 : ℝ) ≤ a := by positivity
    linarith
  have hrange : ∀ x ∈ Set.Icc ((a + 1 : ℕ) : ℝ) ((b - j : ℕ) : ℝ), M ≤ x ∧ x + j ≤ 2 * M := by
    intro x hx
    have h1 := hx.1; push_cast at h1
    have hjb : j ≤ b := by
      by_contra hcon
      have : b - j = 0 := by omega
      have h2 := hx.2
      rw [this] at h2
      have := hpos x hx
      push_cast at h2; linarith
    have h2 := hx.2
    rw [Nat.cast_sub hjb] at h2
    constructor <;> linarith
  
  have hden : ∀ x ∈ Set.Icc ((a + 1 : ℕ) : ℝ) ((b - j : ℕ) : ℝ),
      2 * M * Real.sqrt M ≤ Real.sqrt x * Real.sqrt (x + j) * (Real.sqrt x + Real.sqrt (x + j))
      ∧ Real.sqrt x * Real.sqrt (x + j) * (Real.sqrt x + Real.sqrt (x + j)) ≤
        6 * M * Real.sqrt M := by
    intro x hx
    obtain ⟨h1, h2⟩ := hrange x hx
    have hx1 : Real.sqrt M ≤ Real.sqrt x := Real.sqrt_le_sqrt h1
    have hx2 : Real.sqrt M ≤ Real.sqrt (x + j) := Real.sqrt_le_sqrt (by linarith)
    have hx3 : Real.sqrt x ≤ Real.sqrt (2 * M) := Real.sqrt_le_sqrt (by linarith)
    have hx4 : Real.sqrt (x + j) ≤ Real.sqrt (2 * M) := Real.sqrt_le_sqrt h2
    have h2M : Real.sqrt (2 * M) = Real.sqrt 2 * Real.sqrt M := Real.sqrt_mul (by norm_num) M
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsq2' : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsx := Real.sqrt_nonneg x
    have hsxj := Real.sqrt_nonneg (x + j)
    constructor
    · have : Real.sqrt M * Real.sqrt M ≤ Real.sqrt x * Real.sqrt (x + j) :=
        mul_le_mul hx1 hx2 hs hsx
      nlinarith
    · rw [h2M] at hx3 hx4
      have : Real.sqrt x * Real.sqrt (x + j) ≤ (Real.sqrt 2 * Real.sqrt M) ^ 2 := by
        rw [sq]; exact mul_le_mul hx3 hx4 hsxj (by positivity)
      have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have : (Real.sqrt 2 * Real.sqrt M) ^ 2 = 2 * M := by
        rw [mul_pow, sq, sq, h22, hss]
      have hsum : Real.sqrt x + Real.sqrt (x + j) ≤ 3 * Real.sqrt M := by nlinarith
      calc Real.sqrt x * Real.sqrt (x + j) * (Real.sqrt x + Real.sqrt (x + j))
          ≤ (2 * M) * (3 * Real.sqrt M) := by
            apply mul_le_mul (by linarith) hsum (by positivity) (by positivity)
        _ = 6 * M * Real.sqrt M := by ring
  have hbound := norm_sum_expPhase_le_of_deriv φ φ' (a + 1) (b - j) hδpos ?_ ?_ ?_
  · calc _ ≤ 2 + 1 / δ := hbound
      _ = 2 + 12 * M * Real.sqrt M / (c * j) := by rw [hδ]; field_simp
  · intro x hx
    exact hasDerivAt_sqrt_phase_sub c γ j x (by linarith [hpos x hx]) (by positivity)
  · intro x hx
    obtain ⟨hd1, hd2⟩ := hden x hx
    have hD : 0 < Real.sqrt x * Real.sqrt (x + j) * (Real.sqrt x + Real.sqrt (x + j)) := by
      linarith [show 0 < 2 * M * Real.sqrt M by positivity]
    constructor
    · rw [hδ, hφ']
      simp only
      rw [div_le_iff₀ (by positivity)]
      have : j / (Real.sqrt x * Real.sqrt (x + j) * (Real.sqrt x + Real.sqrt (x + j))) ≥
          j / (6 * M * Real.sqrt M) := by
        apply div_le_div_of_nonneg_left (by positivity) hD hd2
      have h' : c / 2 * (j / (6 * M * Real.sqrt M)) * (12 * M * Real.sqrt M) = c * j := by
        field_simp; ring
      rw [← h']
      gcongr
    · have hup : φ' x ≤ 1 / 2 := by
        rw [hφ']
        simp only
        have : j / (Real.sqrt x * Real.sqrt (x + j) * (Real.sqrt x + Real.sqrt (x + j))) ≤
            j / (2 * M * Real.sqrt M) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hd1
        have h' : c / 2 * (j / (2 * M * Real.sqrt M)) ≤ 1 / 2 := by
          rw [show c / 2 * (j / (2 * M * Real.sqrt M)) = (c * j) / (2 * M * Real.sqrt M) / 2 by
            field_simp]
          rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
          linarith
        calc _ ≤ c / 2 * (j / (2 * M * Real.sqrt M)) := by gcongr
          _ ≤ 1 / 2 := h'
      have hδle : δ ≤ 1 / 2 := by
        rw [hδ, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  · right
    intro x hx y hy hxy
    have hx0 := hpos x hx
    have hy0 := hpos y hy
    simp only [hφ']
    have hDx : 0 < Real.sqrt x * Real.sqrt (x + j) * (Real.sqrt x + Real.sqrt (x + j)) := by
      have : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
      have : 0 < Real.sqrt (x + j) := Real.sqrt_pos.2 (by linarith)
      positivity
    have h1 : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
    have h2 : Real.sqrt (x + j) ≤ Real.sqrt (y + j) := Real.sqrt_le_sqrt (by linarith)
    have hDle : Real.sqrt x * Real.sqrt (x + j) * (Real.sqrt x + Real.sqrt (x + j)) ≤
        Real.sqrt y * Real.sqrt (y + j) * (Real.sqrt y + Real.sqrt (y + j)) := by
      apply mul_le_mul (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (by linarith) (by positivity) (by positivity)
    gcongr

theorem norm_sq_sum_expPhase_sqrt_le_of_pos (c γ M : ℝ) (hc : 0 < c) (hM : 1 ≤ M) (a b : ℕ)
    (ha : M ≤ a + 1) (hb : (b : ℝ) ≤ 2 * M) :
    ‖∑ n ∈ Ioc a b, expPhase (c * Real.sqrt n + γ * n)‖ ^ 2 ≤
      100 * ((1 + Real.log M) * M + (1 + Real.log M) * (M * Real.sqrt M) / c +
        c * Real.sqrt M) := by
  set L := 1 + Real.log M with hLdef
  have hL : 1 ≤ L := by have := Real.log_nonneg hM; linarith
  set s := Real.sqrt M with hsdef
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hM
  have hss : s * s = M := Real.mul_self_sqrt (by linarith)
  set S := ∑ n ∈ Ioc a b, expPhase (c * Real.sqrt n + γ * n) with hSdef
  have hcard := card_Ioc_le_two_mul hM hb (a := a)
  have htriv : ‖S‖ ≤ 2 * M := (norm_sum_expPhase_le_card _ _).trans hcard
  have hR1 : 0 ≤ L * M := by positivity
  have hR2 : 0 ≤ L * (M * s) / c := by positivity
  have hR3 : 0 ≤ c * s := by positivity
  by_cases hbig : 2 * M * s < c
  · have h1 : ‖S‖ ^ 2 ≤ 4 * M ^ 2 := by nlinarith [norm_nonneg S]
    have h2 : 4 * M ^ 2 ≤ 2 * c * s := by nlinarith
    nlinarith
  rw [not_lt] at hbig
  set m := min M (2 * M * s / c) with hmdef
  have hm1 : 1 ≤ m := le_min hM (by rw [le_div_iff₀ hc]; nlinarith)
  set H := ⌊m⌋₊ with hHdef
  have hH1 : 1 ≤ H := Nat.le_floor (by exact_mod_cast hm1)
  have hHm : (H : ℝ) ≤ m := Nat.floor_le (by linarith)
  have hmH : m < H + 1 := Nat.lt_floor_add_one m
  have hH1r : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hHM : (H : ℝ) ≤ M := hHm.trans (min_le_left _ _)
  have hHc : c * H ≤ 2 * M * s := by
    have := hHm.trans (min_le_right _ _)
    rw [le_div_iff₀ hc] at this; linarith
  have hHa : H ≤ a + 1 := by
    have : (H : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hz : ∀ n, n ∉ Ioc a b → sqrtPhaseCutoff c γ a b n = 0 := fun n hn => by
    unfold sqrtPhaseCutoff; exact if_neg hn
  have hSz : S = ∑ n ∈ Ioc a b, sqrtPhaseCutoff c γ a b n := by
    refine sum_congr rfl fun n hn => ?_
    unfold sqrtPhaseCutoff; exact (if_pos hn).symm
  have hW := sq_mul_norm_sq_sum_le (sqrtPhaseCutoff c γ a b) a b H hHa hz
  rw [← hSz] at hW
  have hT : ((Ioc (a + 1 - H) b).card : ℝ) ≤ 2 * M := by
    rw [Nat.card_Ioc]
    rcases le_total b (a + 1 - H) with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp; linarith
    · rw [Nat.cast_sub h, Nat.cast_sub hHa]; push_cast; linarith
  have hsumD : ∑ j ∈ range H, ‖autocorr (sqrtPhaseCutoff c γ a b) a b j‖ ≤
      4 * M + 12 * L * (M * s) / c := by
    obtain ⟨H', hH'⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
    rw [hH', sum_range_succ']
    have hD0 : ‖autocorr (sqrtPhaseCutoff c γ a b) a b 0‖ ≤ 2 * M :=
      (norm_autocorr_sqrtPhaseCutoff_le_card c γ a b 0).trans hcard
    have hDj : ∀ i ∈ range H', ‖autocorr (sqrtPhaseCutoff c γ a b) a b (i + 1)‖ ≤
        2 + 12 * M * s / c * (1 / ((i : ℝ) + 1)) := by
      intro i hi
      rw [mem_range] at hi
      have hcj : c * ((i + 1 : ℕ) : ℝ) ≤ 2 * M * s := by
        have : ((i + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast (by omega : i + 1 ≤ H)
        nlinarith
      have := norm_autocorr_sqrtPhaseCutoff_le c γ M hc hM a b (i + 1) ha hb (by omega) hcj
      rw [← hsdef] at this
      refine this.trans (le_of_eq ?_)
      push_cast; field_simp
    have hharm : ∑ i ∈ range H', (1 / ((i : ℝ) + 1)) ≤ L := by
      have h := harmonic_le_one_add_log H'
      have hcast : ((harmonic H' : ℚ) : ℝ) = ∑ i ∈ range H', (1 / ((i : ℝ) + 1)) := by
        simp [harmonic]
      have hlog : Real.log H' ≤ Real.log M := by
        rcases Nat.eq_zero_or_pos H' with h0 | h0
        · rw [h0]; simp only [CharP.cast_eq_zero, Real.log_zero]; exact Real.log_nonneg hM
        · exact Real.log_le_log (by exact_mod_cast h0) (by
            have : (H' : ℝ) ≤ H := by rw [hH']; push_cast; linarith
            linarith)
      rw [← hcast]; linarith
    have hH'M : (H' : ℝ) ≤ M := by
      have : (H' : ℝ) + 1 = H := by rw [hH']; push_cast; ring
      linarith
    calc ∑ i ∈ range H', ‖autocorr (sqrtPhaseCutoff c γ a b) a b (i + 1)‖ +
          ‖autocorr (sqrtPhaseCutoff c γ a b) a b 0‖
        ≤ ∑ i ∈ range H', (2 + 12 * M * s / c * (1 / ((i : ℝ) + 1))) + 2 * M :=
          add_le_add (sum_le_sum hDj) hD0
      _ = 2 * H' + 12 * M * s / c * ∑ i ∈ range H', (1 / ((i : ℝ) + 1)) + 2 * M := by
          rw [sum_add_distrib, sum_const, card_range, ← mul_sum]; simp only [nsmul_eq_mul]
          ring
      _ ≤ 2 * M + 12 * M * s / c * L + 2 * M := by gcongr
      _ = 4 * M + 12 * L * (M * s) / c := by ring
  
  set Y := 4 * M + 12 * L * (M * s) / c with hY
  have hY0 : 0 ≤ Y := by positivity
  have hmain : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ 2 * M * (2 * H * Y) := by
    refine hW.trans ?_
    gcongr
  have hHpos : (0 : ℝ) < H := by linarith
  have hmain' : (H : ℝ) * ‖S‖ ^ 2 ≤ 4 * M * Y := by
    have : (H : ℝ) * ((H : ℝ) * ‖S‖ ^ 2) ≤ (H : ℝ) * (4 * M * Y) := by nlinarith
    exact le_of_mul_le_mul_left this hHpos
  have hmS : m * ‖S‖ ^ 2 ≤ 8 * M * Y := by
    have : m ≤ 2 * H := by linarith
    nlinarith [sq_nonneg ‖S‖]
  have hMpos : 0 < M := by linarith
  have e1 : 12 * L * (M * s) / c = 12 * (L * (M * s) / c) := by ring
  have hLM : M ≤ L * M := by nlinarith
  rcases min_cases M (2 * M * s / c) with ⟨hm, _⟩ | ⟨hm, _⟩
  · have hm' : m = M := hm
    rw [hm'] at hmS
    have hX : ‖S‖ ^ 2 ≤ 8 * Y := by
      have : M * ‖S‖ ^ 2 ≤ M * (8 * Y) := by linarith
      exact le_of_mul_le_mul_left this hMpos
    rw [hY, e1] at hX
    linarith
  · have hm' : m = 2 * M * s / c := hm
    rw [hm'] at hmS
    have h1 : 2 * M * s / c * ‖S‖ ^ 2 * c = 2 * M * (s * ‖S‖ ^ 2) := by
      rw [show 2 * M * s / c * ‖S‖ ^ 2 * c = 2 * M * (s * ‖S‖ ^ 2) * (c / c) by ring,
        div_self hc.ne', mul_one]
    have h2 := mul_le_mul_of_nonneg_right hmS hc.le
    rw [h1] at h2
    have hcY : c * Y = 4 * M * c + 12 * L * (M * s) := by
      rw [hY, mul_add, show c * (12 * L * (M * s) / c) = 12 * L * (M * s) * (c / c) by ring,
        div_self hc.ne', mul_one]; ring
    have h3 : 8 * M * Y * c = 2 * M * (s * (16 * s * c + 48 * L * M)) := by
      calc 8 * M * Y * c = 8 * M * (c * Y) := by ring
        _ = 8 * M * (4 * M * c + 12 * L * (M * s)) := by rw [hcY]
        _ = 2 * M * (s * (16 * s * c + 48 * L * M)) := by
          rw [show 8 * M * (4 * M * c + 12 * L * (M * s)) =
            2 * M * (16 * M * c + 48 * L * M * s) by ring, ← hss]; ring
    rw [h3] at h2
    have h4 : s * ‖S‖ ^ 2 ≤ s * (16 * s * c + 48 * L * M) :=
      le_of_mul_le_mul_left h2 (by linarith)
    have hX' : ‖S‖ ^ 2 ≤ 16 * s * c + 48 * L * M := le_of_mul_le_mul_left h4 (by linarith)
    linarith

theorem norm_sq_sum_expPhase_sqrt_le (c γ M : ℝ) (hc : c ≠ 0) (hM : 1 ≤ M) (a b : ℕ)
    (ha : M ≤ a + 1) (hb : (b : ℝ) ≤ 2 * M) :
    ‖∑ n ∈ Ioc a b, expPhase (c * Real.sqrt n + γ * n)‖ ^ 2 ≤
      100 * ((1 + Real.log M) * M + (1 + Real.log M) * (M * Real.sqrt M) / |c| +
        |c| * Real.sqrt M) := by
  rcases hc.lt_or_gt with h | h
  · rw [abs_of_neg h]
    have := norm_sq_sum_expPhase_sqrt_le_of_pos (-c) (-γ) M (by linarith) hM a b ha hb
    rw [← norm_sum_expPhase_neg] at this
    convert this using 4
    ring_nf
  · rw [abs_of_pos h]
    exact norm_sq_sum_expPhase_sqrt_le_of_pos c γ M h hM a b ha hb

theorem rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf

theorem norm_sum_expPhase_sqrt_le (c γ X : ℝ) (hc : c ≠ 0) (hX : 1 ≤ X) (a b : ℕ)
    (hb : (b : ℝ) ≤ X) :
    ‖∑ n ∈ Ioc a b, expPhase (c * Real.sqrt n + γ * n)‖ ≤
      20 * (1 + Real.log X) ^ 2 * (X ^ (1 / 2 : ℝ) + X ^ (3 / 4 : ℝ) * |c| ^ (-1 / 2 : ℝ) +
        |c| ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) := by
  set L := 1 + Real.log X with hLdef
  have hL : 1 ≤ L := by have := Real.log_nonneg hX; linarith
  have hX0 : 0 ≤ X := by linarith
  have hc0 : 0 < |c| := abs_pos.2 hc
  set u := X ^ (1 / 2 : ℝ) with hu
  set v := X ^ (3 / 4 : ℝ) * |c| ^ (-1 / 2 : ℝ) with hv
  set w := |c| ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) with hw
  have hsX : Real.sqrt X = u := by rw [hu, Real.sqrt_eq_rpow]
  have hu1 : 1 ≤ u := by rw [← hsX]; exact Real.one_le_sqrt.2 hX
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hu2 : u ^ 2 = X := by rw [← hsX]; exact Real.sq_sqrt hX0
  have hv2 : v ^ 2 = X * Real.sqrt X / |c| := by
    rw [hv, mul_pow, rpow_sq_eq hX0, rpow_sq_eq hc0.le, Real.sqrt_eq_rpow,
      show (2 : ℝ) * (3 / 4) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
      Real.rpow_one, show (2 : ℝ) * (-1 / 2) = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hw2 : w ^ 2 = |c| * Real.sqrt X := by
    rw [hw, mul_pow, rpow_sq_eq hX0, rpow_sq_eq hc0.le, Real.sqrt_eq_rpow]
    norm_num
  set B := 10 * L * (u + v + w) with hB
  have hB1 : 1 ≤ B := by
    have : 1 ≤ L * u := by nlinarith
    nlinarith
  clear_value B
  clear_value u v w L
  have hblk : ∀ a' b', a ≤ a' → b' ≤ b → b' ≤ 2 * a' + 1 →
      ‖∑ n ∈ Ioc a' b', expPhase (c * Real.sqrt n + γ * n)‖ ≤ B := by
    intro a' b' _ hb' hb2
    by_cases hb1 : b' ≤ 1
    · refine (norm_sum_expPhase_le_card _ _).trans ?_
      have : (Ioc a' b').card ≤ 1 := by rw [Nat.card_Ioc]; omega
      have : ((Ioc a' b').card : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    rw [not_le] at hb1
    set M : ℝ := (b' : ℝ) / 2 with hM
    have hb'r : (2 : ℝ) ≤ b' := by exact_mod_cast hb1
    have hM1 : 1 ≤ M := by rw [hM]; linarith
    have hb2r : (b' : ℝ) ≤ 2 * a' + 1 := by exact_mod_cast hb2
    have ha' : M ≤ a' + 1 := by rw [hM]; linarith
    have hbM : (b' : ℝ) ≤ 2 * M := by rw [hM]; linarith
    have hb'X : (b' : ℝ) ≤ X := le_trans (by exact_mod_cast hb') hb
    have hMX : M ≤ X := by rw [hM]; linarith
    have hE := norm_sq_sum_expPhase_sqrt_le c γ M hc hM1 a' b' ha' hbM
    have hLM : 1 + Real.log M ≤ L := by
      have := Real.log_le_log (by linarith) hMX; linarith
    have hLM0 : 0 ≤ 1 + Real.log M := by have := Real.log_nonneg hM1; linarith
    have hsM : Real.sqrt M ≤ Real.sqrt X := Real.sqrt_le_sqrt hMX
    have hsM0 := Real.sqrt_nonneg M
    have hsX0 := Real.sqrt_nonneg X
    have h1 : (1 + Real.log M) * M ≤ L * X := mul_le_mul hLM hMX (by linarith) (by linarith)
    have h2 : (1 + Real.log M) * (M * Real.sqrt M) / |c| ≤ L * (X * Real.sqrt X) / |c| := by
      gcongr
    have h3 : |c| * Real.sqrt M ≤ L * (|c| * Real.sqrt X) := by
      have : |c| * Real.sqrt M ≤ |c| * Real.sqrt X := by gcongr
      nlinarith [mul_nonneg hc0.le hsX0]
    have hsq : ‖∑ n ∈ Ioc a' b', expPhase (c * Real.sqrt n + γ * n)‖ ^ 2 ≤ B ^ 2 := by
      refine hE.trans ?_
      have : 100 * (L * X + L * (X * Real.sqrt X) / |c| + L * (|c| * Real.sqrt X)) ≤ B ^ 2 := by
        have e : L * X + L * (X * Real.sqrt X) / |c| + L * (|c| * Real.sqrt X) =
            L * (u ^ 2 + v ^ 2 + w ^ 2) := by rw [hu2, hv2, hw2]; ring
        rw [hB, e]
        have hLL : L ≤ L ^ 2 := by nlinarith
        have hu0 : (0 : ℝ) ≤ u := by linarith
        have hQ : u ^ 2 + v ^ 2 + w ^ 2 ≤ (u + v + w) ^ 2 := by
          have : (u + v + w) ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 + 2 * (u * v + v * w + u * w) := by ring
          rw [this]
          have := mul_nonneg hu0 hv0
          have := mul_nonneg hv0 hw0
          have := mul_nonneg hu0 hw0
          linarith
        calc 100 * (L * (u ^ 2 + v ^ 2 + w ^ 2)) ≤ 100 * (L ^ 2 * (u + v + w) ^ 2) := by
              gcongr 100 * ?_
              exact mul_le_mul hLL hQ (by positivity) (by positivity)
          _ = (10 * L * (u + v + w)) ^ 2 := by ring
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 hsq
  have hB0 : 0 ≤ B := by linarith
  have hdy := norm_sum_Ioc_le_of_dyadic (fun n : ℕ => expPhase (c * Real.sqrt n + γ * n)) a b B
    hB0 hblk
  have hlog := natLog_two_add_one_le b X hb hX
  rw [← hLdef] at hlog
  calc _ ≤ ((Nat.log 2 b : ℝ) + 1) * B := hdy
    _ ≤ 2 * L * B := by gcongr
    _ = 20 * L ^ 2 * (u + v + w) := by rw [hB]; ring

end OMA.Mo366757.ExpSum

end Formalization_ExpSum_VanDerCorput

/- Formalization.ExpSum.Vaughan -/
section Formalization_ExpSum_Vaughan

namespace OMA.Mo366757.ExpSum

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def truncLE (f : ArithmeticFunction ℝ) (Y : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ Y then f n else 0, by simp⟩

theorem truncLE_apply (f : ArithmeticFunction ℝ) (Y : ℝ) (n : ℕ) :
    truncLE f Y n = if (n : ℝ) ≤ Y then f n else 0 := (rfl)

theorem abs_truncLE_le (f : ArithmeticFunction ℝ) (Y : ℝ) (n : ℕ) :
    |truncLE f Y n| ≤ |f n| := by
  rw [truncLE_apply]; split_ifs <;> simp

theorem truncLE_eq_zero (f : ArithmeticFunction ℝ) {Y : ℝ} {n : ℕ} (h : Y < n) :
    truncLE f Y n = 0 := by
  rw [truncLE_apply, if_neg (not_le.2 h)]

theorem truncLE_eq_self (f : ArithmeticFunction ℝ) {Y : ℝ} {n : ℕ} (h : (n : ℝ) ≤ Y) :
    truncLE f Y n = f n := by
  rw [truncLE_apply, if_pos h]

theorem arithmeticFunction_sub_apply (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f - g) n = f n - g n := (rfl)

theorem vaughan_identity (U V : ℝ) :
    (Λ : ArithmeticFunction ℝ) = truncLE Λ U + truncLE (μ : ArithmeticFunction ℝ) V * log -
      truncLE Λ U * truncLE (μ : ArithmeticFunction ℝ) V * (ζ : ArithmeticFunction ℝ) +
      (Λ - truncLE Λ U) * (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) V) *
        (ζ : ArithmeticFunction ℝ)) := by
  have h1 : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) = 1 :=
    coe_moebius_mul_coe_zeta
  have h2 : (Λ * (ζ : ArithmeticFunction ℝ)) = log := vonMangoldt_mul_zeta
  linear_combination (truncLE Λ U - Λ) * h1 + truncLE (μ : ArithmeticFunction ℝ) V * h2

theorem sum_Ioc_mul_weight (f g : ArithmeticFunction ℝ) (F : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * F n =
      ∑ d ∈ Ioc 0 N, (f d : ℂ) * ∑ m ∈ Ioc 0 (N / d), (g m : ℂ) * F (d * m) := by
  simp only [mul_apply]
  push_cast
  simp_rw [sum_mul]
  trans ∑ n ∈ Ioc 0 N, ∑ x ∈ (Ioc 0 N ×ˢ Ioc 0 N).filter (fun x => x.1 * x.2 = n),
      (f x.1 : ℂ) * g x.2 * F (x.1 * x.2)
  · refine sum_congr rfl fun n hn => ?_
    simp only [mem_Ioc] at hn
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.1.ne' hn.2]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.1 hx).2]
  · simp_rw [sum_filter]
    rw [sum_comm, sum_product]
    refine sum_congr rfl fun d hd => ?_
    rw [mul_sum]
    simp_rw [sum_ite_eq]
    rw [← sum_filter]
    refine sum_congr ?_ fun m _ => by ring
    ext m
    simp only [mem_filter, mem_Ioc] at hd ⊢
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, (Nat.le_div_iff_mul_le hd.1).2 (by linarith [h4, Nat.mul_comm d m])⟩
    · rintro ⟨h1, h2⟩
      have h4 : d * m ≤ N := by
        have := (Nat.le_div_iff_mul_le hd.1).1 h2; linarith [Nat.mul_comm d m]
      refine ⟨⟨h1, le_trans h2 (Nat.div_le_self _ _)⟩, Nat.mul_pos hd.1 h1, h4⟩

theorem abs_moebius_real_le_one (n : ℕ) : |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [intCoe_apply]
  exact_mod_cast abs_moebius_le_one

theorem abs_truncLE_vonMangoldt_mul_truncLE_moebius_le (U V : ℝ) (r : ℕ) :
    |(truncLE Λ U * truncLE (μ : ArithmeticFunction ℝ) V) r| ≤ Real.log r := by
  rw [mul_apply, ← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.sum_divisorsAntidiagonal (fun i j => |truncLE Λ U i * truncLE (μ : _) V j|)]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  have h1 := abs_truncLE_le Λ U i
  have h2 := (abs_truncLE_le (μ : ArithmeticFunction ℝ) V (r / i)).trans
    (abs_moebius_real_le_one _)
  rw [abs_of_nonneg vonMangoldt_nonneg] at h1
  calc |truncLE Λ U i| * |truncLE (μ : ArithmeticFunction ℝ) V (r / i)| ≤ Λ i * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) vonMangoldt_nonneg
    _ = Λ i := mul_one _

theorem truncLE_vonMangoldt_mul_truncLE_moebius_eq_zero {U V : ℝ} (hU : 0 ≤ U)
    {r : ℕ} (hr : U * V < r) :
    (truncLE Λ U * truncLE (μ : ArithmeticFunction ℝ) V) r = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  by_cases h1 : (x.1 : ℝ) ≤ U
  · by_cases h2 : (x.2 : ℝ) ≤ V
    · exfalso
      have : (r : ℝ) = x.1 * x.2 := by rw [← hx.1]; push_cast; ring
      have : (x.1 : ℝ) * x.2 ≤ U * V := mul_le_mul h1 h2 (by positivity) hU
      linarith
    · rw [truncLE_eq_zero _ (not_le.1 h2), mul_zero]
  · rw [truncLE_eq_zero _ (not_le.1 h1), zero_mul]

theorem moebius_sub_truncLE_mul_zeta_apply (V : ℝ) (m : ℕ) :
    (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) V) *
      (ζ : ArithmeticFunction ℝ)) m =
      ∑ i ∈ m.divisors,
        ((μ : ArithmeticFunction ℝ) i - truncLE (μ : ArithmeticFunction ℝ) V i) := by
  rw [coe_mul_zeta_apply]
  rfl

theorem abs_moebius_sub_truncLE_mul_zeta_le (V : ℝ) (m : ℕ) :
    |(((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) V) *
      (ζ : ArithmeticFunction ℝ)) m| ≤ (m.divisors.card : ℝ) := by
  rw [moebius_sub_truncLE_mul_zeta_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ m.divisors, |(μ : ArithmeticFunction ℝ) i -
      truncLE (μ : ArithmeticFunction ℝ) V i| ≤ 1 := by
    intro i _
    rw [truncLE_apply]
    split_ifs
    · simp
    · rw [sub_zero]; exact abs_moebius_real_le_one i
  refine (sum_le_sum this).trans ?_
  simp

theorem moebius_sub_truncLE_mul_zeta_eq_zero {V : ℝ} {m : ℕ} (hm : (m : ℝ) ≤ V) :
    (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) V) *
      (ζ : ArithmeticFunction ℝ)) m = 0 := by
  rw [moebius_sub_truncLE_mul_zeta_apply]
  refine sum_eq_zero fun i hi => ?_
  have hi' : i ≤ m := Nat.divisor_le hi
  have : (i : ℝ) ≤ V := le_trans (by exact_mod_cast hi') hm
  rw [truncLE_eq_self _ this, sub_self]

theorem sum_card_divisors_le (R : ℕ) :
    (∑ m ∈ Ioc 0 R, (m.divisors.card : ℝ)) ≤ R * (1 + Real.log R) := by
  have h := sum_Ioc_sigma0_eq_sum_div R
  simp only [sigma_zero_apply] at h
  have h' : (∑ m ∈ Ioc 0 R, (m.divisors.card : ℝ)) = ∑ n ∈ Ioc 0 R, ((R / n : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [h']
  calc ∑ n ∈ Ioc 0 R, ((R / n : ℕ) : ℝ) ≤ ∑ n ∈ Ioc 0 R, (R : ℝ) / n :=
        sum_le_sum fun n _ => Nat.cast_div_le
    _ = R * ∑ n ∈ Ioc 0 R, (1 : ℝ) / n := by rw [mul_sum]; simp [div_eq_mul_inv]
    _ ≤ R * (1 + Real.log R) := by
        gcongr
        have hh := harmonic_le_one_add_log R
        have : ((harmonic R : ℚ) : ℝ) = ∑ n ∈ Ioc 0 R, (1 : ℝ) / n := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          rw [show Icc 1 R = Ioc 0 R by ext; simp; omega]
          simp
        rw [← this]; exact hh

theorem card_divisors_le_two_mul_sqrt (m : ℕ) :
    (m.divisors.card : ℝ) ≤ 2 * Real.sqrt m := by
  classical
  set A := m.divisors.filter (fun d => d * d ≤ m) with hA
  set B := m.divisors.filter (fun d => ¬ d * d ≤ m) with hB
  have hsplit : m.divisors.card = A.card + B.card := (card_filter_add_card_filter_not _).symm
  have hAcard : A.card ≤ Nat.sqrt m := by
    calc A.card ≤ (Icc 1 (Nat.sqrt m)).card := by
          apply card_le_card
          intro d hd
          rw [hA, mem_filter, Nat.mem_divisors] at hd
          rw [mem_Icc]
          refine ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2), ?_⟩
          exact Nat.le_sqrt.2 hd.2
      _ = Nat.sqrt m := by simp
  have hBcard : B.card ≤ A.card := by
    apply card_le_card_of_injOn (fun d => m / d)
    · intro d hd
      rw [Finset.mem_coe, hB, mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mem_coe, hA, mem_filter, Nat.mem_divisors]
      obtain ⟨⟨⟨e, he⟩, hm0⟩, hdd⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at he; exact hm0 he)
      have hmd : m / d = e := by rw [he]; exact Nat.mul_div_cancel_left e hd0
      change (m / d ∣ m ∧ m ≠ 0) ∧ m / d * (m / d) ≤ m
      rw [hmd]
      refine ⟨⟨⟨d, by rw [he, Nat.mul_comm]⟩, hm0⟩, ?_⟩
      rw [not_le] at hdd
      have hed : e < d := by
        by_contra hc; rw [not_lt] at hc
        have : d * d ≤ d * e := Nat.mul_le_mul_left d hc
        rw [← he] at this; omega
      have : e * e ≤ d * e := Nat.mul_le_mul_right e hed.le
      rw [he]; linarith [Nat.mul_comm d e]
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_coe, hB, mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have heq' : m / d₁ = m / d₂ := heq
      rw [← Nat.div_div_self hd₁.1.1 hd₁.1.2, heq', Nat.div_div_self hd₂.1.1 hd₂.1.2]
  have hsq : (Nat.sqrt m : ℝ) ≤ Real.sqrt m := Real.nat_sqrt_le_real_sqrt
  have : (m.divisors.card : ℝ) ≤ 2 * Nat.sqrt m := by
    have : m.divisors.card ≤ 2 * Nat.sqrt m := by omega
    exact_mod_cast this
  linarith

end OMA.Mo366757.ExpSum

end Formalization_ExpSum_Vaughan

/- Formalization.ExpSum.TypeOne -/
section Formalization_ExpSum_TypeOne

namespace OMA.Mo366757.ExpSum

open Complex Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def sqrtPhase (α β : ℝ) (n : ℕ) : ℂ := expPhase (α * Real.sqrt n + β * n)

theorem sqrtPhase_def (α β : ℝ) (n : ℕ) :
    sqrtPhase α β n = expPhase (α * Real.sqrt n + β * n) := (rfl)

theorem sqrtPhase_mul (α β : ℝ) (d m : ℕ) :
    sqrtPhase α β (d * m) = expPhase ((α * Real.sqrt d) * Real.sqrt m + (β * d) * m) := by
  rw [sqrtPhase, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg d)]
  congr 1; ring

theorem norm_sqrtPhase (α β : ℝ) (n : ℕ) : ‖sqrtPhase α β n‖ = 1 := norm_expPhase _

noncomputable def phaseConst (α : ℝ) : ℝ := 1 + |α| ^ (1 / 2 : ℝ) + |α| ^ (-1 / 2 : ℝ)

theorem one_le_phaseConst (α : ℝ) : 1 ≤ phaseConst α := by
  unfold phaseConst
  have := Real.rpow_nonneg (abs_nonneg α) (1 / 2 : ℝ)
  have := Real.rpow_nonneg (abs_nonneg α) (-1 / 2 : ℝ)
  linarith

theorem rpow_half_le_phaseConst (α : ℝ) : |α| ^ (1 / 2 : ℝ) ≤ phaseConst α := by
  unfold phaseConst
  have := Real.rpow_nonneg (abs_nonneg α) (-1 / 2 : ℝ)
  linarith

theorem rpow_neg_half_le_phaseConst (α : ℝ) : |α| ^ (-1 / 2 : ℝ) ≤ phaseConst α := by
  unfold phaseConst
  have := Real.rpow_nonneg (abs_nonneg α) (1 / 2 : ℝ)
  linarith

theorem norm_sum_sqrtPhase_mul_le (α β : ℝ) (hα : α ≠ 0) (N d : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N)
    (a b : ℕ) (hb : b * d ≤ N) :
    ‖∑ m ∈ Ioc a b, sqrtPhase α β (d * m)‖ ≤
      20 * phaseConst α * (1 + Real.log N) ^ 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) +
        (N : ℝ) ^ (3 / 4 : ℝ) / d + (N : ℝ) ^ (1 / 4 : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdN' : (d : ℝ) ≤ N := by exact_mod_cast hdN
  have hN0 : (0 : ℝ) < N := by linarith
  have hc : α * Real.sqrt d ≠ 0 := mul_ne_zero hα (Real.sqrt_pos.2 hd0).ne'
  have hX : (1 : ℝ) ≤ N / d := by rw [le_div_iff₀ hd0]; linarith
  have hbX : (b : ℝ) ≤ N / d := by
    rw [le_div_iff₀ hd0]; exact_mod_cast hb
  have hE := norm_sum_expPhase_sqrt_le (α * Real.sqrt d) (β * d) (N / d) hc hX a b hbX
  simp_rw [sqrtPhase_mul]
  refine hE.trans ?_
  have hlog : 1 + Real.log (N / d) ≤ 1 + Real.log N := by
    have := Real.log_le_log (by positivity) (show (N : ℝ) / d ≤ N from
      div_le_self hN0.le (by exact_mod_cast hd))
    linarith
  have hlog0 : 0 ≤ 1 + Real.log (N / d) := by have := Real.log_nonneg hX; linarith
  have hpc := one_le_phaseConst α
  have hpc1 := rpow_half_le_phaseConst α
  have hpc2 := rpow_neg_half_le_phaseConst α
  have hα0 : 0 < |α| := abs_pos.2 hα
  
  have hsd : Real.sqrt d = (d : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have habs : |α * Real.sqrt d| = |α| * (d : ℝ) ^ (1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hsd]
  have hT1 : ((N : ℝ) / d) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) :=
    Real.div_rpow hN0.le hd0.le _
  have hT2 : ((N : ℝ) / d) ^ (3 / 4 : ℝ) * |α * Real.sqrt d| ^ (-1 / 2 : ℝ) =
      |α| ^ (-1 / 2 : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ) / d) := by
    rw [habs, Real.div_rpow hN0.le hd0.le, Real.mul_rpow hα0.le (by positivity),
      ← Real.rpow_mul hd0.le]
    have h1 : (d : ℝ) ^ (3 / 4 : ℝ) = d * (d : ℝ) ^ (1 / 2 * (-1 / 2) : ℝ) := by
      rw [show (3 / 4 : ℝ) = 1 + 1 / 2 * (-1 / 2) by norm_num, Real.rpow_add hd0, Real.rpow_one]
    rw [h1]
    have : (0 : ℝ) < (d : ℝ) ^ (1 / 2 * (-1 / 2) : ℝ) := by positivity
    field_simp
  have hT3 : |α * Real.sqrt d| ^ (1 / 2 : ℝ) * ((N : ℝ) / d) ^ (1 / 4 : ℝ) =
      |α| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [habs, Real.div_rpow hN0.le hd0.le, Real.mul_rpow hα0.le (by positivity),
      ← Real.rpow_mul hd0.le]
    have : (0 : ℝ) < (d : ℝ) ^ (1 / 4 : ℝ) := by positivity
    rw [show (1 / 2 * (1 / 2) : ℝ) = 1 / 4 by norm_num]
    field_simp
  rw [hT1, hT2, hT3]
  have hA : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hB : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) / d := by positivity
  have hC : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hsq : (1 + Real.log (N / d)) ^ 2 ≤ (1 + Real.log N) ^ 2 := by gcongr
  have hinner : (N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) +
      |α| ^ (-1 / 2 : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ) / d) + |α| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)
      ≤ phaseConst α * ((N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) +
        (N : ℝ) ^ (3 / 4 : ℝ) / d + (N : ℝ) ^ (1 / 4 : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hpc hA, mul_le_mul_of_nonneg_right hpc2 hB,
      mul_le_mul_of_nonneg_right hpc1 hC]
  calc 20 * (1 + Real.log (N / d)) ^ 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) +
        |α| ^ (-1 / 2 : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ) / d) +
          |α| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))
      ≤ 20 * (1 + Real.log N) ^ 2 * (phaseConst α * ((N : ℝ) ^ (1 / 2 : ℝ) /
          (d : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (3 / 4 : ℝ) / d + (N : ℝ) ^ (1 / 4 : ℝ))) := by
        gcongr
    _ = _ := by ring

theorem norm_sum_weight_mul_le (w : ℕ → ℝ) (G : ℕ → ℂ) (X : ℕ) (B : ℝ) (hw0 : 0 ≤ w 0)
    (hw : Monotone w) (hB : ∀ j ≤ X, ‖∑ m ∈ Ioc j X, G m‖ ≤ B) :
    ‖∑ m ∈ Ioc 0 X, (w m : ℂ) * G m‖ ≤ w X * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB X le_rfl)
  have hw' : ∀ m, w m = w 0 + ∑ j ∈ range m, (w (j + 1) - w j) := by
    intro m; rw [sum_range_sub]; ring
  have hid : ∑ m ∈ Ioc 0 X, (w m : ℂ) * G m = (w 0 : ℂ) * ∑ m ∈ Ioc 0 X, G m +
      ∑ j ∈ range X, ((w (j + 1) - w j : ℝ) : ℂ) * ∑ m ∈ Ioc j X, G m := by
    have : ∀ m, (w m : ℂ) * G m = (w 0 : ℂ) * G m +
        ∑ j ∈ range m, ((w (j + 1) - w j : ℝ) : ℂ) * G m := by
      intro m
      rw [hw' m, ← sum_mul, ← add_mul]
      push_cast; ring
    simp_rw [this, sum_add_distrib, ← mul_sum]
    congr 1
    rw [sum_comm' (t' := range X) (s' := fun j => Ioc j X)]
    · simp_rw [mul_sum]
    · intro m j
      simp only [mem_Ioc, mem_range]
      omega
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(w 0 : ℂ) * ∑ m ∈ Ioc 0 X, G m‖ ≤ w 0 * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_left (hB 0 (Nat.zero_le _)) hw0
  have h2 : ‖∑ j ∈ range X, ((w (j + 1) - w j : ℝ) : ℂ) * ∑ m ∈ Ioc j X, G m‖ ≤
      ∑ j ∈ range X, (w (j + 1) - w j) * B := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    have hd : 0 ≤ w (j + 1) - w j := sub_nonneg.2 (hw (Nat.le_succ j))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (hB j (by rw [mem_range] at hj; omega)) hd
  rw [← sum_mul, sum_range_sub] at h2
  linarith

theorem sum_Ioc_inv_sqrt_le (R : ℕ) :
    ∑ r ∈ Ioc 0 R, 1 / Real.sqrt r ≤ 2 * Real.sqrt R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le R)]
    have hs := Real.sqrt_nonneg (R : ℝ)
    have ht : 0 < Real.sqrt ((R + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hs2 : Real.sqrt (R : ℝ) ^ 2 = R := Real.sq_sqrt (by positivity)
    have ht2 : Real.sqrt ((R + 1 : ℕ) : ℝ) ^ 2 = R + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have key : 2 * Real.sqrt R + 1 / Real.sqrt ((R + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((R + 1 : ℕ) : ℝ) := by
      rw [← sub_nonneg]
      have : 2 * Real.sqrt ((R + 1 : ℕ) : ℝ) - (2 * Real.sqrt R +
          1 / Real.sqrt ((R + 1 : ℕ) : ℝ)) =
          (Real.sqrt ((R + 1 : ℕ) : ℝ) - Real.sqrt R) ^ 2 / Real.sqrt ((R + 1 : ℕ) : ℝ) := by
        field_simp
        linear_combination (-1 : ℝ) * hs2 + ht2
      rw [this]; positivity
    linarith

theorem sum_Ioc_ite_le (N : ℕ) {V C : ℝ} (hV : 0 ≤ V) (hC : 0 ≤ C) :
    ∑ d ∈ Ioc 0 N, (if (d : ℝ) ≤ V then C else 0) ≤ C * V := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  gcongr
  calc (((Ioc 0 N).filter fun d : ℕ => (d : ℝ) ≤ V).card : ℝ) ≤ ((Ioc 0 ⌊V⌋₊).card : ℝ) := by
        exact_mod_cast card_le_card (fun d hd => by
          rw [mem_filter, mem_Ioc] at hd
          rw [mem_Ioc]
          exact ⟨hd.1.1, Nat.le_floor hd.2⟩)
    _ ≤ V := by simp only [Nat.card_Ioc, tsub_zero]; exact Nat.floor_le hV

theorem norm_typeOne_log_le (α β : ℝ) (hα : α ≠ 0) (N : ℕ) (V : ℝ) (hV : 0 ≤ V) :
    ‖∑ d ∈ Ioc 0 N, ((truncLE (μ : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
        ∑ m ∈ Ioc 0 (N / d), ((log m : ℝ) : ℂ) * sqrtPhase α β (d * m)‖ ≤
      60 * phaseConst α * (1 + Real.log N) ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) * V := by
  set L := 1 + Real.log N with hL
  have hL1 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hpc := one_le_phaseConst α
  set C := 60 * phaseConst α * L ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ d ∈ Ioc 0 N, ‖((truncLE (μ : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
      ∑ m ∈ Ioc 0 (N / d), ((log m : ℝ) : ℂ) * sqrtPhase α β (d * m)‖ ≤
        if (d : ℝ) ≤ V then C else 0 := by
    intro d hd
    rw [mem_Ioc] at hd
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hdV
    · have hμ := (abs_truncLE_le (μ : ArithmeticFunction ℝ) V d).trans
        (abs_moebius_real_le_one d)
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans hd.1 hd.2)
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
      have htail : ∀ j ≤ N / d, ‖∑ m ∈ Ioc j (N / d), sqrtPhase α β (d * m)‖ ≤
          20 * phaseConst α * L ^ 2 * (3 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
        intro j _
        refine (norm_sum_sqrtPhase_mul_le α β hα N d hd.1 hd.2 j (N / d)
          (Nat.div_mul_le_self N d)).trans ?_
        have h1 : (N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
          calc (N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
                div_le_self (by positivity) (Real.one_le_rpow hd1 (by norm_num))
            _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        have h2 : (N : ℝ) ^ (3 / 4 : ℝ) / d ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
          div_le_self (by positivity) hd1
        have h3 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        gcongr
        linarith
      have hw0 : (0 : ℝ) ≤ Real.log ((0 : ℕ) : ℝ) := by simp
      have hmono : Monotone (fun m : ℕ => Real.log m) := by
        intro m n hmn
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp only [CharP.cast_eq_zero, Real.log_zero]
          exact Real.log_natCast_nonneg n
        · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hmn)
      have hA := norm_sum_weight_mul_le (fun m : ℕ => Real.log m)
        (fun m => sqrtPhase α β (d * m)) (N / d) _ hw0 hmono htail
      simp only [log_apply]
      have hlogd : Real.log ((N / d : ℕ) : ℝ) ≤ L := by
        have : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := by
          rcases Nat.eq_zero_or_pos (N / d) with h | h
          · rw [h]; simp only [CharP.cast_eq_zero, Real.log_zero]; exact hL1
          · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self N d)
        linarith
      have hlogd0 : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_natCast_nonneg _
      calc |truncLE (μ : ArithmeticFunction ℝ) V d| *
            ‖∑ m ∈ Ioc 0 (N / d), ((Real.log m : ℝ) : ℂ) * sqrtPhase α β (d * m)‖
          ≤ 1 * (Real.log ((N / d : ℕ) : ℝ) *
              (20 * phaseConst α * L ^ 2 * (3 * (N : ℝ) ^ (3 / 4 : ℝ)))) := by
            gcongr
        _ ≤ 1 * (L * (20 * phaseConst α * L ^ 2 * (3 * (N : ℝ) ^ (3 / 4 : ℝ)))) := by
            gcongr
        _ = C := by rw [hC]; ring
    · rw [truncLE_eq_zero _ (not_le.1 hdV), abs_zero, zero_mul]
  refine (sum_le_sum hterm).trans ?_
  exact sum_Ioc_ite_le N hV hC0

theorem norm_typeOne_le (α β : ℝ) (hα : α ≠ 0) (N : ℕ) (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ‖∑ r ∈ Ioc 0 N, (((truncLE Λ U * truncLE (μ : ArithmeticFunction ℝ) V) r : ℝ) : ℂ) *
        ∑ m ∈ Ioc 0 (N / r), (((ζ : ArithmeticFunction ℝ) m : ℝ) : ℂ) * sqrtPhase α β (r * m)‖ ≤
      20 * phaseConst α * (1 + Real.log N) ^ 3 * (2 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (U * V) +
        (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log N) + (N : ℝ) ^ (1 / 4 : ℝ) * (U * V)) := by
  set L := 1 + Real.log N with hL
  have hL1 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hpc := one_le_phaseConst α
  set D := 20 * phaseConst α * L ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  set f : ℕ → ℝ := fun r => L * (D * ((N : ℝ) ^ (1 / 2 : ℝ) * (1 / Real.sqrt r) +
    (N : ℝ) ^ (3 / 4 : ℝ) * (1 / (r : ℝ)) + (N : ℝ) ^ (1 / 4 : ℝ))) with hf
  have hf0 : ∀ r, 0 ≤ f r := fun r => by positivity
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ Ioc 0 N, ‖(((truncLE Λ U * truncLE (μ : ArithmeticFunction ℝ) V) r : ℝ) :
      ℂ) * ∑ m ∈ Ioc 0 (N / r), (((ζ : ArithmeticFunction ℝ) m : ℝ) : ℂ) *
        sqrtPhase α β (r * m)‖ ≤ if (r : ℝ) ≤ U * V then f r else 0 := by
    intro r hr
    rw [mem_Ioc] at hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hrUV
    · have hc := abs_truncLE_vonMangoldt_mul_truncLE_moebius_le U V r
      have hlogr : Real.log r ≤ L := by
        have := Real.log_le_log (by exact_mod_cast hr.1) (show (r : ℝ) ≤ N by exact_mod_cast hr.2)
        linarith
      have hζ : ∑ m ∈ Ioc 0 (N / r), (((ζ : ArithmeticFunction ℝ) m : ℝ) : ℂ) *
          sqrtPhase α β (r * m) = ∑ m ∈ Ioc 0 (N / r), sqrtPhase α β (r * m) := by
        refine sum_congr rfl fun m hm => ?_
        rw [mem_Ioc] at hm
        rw [natCoe_apply, zeta_apply, if_neg (by omega)]
        simp
      rw [hζ]
      have hin := norm_sum_sqrtPhase_mul_le α β hα N r hr.1 hr.2 0 (N / r)
        (Nat.div_mul_le_self N r)
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
      have hsr : (r : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt r := (Real.sqrt_eq_rpow _).symm
      rw [hsr] at hin
      have e : D * ((N : ℝ) ^ (1 / 2 : ℝ) * (1 / Real.sqrt r) +
          (N : ℝ) ^ (3 / 4 : ℝ) * (1 / (r : ℝ)) + (N : ℝ) ^ (1 / 4 : ℝ)) =
          20 * phaseConst α * L ^ 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / Real.sqrt r +
            (N : ℝ) ^ (3 / 4 : ℝ) / r + (N : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [hD]; ring
      rw [hf]
      simp only
      rw [e]
      exact mul_le_mul (hc.trans hlogr) hin (norm_nonneg _) (by positivity)
    · rw [truncLE_vonMangoldt_mul_truncLE_moebius_eq_zero hU (not_le.1 hrUV), abs_zero,
        zero_mul]
  refine (sum_le_sum hterm).trans ?_
  
  set R := min ⌊U * V⌋₊ N with hR
  have hUV : 0 ≤ U * V := mul_nonneg hU hV
  have hsub : ∑ r ∈ Ioc 0 N, (if (r : ℝ) ≤ U * V then f r else 0) ≤ ∑ r ∈ Ioc 0 R, f r := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro r hr
      rw [mem_filter, mem_Ioc] at hr
      rw [mem_Ioc]
      exact ⟨hr.1.1, le_min (Nat.le_floor hr.2) hr.1.2⟩
    · intro r _ _; exact hf0 r
  refine hsub.trans ?_
  have hRle : (R : ℝ) ≤ U * V :=
    le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le hUV)
  have hRN : R ≤ N := min_le_right _ _
  have hs1 := sum_Ioc_inv_sqrt_le R
  have hharm : ∑ r ∈ Ioc 0 R, (1 / (r : ℝ)) ≤ L := by
    have hh := harmonic_le_one_add_log R
    have : ((harmonic R : ℚ) : ℝ) = ∑ n ∈ Ioc 0 R, (1 : ℝ) / n := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rw [show Icc 1 R = Ioc 0 R by ext; simp; omega]
      simp
    rw [← this]
    have : Real.log R ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos R with h | h
      · rw [h]; simp only [CharP.cast_eq_zero, Real.log_zero]; exact hL1
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hRN)
    linarith
  have hsqrt : Real.sqrt R ≤ Real.sqrt (U * V) := Real.sqrt_le_sqrt hRle
  have hsum : ∑ r ∈ Ioc 0 R, f r = L * (D * ((N : ℝ) ^ (1 / 2 : ℝ) *
      ∑ r ∈ Ioc 0 R, 1 / Real.sqrt r + (N : ℝ) ^ (3 / 4 : ℝ) * ∑ r ∈ Ioc 0 R, (1 / (r : ℝ)) +
        (N : ℝ) ^ (1 / 4 : ℝ) * R)) := by
    rw [hf]
    rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
      Nat.card_Ioc, tsub_zero, nsmul_eq_mul]
    ring
  rw [hsum]
  have hN12 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hN34 : (0 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hN14 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hL0 : 0 ≤ L := by linarith
  calc L * (D * ((N : ℝ) ^ (1 / 2 : ℝ) * ∑ r ∈ Ioc 0 R, 1 / Real.sqrt r +
        (N : ℝ) ^ (3 / 4 : ℝ) * ∑ r ∈ Ioc 0 R, (1 / (r : ℝ)) + (N : ℝ) ^ (1 / 4 : ℝ) * R))
      ≤ L * (D * ((N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.sqrt (U * V)) +
        (N : ℝ) ^ (3 / 4 : ℝ) * L + (N : ℝ) ^ (1 / 4 : ℝ) * (U * V))) := by
        gcongr
        linarith
    _ = _ := by rw [hD]; ring

end OMA.Mo366757.ExpSum

end Formalization_ExpSum_TypeOne

/- Formalization.ExpSum.TypeTwo -/
section Formalization_ExpSum_TypeTwo

namespace OMA.Mo366757.ExpSum

open Complex Finset ArithmeticFunction

theorem norm_sq_bilinear_le (u v : ℕ → ℝ) (F : ℕ → ℂ) (N a b R : ℕ)
    (hR : ∀ k ∈ Ioc a b, N / k ≤ R) :
    ‖∑ k ∈ Ioc a b, (u k : ℂ) * ∑ m ∈ Ioc 0 (N / k), (v m : ℂ) * F (k * m)‖ ^ 2 ≤
      (∑ k ∈ Ioc a b, u k ^ 2) * ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, |v m₁| * |v m₂| *
        ‖∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
          F (k * m₁) * (starRingEnd ℂ) (F (k * m₂))‖ := by
  set B : ℕ → ℂ := fun k => ∑ m ∈ Ioc 0 (N / k), (v m : ℂ) * F (k * m) with hB
  have hB' : ∀ k ∈ Ioc a b, B k =
      ∑ m ∈ Ioc 0 R, if k * m ≤ N then (v m : ℂ) * F (k * m) else 0 := by
    intro k hk
    have hk' := mem_Ioc.1 hk
    have hk0 : 0 < k := by omega
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [mem_Ioc, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans (hR k hk)⟩, by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk0).1 h2⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, (Nat.le_div_iff_mul_le hk0).2 (by rw [mul_comm]; exact h3)⟩
  have hCS : ‖∑ k ∈ Ioc a b, (u k : ℂ) * B k‖ ^ 2 ≤
      (∑ k ∈ Ioc a b, u k ^ 2) * ∑ k ∈ Ioc a b, ‖B k‖ ^ 2 := by
    calc ‖∑ k ∈ Ioc a b, (u k : ℂ) * B k‖ ^ 2 ≤ (∑ k ∈ Ioc a b, |u k| * ‖B k‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
      _ ≤ (∑ k ∈ Ioc a b, |u k| ^ 2) * ∑ k ∈ Ioc a b, ‖B k‖ ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by simp only [sq_abs]
  have hexp : ((∑ k ∈ Ioc a b, ‖B k‖ ^ 2 : ℝ) : ℂ) =
      ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, (v m₁ : ℂ) * (v m₂ : ℂ) *
        ∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
          F (k * m₁) * (starRingEnd ℂ) (F (k * m₂)) := by
    rw [Complex.ofReal_sum]
    have h1 : ∀ k ∈ Ioc a b, ((‖B k‖ ^ 2 : ℝ) : ℂ) =
        ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, (if k * m₁ ≤ N then (v m₁ : ℂ) * F (k * m₁) else 0) *
          (starRingEnd ℂ) (if k * m₂ ≤ N then (v m₂ : ℂ) * F (k * m₂) else 0) := by
      intro k hk
      rw [show ((‖B k‖ ^ 2 : ℝ) : ℂ) = B k * (starRingEnd ℂ) (B k) by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq], hB' k hk,
        map_sum, sum_mul_sum]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m₂ _ => ?_
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases h1 : k * m₁ ≤ N <;> by_cases h2 : k * m₂ ≤ N <;>
      simp [h1, h2, map_mul, Complex.conj_ofReal]; ring
  have hBsum : ∑ k ∈ Ioc a b, ‖B k‖ ^ 2 ≤ ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, |v m₁| * |v m₂| *
      ‖∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
        F (k * m₁) * (starRingEnd ℂ) (F (k * m₂))‖ := by
    have h0 : (0 : ℝ) ≤ ∑ k ∈ Ioc a b, ‖B k‖ ^ 2 := by positivity
    calc (∑ k ∈ Ioc a b, ‖B k‖ ^ 2 : ℝ) = ‖((∑ k ∈ Ioc a b, ‖B k‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg h0]
      _ ≤ _ := by
          rw [hexp]
          refine (norm_sum_le _ _).trans (sum_le_sum fun m₁ _ => ?_)
          refine (norm_sum_le _ _).trans (sum_le_sum fun m₂ _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
  refine hCS.trans ?_
  gcongr

theorem sqrtPhase_mul_conj (α β : ℝ) (k m₁ m₂ : ℕ) :
    sqrtPhase α β (k * m₁) * (starRingEnd ℂ) (sqrtPhase α β (k * m₂)) =
      expPhase ((α * (Real.sqrt m₁ - Real.sqrt m₂)) * Real.sqrt k +
        (β * ((m₁ : ℝ) - m₂)) * k) := by
  rw [sqrtPhase_def, sqrtPhase_def, ← expPhase_sub]
  congr 1
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_mul (Nat.cast_nonneg k)]
  ring

theorem filter_Ioc_mul_le (a b N m₁ m₂ : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N) =
      Ioc a (min b (min (N / m₁) (N / m₂))) := by
  ext k
  simp only [mem_filter, mem_Ioc, le_min_iff]
  rw [Nat.le_div_iff_mul_le h₁, Nat.le_div_iff_mul_le h₂]
  tauto

theorem rpow_mul_rpow_le_of_mul_le {N X R : ℝ} (hX : 0 < X) (hR0 : 0 ≤ R)
    (hRX : R * X ≤ 2 * N) (p q : ℝ) (hp : 0 ≤ p) (hp3 : p ≤ 3) :
    X ^ q * R ^ p ≤ 8 * N ^ p * X ^ (q - p) := by
  have hN : 0 ≤ N := by nlinarith
  have hR : R ≤ 2 * N / X := by rw [le_div_iff₀ hX]; exact hRX
  have h1 : R ^ p ≤ (2 * N / X) ^ p := Real.rpow_le_rpow hR0 hR hp
  rw [Real.div_rpow (by linarith) hX.le, Real.mul_rpow (by norm_num) hN] at h1
  have h2 : (2 : ℝ) ^ p ≤ 8 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp3
      _ = 8 := by norm_num
  have hXq : 0 ≤ X ^ q := by positivity
  have hXp : 0 < X ^ p := by positivity
  calc X ^ q * R ^ p ≤ X ^ q * (2 ^ p * N ^ p / X ^ p) := by gcongr
    _ ≤ X ^ q * (8 * N ^ p / X ^ p) := by gcongr
    _ = 8 * N ^ p * X ^ (q - p) := by rw [Real.rpow_sub hX]; field_simp

theorem typeTwo_exponent_bound {N X R : ℝ} (hN : 1 ≤ N) (hXlo : N ^ (3 / 5 : ℝ) ≤ X)
    (hXhi : X ≤ 2 * N ^ (9 / 10 : ℝ)) (hR0 : 0 ≤ R) (hRX : R * X ≤ 2 * N) :
    X * (X * (2 * Real.sqrt R * R)) + X * R ^ 2 * (X ^ (1 / 2 : ℝ) +
      X ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ) + X ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) ≤
        100 * N ^ (39 / 20 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hXlo
  have hpos : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → X ^ e ≤ 2 * N ^ (9 / 10 * e) := by
    intro e he0 he1
    calc X ^ e ≤ (2 * N ^ (9 / 10 : ℝ)) ^ e := Real.rpow_le_rpow hX.le hXhi he0
      _ = 2 ^ e * N ^ (9 / 10 * e) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN0.le]
      _ ≤ 2 * N ^ (9 / 10 * e) := by
          gcongr
          calc (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
            _ = 2 := Real.rpow_one 2
  have hneg : ∀ e : ℝ, e ≤ 0 → X ^ e ≤ N ^ (3 / 5 * e) := by
    intro e he
    calc X ^ e ≤ (N ^ (3 / 5 : ℝ)) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) hXlo he
      _ = N ^ (3 / 5 * e) := by rw [← Real.rpow_mul hN0.le]
  have hmono : ∀ c : ℝ, c ≤ 39 / 20 → N ^ c ≤ N ^ (39 / 20 : ℝ) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hN hc
  have hT := rpow_mul_rpow_le_of_mul_le hX hR0 hRX
  
  have e1 : X * (X * (2 * Real.sqrt R * R)) = 2 * (X ^ (2 : ℝ) * R ^ (3 / 2 : ℝ)) := by
    rw [Real.rpow_two, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add' hR0 (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]; ring
  have e2 : X * R ^ 2 * X ^ (1 / 2 : ℝ) = X ^ (3 / 2 : ℝ) * R ^ (2 : ℝ) := by
    rw [Real.rpow_two, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hX,
      Real.rpow_one]; ring
  have e3 : X * R ^ 2 * (X ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) =
      X ^ (7 / 4 : ℝ) * R ^ (9 / 4 : ℝ) := by
    rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, Real.rpow_add hX, Real.rpow_one,
      show (9 / 4 : ℝ) = 2 + 1 / 4 by norm_num, Real.rpow_add' hR0 (by norm_num),
      Real.rpow_two]; ring
  have e4 : X * R ^ 2 * (X ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) =
      X ^ (5 / 4 : ℝ) * R ^ (9 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hX, Real.rpow_one,
      show (9 / 4 : ℝ) = 2 + 1 / 4 by norm_num, Real.rpow_add' hR0 (by norm_num),
      Real.rpow_two]; ring
  have t1 : X ^ (2 : ℝ) * R ^ (3 / 2 : ℝ) ≤ 16 * N ^ (39 / 20 : ℝ) := by
    refine (hT (3 / 2) 2 (by norm_num) (by norm_num)).trans ?_
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num]
    have := hpos (1 / 2) (by norm_num) (by norm_num)
    calc 8 * N ^ (3 / 2 : ℝ) * X ^ (1 / 2 : ℝ)
        ≤ 8 * N ^ (3 / 2 : ℝ) * (2 * N ^ (9 / 10 * (1 / 2) : ℝ)) := by
          gcongr
      _ = 16 * N ^ (39 / 20 : ℝ) := by
          rw [show 8 * N ^ (3 / 2 : ℝ) * (2 * N ^ (9 / 10 * (1 / 2) : ℝ)) =
            16 * (N ^ (3 / 2 : ℝ) * N ^ (9 / 10 * (1 / 2) : ℝ)) by ring, ← Real.rpow_add hN0]
          norm_num
  have tneg : ∀ p q : ℝ, 0 ≤ p → p ≤ 3 → q - p ≤ 0 → p + 3 / 5 * (q - p) ≤ 39 / 20 →
      X ^ q * R ^ p ≤ 8 * N ^ (39 / 20 : ℝ) := by
    intro p q hp hp3 hqp hsum
    refine (hT p q hp hp3).trans ?_
    calc 8 * N ^ p * X ^ (q - p) ≤ 8 * N ^ p * N ^ (3 / 5 * (q - p)) := by
          gcongr; exact hneg _ hqp
      _ = 8 * N ^ (p + 3 / 5 * (q - p)) := by rw [mul_assoc, ← Real.rpow_add hN0]
      _ ≤ 8 * N ^ (39 / 20 : ℝ) := by have := hmono _ hsum; linarith
  have t2 := tneg 2 (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := tneg (9 / 4) (7 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := tneg (9 / 4) (5 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [e1, mul_add, mul_add, e2, e3, e4]
  have hsum := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left t1 (by norm_num : (0 : ℝ) ≤ 2)) t2) t3) t4
  have hNp : 0 ≤ N ^ (39 / 20 : ℝ) := by positivity
  refine le_trans (le_of_eq ?_) (hsum.trans ?_)
  · ring
  · linarith

theorem sqrt_sub_sqrt_bounds {m₁ m₂ R : ℕ} (h1 : 1 ≤ m₁) (h1R : m₁ ≤ R) (h2R : m₂ ≤ R)
    (hne : m₁ ≠ m₂) :
    1 / (2 * Real.sqrt R) ≤ |Real.sqrt m₁ - Real.sqrt m₂| ∧
      |Real.sqrt m₁ - Real.sqrt m₂| ≤ Real.sqrt R := by
  have hs1 := Real.sqrt_nonneg (m₁ : ℝ)
  have hs2 := Real.sqrt_nonneg (m₂ : ℝ)
  have hs1R : Real.sqrt m₁ ≤ Real.sqrt R := Real.sqrt_le_sqrt (by exact_mod_cast h1R)
  have hs2R : Real.sqrt m₂ ≤ Real.sqrt R := Real.sqrt_le_sqrt (by exact_mod_cast h2R)
  have hs1p : 0 < Real.sqrt m₁ := Real.sqrt_pos.2 (by exact_mod_cast h1)
  have e1 := Real.sq_sqrt (Nat.cast_nonneg m₁ : (0 : ℝ) ≤ m₁)
  have e2 := Real.sq_sqrt (Nat.cast_nonneg m₂ : (0 : ℝ) ≤ m₂)
  constructor
  · have hdiff : (1 : ℝ) ≤ |(m₁ : ℝ) - m₂| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    have hprod : |Real.sqrt m₁ - Real.sqrt m₂| * (Real.sqrt m₁ + Real.sqrt m₂) =
        |(m₁ : ℝ) - m₂| := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt m₁ + Real.sqrt m₂), ← abs_mul]
      congr 1
      linear_combination e1 - e2
    have hpos : 0 < Real.sqrt m₁ + Real.sqrt m₂ := by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (Real.sqrt m₁ - Real.sqrt m₂)]
  · rw [abs_sub_le_iff]; constructor <;> linarith

theorem norm_typeTwo_inner_le (α β : ℝ) (hα : α ≠ 0) (N a b R m₁ m₂ : ℕ) (hb1 : 1 ≤ b)
    (hbN : b ≤ N) (h1 : 1 ≤ m₁) (h1R : m₁ ≤ R) (h2 : 1 ≤ m₂) (h2R : m₂ ≤ R) (hne : m₁ ≠ m₂) :
    ‖∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
        sqrtPhase α β (k * m₁) * (starRingEnd ℂ) (sqrtPhase α β (k * m₂))‖ ≤
      40 * phaseConst α * (1 + Real.log N) ^ 2 * ((b : ℝ) ^ (1 / 2 : ℝ) +
        (b : ℝ) ^ (3 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) +
          (b : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) := by
  rw [filter_Ioc_mul_le a b N m₁ m₂ h1 h2]
  simp_rw [sqrtPhase_mul_conj]
  obtain ⟨hlo, hhi⟩ := sqrt_sub_sqrt_bounds h1 h1R h2R hne
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast le_trans h1 h1R
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 (by linarith)
  have hd0 : 0 < |Real.sqrt m₁ - Real.sqrt m₂| := lt_of_lt_of_le (by positivity) hlo
  have hc : α * (Real.sqrt m₁ - Real.sqrt m₂) ≠ 0 :=
    mul_ne_zero hα (fun h => by rw [h, abs_zero] at hd0; exact lt_irrefl _ hd0)
  have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hE := norm_sum_expPhase_sqrt_le (α * (Real.sqrt m₁ - Real.sqrt m₂))
    (β * ((m₁ : ℝ) - m₂)) b hc hb1r a (min b (min (N / m₁) (N / m₂)))
    (by exact_mod_cast min_le_left _ _)
  refine hE.trans ?_
  have hα0 : 0 < |α| := abs_pos.2 hα
  have hpc := one_le_phaseConst α
  have hpc1 := rpow_half_le_phaseConst α
  have hpc2 := rpow_neg_half_le_phaseConst α
  have hR4 : (Real.sqrt R) ^ (1 / 2 : ℝ) = (R : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg R)]; norm_num
  have hcu : |α * (Real.sqrt m₁ - Real.sqrt m₂)| ^ (1 / 2 : ℝ) ≤
      phaseConst α * (R : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_mul, Real.mul_rpow hα0.le (abs_nonneg _), ← hR4]
    exact mul_le_mul hpc1 (Real.rpow_le_rpow (abs_nonneg _) hhi (by norm_num))
      (by positivity) (by positivity)
  have hcl : |α * (Real.sqrt m₁ - Real.sqrt m₂)| ^ (-1 / 2 : ℝ) ≤
      2 * phaseConst α * (R : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_mul, Real.mul_rpow hα0.le (abs_nonneg _)]
    have h1' : |Real.sqrt m₁ - Real.sqrt m₂| ^ (-1 / 2 : ℝ) ≤
        (1 / (2 * Real.sqrt R)) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
    have h2' : (1 / (2 * Real.sqrt R)) ^ (-1 / 2 : ℝ) ≤ 2 * (R : ℝ) ^ (1 / 4 : ℝ) := by
      rw [one_div, Real.inv_rpow (by positivity), show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
        Real.rpow_neg (by positivity), inv_inv, Real.mul_rpow (by norm_num) hsR.le, hR4]
      gcongr
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc |α| ^ (-1 / 2 : ℝ) * |Real.sqrt m₁ - Real.sqrt m₂| ^ (-1 / 2 : ℝ)
        ≤ phaseConst α * (2 * (R : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hpc2 (h1'.trans h2') (by positivity) (by positivity)
      _ = 2 * phaseConst α * (R : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hlog : (1 + Real.log b) ^ 2 ≤ (1 + Real.log N) ^ 2 := by
    have := Real.log_le_log (by linarith) (show (b : ℝ) ≤ N by exact_mod_cast hbN)
    have := Real.log_nonneg hb1r
    gcongr
  have hb12 : 0 ≤ (b : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hb34 : 0 ≤ (b : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hb14 : 0 ≤ (b : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hR14 : 0 ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hinner : (b : ℝ) ^ (1 / 2 : ℝ) + (b : ℝ) ^ (3 / 4 : ℝ) *
      |α * (Real.sqrt m₁ - Real.sqrt m₂)| ^ (-1 / 2 : ℝ) +
      |α * (Real.sqrt m₁ - Real.sqrt m₂)| ^ (1 / 2 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ) ≤
      2 * phaseConst α * ((b : ℝ) ^ (1 / 2 : ℝ) +
        (b : ℝ) ^ (3 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) +
          (b : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) := by
    have t1 := mul_le_mul_of_nonneg_left hcl hb34
    have t2 := mul_le_mul_of_nonneg_right hcu hb14
    have t3 : (b : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * phaseConst α * (b : ℝ) ^ (1 / 2 : ℝ) := by
      nlinarith
    have t4 : phaseConst α * (R : ℝ) ^ (1 / 4 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ) ≤
        2 * phaseConst α * ((b : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) := by
      have : 0 ≤ phaseConst α * (R : ℝ) ^ (1 / 4 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ) := by positivity
      nlinarith
    nlinarith
  calc 20 * (1 + Real.log b) ^ 2 * ((b : ℝ) ^ (1 / 2 : ℝ) + (b : ℝ) ^ (3 / 4 : ℝ) *
      |α * (Real.sqrt m₁ - Real.sqrt m₂)| ^ (-1 / 2 : ℝ) +
      |α * (Real.sqrt m₁ - Real.sqrt m₂)| ^ (1 / 2 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ))
      ≤ 20 * (1 + Real.log N) ^ 2 * (2 * phaseConst α * ((b : ℝ) ^ (1 / 2 : ℝ) +
        (b : ℝ) ^ (3 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) +
          (b : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ))) := by
        gcongr
    _ = _ := by ring

theorem norm_sq_typeTwo_block_le (α β : ℝ) (hα : α ≠ 0) (u v : ℕ → ℝ) (N a b : ℕ)
    (hu : ∀ k ∈ Ioc a b, |u k| ≤ 1 + Real.log N) (hv : ∀ m, |v m| ≤ (m.divisors.card : ℝ))
    (hN : 1 ≤ N) (hbN : b ≤ N) (hab : b ≤ 2 * a + 1)
    (hXlo : (N : ℝ) ^ (3 / 5 : ℝ) ≤ b) (hXhi : (b : ℝ) ≤ 2 * (N : ℝ) ^ (9 / 10 : ℝ)) :
    ‖∑ k ∈ Ioc a b, (u k : ℂ) * ∑ m ∈ Ioc 0 (N / k), (v m : ℂ) * sqrtPhase α β (k * m)‖ ^ 2 ≤
      4000 * phaseConst α * (1 + Real.log N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ) := by
  set L := 1 + Real.log N with hL
  have hL1 : 1 ≤ L := by have := Real.log_natCast_nonneg N; linarith
  have hpc := one_le_phaseConst α
  set R := N / (a + 1) with hRdef
  have hR : ∀ k ∈ Ioc a b, N / k ≤ R := fun k hk =>
    Nat.div_le_div_left (by rw [mem_Ioc] at hk; omega) (by omega)
  have hbil := norm_sq_bilinear_le u v (sqrtPhase α β) N a b R hR
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb1r : (1 : ℝ) ≤ b := le_trans (Real.one_le_rpow hN1 (by norm_num)) hXlo
  have hb1 : 1 ≤ b := by exact_mod_cast hb1r
  have hRN : R ≤ N := Nat.div_le_self _ _
  have hRX : (R : ℝ) * b ≤ 2 * N := by
    have h1 : R * (a + 1) ≤ N := Nat.div_mul_le_self N (a + 1)
    have h2 : (R : ℝ) * (a + 1) ≤ N := by exact_mod_cast h1
    have h3 : (b : ℝ) ≤ 2 * (a + 1) := by
      have : b ≤ 2 * (a + 1) := by omega
      exact_mod_cast this
    nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  
  have hcardab : ((Ioc a b).card : ℝ) ≤ b := by
    exact_mod_cast (show (Ioc a b).card ≤ b by rw [Nat.card_Ioc]; omega)
  have hu2 : ∑ k ∈ Ioc a b, u k ^ 2 ≤ b * L ^ 2 := by
    calc ∑ k ∈ Ioc a b, u k ^ 2 ≤ ∑ k ∈ Ioc a b, L ^ 2 := by
          refine sum_le_sum fun k hk => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hu k hk) 2
      _ = (Ioc a b).card * L ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ b * L ^ 2 := by gcongr
  
  set S3 := (b : ℝ) ^ (1 / 2 : ℝ) + (b : ℝ) ^ (3 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) +
    (b : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) with hS3
  have hS30 : 0 ≤ S3 := by positivity
  set Wmax := 40 * phaseConst α * L ^ 2 * S3 with hWmax
  have hWmax0 : 0 ≤ Wmax := by positivity
  have hW : ∀ m₁ ∈ Ioc 0 R, ∀ m₂ ∈ Ioc 0 R,
      ‖∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
        sqrtPhase α β (k * m₁) * (starRingEnd ℂ) (sqrtPhase α β (k * m₂))‖ ≤
        (if m₁ = m₂ then (b : ℝ) else 0) + Wmax := by
    intro m₁ hm₁ m₂ hm₂
    rw [mem_Ioc] at hm₁ hm₂
    by_cases h : m₁ = m₂
    · rw [if_pos h]
      refine le_trans ?_ (le_add_of_nonneg_right hWmax0)
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_conj, norm_sqrtPhase, mul_one, sum_const,
        nsmul_eq_mul]
      exact le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) hcardab
    · rw [if_neg h, zero_add]
      exact norm_typeTwo_inner_le α β hα N a b R m₁ m₂ hb1 hbN hm₁.1 hm₁.2 hm₂.1 hm₂.2 h
  
  have hlogR : 1 + Real.log R ≤ L := by
    have : Real.log R ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos R with h | h
      · rw [h]; simp only [CharP.cast_eq_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hRN)
    linarith
  have hτ := sum_card_divisors_le R
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hv1 : ∑ m ∈ Ioc 0 R, |v m| ≤ R * L := by
    calc ∑ m ∈ Ioc 0 R, |v m| ≤ ∑ m ∈ Ioc 0 R, (m.divisors.card : ℝ) :=
          sum_le_sum fun m _ => hv m
      _ ≤ R * (1 + Real.log R) := hτ
      _ ≤ R * L := by gcongr
  have hv2 : ∑ m ∈ Ioc 0 R, |v m| ^ 2 ≤ 2 * Real.sqrt R * (R * L) := by
    calc ∑ m ∈ Ioc 0 R, |v m| ^ 2 ≤ ∑ m ∈ Ioc 0 R, 2 * Real.sqrt R *
          (m.divisors.card : ℝ) := by
          refine sum_le_sum fun m hm => ?_
          rw [mem_Ioc] at hm
          have h1 := hv m
          have h2 : (m.divisors.card : ℝ) ≤ 2 * Real.sqrt R :=
            (card_divisors_le_two_mul_sqrt m).trans
              (by gcongr; exact_mod_cast hm.2)
          rw [sq]
          exact mul_le_mul (h1.trans h2) h1 (abs_nonneg _) (by positivity)
      _ = 2 * Real.sqrt R * ∑ m ∈ Ioc 0 R, (m.divisors.card : ℝ) := by rw [mul_sum]
      _ ≤ 2 * Real.sqrt R * (R * L) := by
          gcongr
          exact hτ.trans (by gcongr)
  have hdouble : ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, |v m₁| * |v m₂| *
      ‖∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
        sqrtPhase α β (k * m₁) * (starRingEnd ℂ) (sqrtPhase α β (k * m₂))‖ ≤
        (b : ℝ) * ∑ m ∈ Ioc 0 R, |v m| ^ 2 + Wmax * (∑ m ∈ Ioc 0 R, |v m|) ^ 2 := by
    calc _ ≤ ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, |v m₁| * |v m₂| *
          ((if m₁ = m₂ then (b : ℝ) else 0) + Wmax) := by
          refine sum_le_sum fun m₁ hm₁ => sum_le_sum fun m₂ hm₂ => ?_
          exact mul_le_mul_of_nonneg_left (hW m₁ hm₁ m₂ hm₂) (by positivity)
      _ = ∑ m₁ ∈ Ioc 0 R, ((b : ℝ) * |v m₁| ^ 2 + Wmax * (|v m₁| * ∑ m ∈ Ioc 0 R, |v m|)) := by
          refine sum_congr rfl fun m₁ hm₁ => ?_
          simp only [mul_add, sum_add_distrib, mul_ite, mul_zero]
          rw [sum_ite_eq, if_pos hm₁, mul_sum, mul_sum]
          congr 1
          · ring
          · refine sum_congr rfl fun m₂ _ => ?_; ring
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, sq]
  
  have hmain : ‖∑ k ∈ Ioc a b, (u k : ℂ) * ∑ m ∈ Ioc 0 (N / k), (v m : ℂ) *
      sqrtPhase α β (k * m)‖ ^ 2 ≤ (b * L ^ 2) *
        ((b : ℝ) * (2 * Real.sqrt R * (R * L)) + Wmax * (R * L) ^ 2) := by
    refine hbil.trans ?_
    have hsum0 : 0 ≤ ∑ m ∈ Ioc 0 R, |v m| := by positivity
    refine mul_le_mul hu2 (hdouble.trans ?_)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left hv2 (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hv1 2) hWmax0)
  refine hmain.trans ?_
  have hexp := typeTwo_exponent_bound hN1 hXlo hXhi hR0 hRX
  have hT1 : 0 ≤ (b : ℝ) * ((b : ℝ) * (2 * Real.sqrt R * R)) := by positivity
  have hT2 : 0 ≤ (b : ℝ) * (R : ℝ) ^ 2 * S3 := by positivity
  have hL3 : L ^ 3 ≤ 40 * phaseConst α * L ^ 6 := by
    have : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have : 0 ≤ L ^ 6 := by positivity
    nlinarith
  calc (b * L ^ 2) * ((b : ℝ) * (2 * Real.sqrt R * (R * L)) + Wmax * (R * L) ^ 2)
      = L ^ 3 * ((b : ℝ) * ((b : ℝ) * (2 * Real.sqrt R * R))) +
          40 * phaseConst α * L ^ 6 * ((b : ℝ) * (R : ℝ) ^ 2 * S3) := by
        rw [hWmax]; ring
    _ ≤ 40 * phaseConst α * L ^ 6 * ((b : ℝ) * ((b : ℝ) * (2 * Real.sqrt R * R))) +
          40 * phaseConst α * L ^ 6 * ((b : ℝ) * (R : ℝ) ^ 2 * S3) := by
        gcongr
    _ = 40 * phaseConst α * L ^ 6 * ((b : ℝ) * ((b : ℝ) * (2 * Real.sqrt R * R)) +
          (b : ℝ) * (R : ℝ) ^ 2 * S3) := by ring
    _ ≤ 40 * phaseConst α * L ^ 6 * (100 * (N : ℝ) ^ (39 / 20 : ℝ)) := by
        gcongr
    _ = _ := by ring

end OMA.Mo366757.ExpSum

end Formalization_ExpSum_TypeTwo

/- Formalization.ExpSum.PrimeSum -/
section Formalization_ExpSum_PrimeSum

namespace OMA.Mo366757.ExpSum

open Complex Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem norm_sum_vonMangoldt_sqrtPhase_le (α β : ℝ) (hα : α ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * sqrtPhase α β n‖ ≤
      300 * phaseConst α * (1 + Real.log N) ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by
  set L := 1 + Real.log N with hL
  have hlogN := Real.log_natCast_nonneg N
  have hL1 : 1 ≤ L := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hpc := one_le_phaseConst α
  set U : ℝ := (N : ℝ) ^ (3 / 5 : ℝ) with hU
  set V : ℝ := (N : ℝ) ^ (1 / 10 : ℝ) with hV
  have hU0 : 0 ≤ U := by positivity
  have hV0 : 0 < V := by positivity
  set F := sqrtPhase α β with hF
  have hpow : ∀ a b : ℝ, (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) := fun a b =>
    (Real.rpow_add hN0 a b).symm
  have hle : ∀ c : ℝ, c ≤ 39 / 40 → (N : ℝ) ^ c ≤ (N : ℝ) ^ (39 / 40 : ℝ) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hN1 hc
  have hNp : 0 ≤ (N : ℝ) ^ (39 / 40 : ℝ) := by positivity
  
  set Λ₁ := truncLE Λ U with hΛ₁
  set μ₁ := truncLE (μ : ArithmeticFunction ℝ) V with hμ₁
  set bco := ((μ : ArithmeticFunction ℝ) - μ₁) * (ζ : ArithmeticFunction ℝ) with hbco
  have hpt : ∀ n, (Λ n : ℂ) = (Λ₁ n : ℂ) + ((μ₁ * ArithmeticFunction.log) n : ℂ) -
      (((Λ₁ * μ₁) * (ζ : ArithmeticFunction ℝ)) n : ℂ) + (((Λ - Λ₁) * bco) n : ℂ) := by
    intro n
    have h := DFunLike.congr_fun (vaughan_identity U V) n
    rw [ArithmeticFunction.add_apply, arithmeticFunction_sub_apply,
      ArithmeticFunction.add_apply] at h
    rw [h]; push_cast; ring
  have hdec : ∑ n ∈ Ioc 0 N, (Λ n : ℂ) * F n =
      ∑ n ∈ Ioc 0 N, (Λ₁ n : ℂ) * F n + ∑ n ∈ Ioc 0 N, ((μ₁ * ArithmeticFunction.log) n : ℂ) * F n -
        ∑ n ∈ Ioc 0 N, (((Λ₁ * μ₁) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * F n +
          ∑ n ∈ Ioc 0 N, (((Λ - Λ₁) * bco) n : ℂ) * F n := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [hpt n]; ring
  rw [hdec, sum_Ioc_mul_weight μ₁ ArithmeticFunction.log,
    sum_Ioc_mul_weight (Λ₁ * μ₁) (ζ : ArithmeticFunction ℝ), sum_Ioc_mul_weight (Λ - Λ₁) bco]
  
  have hP0 : ‖∑ n ∈ Ioc 0 N, (Λ₁ n : ℂ) * F n‖ ≤ L * U := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Ioc 0 N, ‖(Λ₁ n : ℂ) * F n‖ ≤ if (n : ℝ) ≤ U then L else 0 := by
      intro n hn
      rw [mem_Ioc] at hn
      rw [norm_mul, hF, norm_sqrtPhase, mul_one, Complex.norm_real, Real.norm_eq_abs, hΛ₁,
        truncLE_apply]
      split_ifs
      · rw [abs_of_nonneg vonMangoldt_nonneg]
        have := Real.log_le_log (by exact_mod_cast hn.1) (show (n : ℝ) ≤ N by
          exact_mod_cast hn.2)
        linarith [vonMangoldt_le_log (n := n)]
      · simp
    refine (sum_le_sum this).trans ?_
    exact sum_Ioc_ite_le N hU0 (by linarith)
  
  have hP1 := norm_typeOne_log_le α β hα N V hV0.le
  have hP2 := norm_typeOne_le α β hα N U V hU0 hV0.le
  
  set B := 64 * phaseConst α * L ^ 3 * (N : ℝ) ^ (39 / 40 : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hblk : ∀ a' b', 0 ≤ a' → b' ≤ N → b' ≤ 2 * a' + 1 →
      ‖∑ k ∈ Ioc a' b', (((Λ - Λ₁) k : ℝ) : ℂ) *
        ∑ m ∈ Ioc 0 (N / k), ((bco m : ℝ) : ℂ) * F (k * m)‖ ≤ B := by
    intro a' b' _ hb'N hab
    by_cases h1 : (b' : ℝ) ≤ U
    · rw [sum_eq_zero]
      · simpa using hB0
      intro k hk
      rw [mem_Ioc] at hk
      have : (k : ℝ) ≤ U := le_trans (by exact_mod_cast hk.2) h1
      rw [arithmeticFunction_sub_apply, hΛ₁, truncLE_eq_self _ this, sub_self]
      simp
    by_cases h2 : (N : ℝ) < V * (a' + 1)
    · rw [sum_eq_zero]
      · simpa using hB0
      intro k hk
      rw [mem_Ioc] at hk
      rw [sum_eq_zero, mul_zero]
      intro m hm
      rw [mem_Ioc] at hm
      have hmk : m * k ≤ N := le_trans (Nat.mul_le_mul_right k hm.2) (Nat.div_mul_le_self N k)
      have hmk' : (m : ℝ) * (a' + 1) ≤ N := by
        have : m * (a' + 1) ≤ N := le_trans (Nat.mul_le_mul_left m (by omega)) hmk
        exact_mod_cast this
      have hmV : (m : ℝ) ≤ V := by
        by_contra hc
        rw [not_le] at hc
        have : V * (a' + 1) ≤ m * (a' + 1) := by
          apply mul_le_mul_of_nonneg_right hc.le; positivity
        linarith
      rw [hbco, moebius_sub_truncLE_mul_zeta_eq_zero hmV]
      simp
    rw [not_le] at h1
    rw [not_lt] at h2
    have hNV : (N : ℝ) / V = (N : ℝ) ^ (9 / 10 : ℝ) := by
      rw [div_eq_iff (by positivity), hV, ← Real.rpow_add hN0]; norm_num
    have hXhi : (b' : ℝ) ≤ 2 * (N : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← hNV]
      have : (b' : ℝ) ≤ 2 * a' + 1 := by exact_mod_cast hab
      have h3 : (a' : ℝ) + 1 ≤ N / V := by rw [le_div_iff₀ hV0]; linarith
      linarith
    have hu : ∀ k ∈ Ioc a' b', |(Λ - Λ₁) k| ≤ 1 + Real.log N := by
      intro k hk
      rw [mem_Ioc] at hk
      rw [arithmeticFunction_sub_apply, hΛ₁, truncLE_apply]
      have hΛk : Λ k ≤ Real.log N := vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0 < k by omega))
          (by exact_mod_cast hk.2.trans hb'N))
      split_ifs
      · simp; linarith
      · rw [sub_zero, abs_of_nonneg vonMangoldt_nonneg]; linarith
    have hv : ∀ m, |bco m| ≤ (m.divisors.card : ℝ) := fun m =>
      abs_moebius_sub_truncLE_mul_zeta_le V m
    have hsq := norm_sq_typeTwo_block_le α β hα (fun k => (Λ - Λ₁) k) (fun m => bco m) N a' b'
      hu hv hN hb'N hab h1.le hXhi
    have hB2 : 4000 * phaseConst α * (1 + Real.log N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ) ≤ B ^ 2 := by
      rw [hB, mul_pow, rpow_sq_eq (Nat.cast_nonneg N), show (2 : ℝ) * (39 / 40) = 39 / 20 by
        norm_num]
      have h0 : 0 ≤ (1 + Real.log N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ) := by positivity
      have : 4000 * phaseConst α ≤ (64 * phaseConst α) ^ 2 := by nlinarith
      calc 4000 * phaseConst α * (1 + Real.log N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ)
          = 4000 * phaseConst α * ((1 + Real.log N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ)) := by ring
        _ ≤ (64 * phaseConst α) ^ 2 * ((1 + Real.log N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ)) := by
            gcongr
        _ = _ := by rw [hL]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB0 two_ne_zero).1 (hsq.trans hB2)
  have hP3 := norm_sum_Ioc_le_of_dyadic (fun k => (((Λ - Λ₁) k : ℝ) : ℂ) *
      ∑ m ∈ Ioc 0 (N / k), ((bco m : ℝ) : ℂ) * F (k * m)) 0 N B hB0 hblk
  have hlog2 := natLog_two_add_one_le N N le_rfl hN1
  rw [← hL] at hlog2
  beta_reduce at hP3
  rw [← hμ₁, ← hF, ← hL] at hP1
  rw [← hμ₁, ← hΛ₁, ← hF, ← hL] at hP2
  have hL3 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have hP0' : L * U ≤ phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by
    have h1 : U ≤ (N : ℝ) ^ (39 / 40 : ℝ) := hle _ (by norm_num)
    have h2 : L ≤ L ^ 4 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    calc L * U ≤ L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := mul_le_mul h2 h1 hU0 (by positivity)
      _ ≤ phaseConst α * (L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hpc
      _ = _ := by ring
  have hP1' : 60 * phaseConst α * L ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) * V ≤
      60 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by
    have : (N : ℝ) ^ (3 / 4 : ℝ) * V ≤ (N : ℝ) ^ (39 / 40 : ℝ) := by
      rw [hV, hpow]; exact hle _ (by norm_num)
    calc 60 * phaseConst α * L ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) * V
        = 60 * phaseConst α * L ^ 3 * ((N : ℝ) ^ (3 / 4 : ℝ) * V) := by ring
      _ ≤ 60 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by gcongr
  have hUV : U * V = (N : ℝ) ^ (7 / 10 : ℝ) := by rw [hU, hV, hpow]; norm_num
  have hsUV : Real.sqrt (U * V) = (N : ℝ) ^ (7 / 20 : ℝ) := by
    rw [hUV, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; norm_num
  have hP2' : 20 * phaseConst α * L ^ 3 * (2 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (U * V) +
      (N : ℝ) ^ (3 / 4 : ℝ) * L + (N : ℝ) ^ (1 / 4 : ℝ) * (U * V)) ≤
      80 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by
    rw [hsUV, hUV]
    have h1 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (7 / 20 : ℝ) ≤ (N : ℝ) ^ (39 / 40 : ℝ) := by
      rw [hpow]; exact hle _ (by norm_num)
    have h2 : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (39 / 40 : ℝ) := hle _ (by norm_num)
    have h3 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (7 / 10 : ℝ) ≤ (N : ℝ) ^ (39 / 40 : ℝ) := by
      rw [hpow]; exact hle _ (by norm_num)
    have hin : 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (7 / 20 : ℝ) +
        (N : ℝ) ^ (3 / 4 : ℝ) * L + (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (7 / 10 : ℝ) ≤
        4 * L * (N : ℝ) ^ (39 / 40 : ℝ) := by
      have : (N : ℝ) ^ (3 / 4 : ℝ) * L ≤ (N : ℝ) ^ (39 / 40 : ℝ) * L :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      nlinarith
    calc 20 * phaseConst α * L ^ 3 * (2 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (7 / 20 : ℝ) +
        (N : ℝ) ^ (3 / 4 : ℝ) * L + (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (7 / 10 : ℝ))
        ≤ 20 * phaseConst α * L ^ 3 * (4 * L * (N : ℝ) ^ (39 / 40 : ℝ)) := by gcongr
      _ = 80 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by ring
  have hP3' : ((Nat.log 2 N : ℝ) + 1) * B ≤
      128 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by
    calc ((Nat.log 2 N : ℝ) + 1) * B ≤ 2 * L * B := by gcongr
      _ = 128 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by rw [hB]; ring
  have key : ∀ a b c d : ℂ, ‖a + b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    intro a b c d
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
  refine (key _ _ _ _).trans ?_
  have hfin : phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) ≥ 0 := by positivity
  linarith

end OMA.Mo366757.ExpSum

end Formalization_ExpSum_PrimeSum

/- Formalization.ExpSum.VonMangoldtSqrt -/
section Formalization_ExpSum_VonMangoldtSqrt

namespace OMA.Mo366757

open Filter Topology Complex ArithmeticFunction

theorem tendsto_vonMangoldt_expSum_sqrt (α : ℝ) (hα : α ≠ 0) (β : ℚ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
      (Λ n : ℂ) * cexp (2 * Real.pi * Complex.I *
        ((α * Real.sqrt n + (β : ℝ) * n : ℝ) : ℂ))) atTop (𝓝 0) := by
  set C := 300 * ExpSum.phaseConst α * 401 ^ 4 with hC
  have hpc := ExpSum.one_le_phaseConst α
  have hS : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (Λ n : ℂ) * cexp (2 * Real.pi * Complex.I *
      ((α * Real.sqrt n + (β : ℝ) * n : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Ioc 0 N, (Λ n : ℂ) * ExpSum.sqrtPhase α β n := by
    intro N
    rw [show Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega,
      Finset.sum_insert (by simp), ArithmeticFunction.map_zero]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ExpSum.sqrtPhase_def, ExpSum.expPhase_def]
  have hlim : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(3 / 200 : ℝ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 200)).comp
      tendsto_natCast_atTop_atTop).const_mul C
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [hS N, norm_mul, norm_inv, Complex.norm_natCast]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hmain := ExpSum.norm_sum_vonMangoldt_sqrtPhase_le α β hα N hN
  have hlog : 1 + Real.log N ≤ 401 * (N : ℝ) ^ (1 / 400 : ℝ) := by
    have h1 := Real.log_le_rpow_div hN0.le (by norm_num : (0 : ℝ) < 1 / 400)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 400 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have : (N : ℝ) ^ (1 / 400 : ℝ) / (1 / 400) = 400 * (N : ℝ) ^ (1 / 400 : ℝ) := by ring
    linarith
  have hlog4 : (1 + Real.log N) ^ 4 ≤ 401 ^ 4 * (N : ℝ) ^ (1 / 100 : ℝ) := by
    have h0 : 0 ≤ 1 + Real.log N := by linarith [Real.log_natCast_nonneg N]
    calc (1 + Real.log N) ^ 4 ≤ (401 * (N : ℝ) ^ (1 / 400 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ h0 hlog 4
      _ = 401 ^ 4 * (N : ℝ) ^ (1 / 100 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 400 : ℝ)) 4, ← Real.rpow_mul hN0.le]
          norm_num
  have hNinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Ioc 0 N, (Λ n : ℂ) * ExpSum.sqrtPhase α β n‖
      ≤ (N : ℝ)⁻¹ * (300 * ExpSum.phaseConst α * (1 + Real.log N) ^ 4 *
          (N : ℝ) ^ (39 / 40 : ℝ)) := by gcongr
    _ ≤ (N : ℝ)⁻¹ * (300 * ExpSum.phaseConst α * (401 ^ 4 * (N : ℝ) ^ (1 / 100 : ℝ)) *
          (N : ℝ) ^ (39 / 40 : ℝ)) := by gcongr
    _ = C * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (39 / 40 : ℝ)) := by
          rw [hNinv, hC]; ring
    _ = C * (N : ℝ) ^ (-(3 / 200 : ℝ)) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num

end OMA.Mo366757

end Formalization_ExpSum_VonMangoldtSqrt

/- Formalization.Analytic.SqrtPrimeEquidistribution -/
section Formalization_Analytic_SqrtPrimeEquidistribution

namespace OMA.Mo366757

def SqrtPrimeEquidistributed : Prop :=
  ∀ α : ℝ, α ≠ 0 → ∀ β : ℚ, IsEquidistributedModOne fun n =>
    α * Real.sqrt (Nat.nth Nat.Prime n) + (β : ℝ) * (Nat.nth Nat.Prime n : ℝ)

open Filter Topology Complex in
theorem sqrtPrimeEquidistributed : SqrtPrimeEquidistributed := by
  intro α hα β
  refine (weylCriterion _).2 fun h hh => ?_
  have hα' : (h : ℝ) * α ≠ 0 := mul_ne_zero (by exact_mod_cast hh) hα
  set f : ℕ → ℂ := fun m => cexp (2 * Real.pi * Complex.I *
    ((((h : ℝ) * α) * Real.sqrt m + (((h * β : ℚ) : ℝ)) * m : ℝ) : ℂ)) with hfdef
  have hf : ∀ m, ‖f m‖ ≤ 1 := fun m => by
    rw [hfdef, Complex.norm_exp]
    simp
  have hΛ := tendsto_vonMangoldt_expSum_sqrt ((h : ℝ) * α) hα' (h * β)
  refine (PrimeSums.tendsto_avg_nth_prime_of_vonMangoldt hf hΛ).congr fun K => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hfdef]
  push_cast
  ring

end OMA.Mo366757

end Formalization_Analytic_SqrtPrimeEquidistribution

section Mo366757Glue

open Filter Topology

/-- Equidistribution for half-open intervals `[a, b) ⊆ [0, 1]` implies it for closed intervals
`[c, d] ⊆ [0, 1]`, singletons included. -/
theorem OMA.Mo366757.ico_to_icc (s : ℕ → ℝ) (h : OMA.Mo366757.IsEquidistributedModOne s) :
    OMA.S_mo_366757.IsEquidistributedModOne s := by
  intro c d hcd hsub
  have hc : 0 ≤ c := (hsub ⟨le_refl c, hcd⟩).1
  have hd : d ≤ 1 := (hsub ⟨hcd, le_refl d⟩).2
  -- counts are monotone in the set
  have mono : ∀ (A B : Set ℝ) [DecidablePred fun m => Int.fract (s m) ∈ A]
      [DecidablePred fun m => Int.fract (s m) ∈ B],
      (∀ m, Int.fract (s m) ∈ A → Int.fract (s m) ∈ B) → ∀ N : ℕ,
      (((Finset.range N).filter fun m => Int.fract (s m) ∈ A).card : ℝ) / N ≤
        (((Finset.range N).filter fun m => Int.fract (s m) ∈ B).card : ℝ) / N := by
    intro A B _ _ hAB N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hAB x hx.2⟩
  rcases eq_or_lt_of_le hd with hd1 | hd1
  · -- `d = 1`: fractional parts are `< 1`, so `[c, 1]` and `[c, 1)` select the same indices
    subst hd1
    refine (h c 1 hc hcd le_rfl).congr fun N => ?_
    exact le_antisymm
      (mono (Set.Ico c 1) (Set.Icc c 1)
        (fun m (hm : Int.fract (s m) ∈ Set.Ico c 1) => ⟨hm.1, hm.2.le⟩) N)
      (mono (Set.Icc c 1) (Set.Ico c 1)
        (fun m (hm : Int.fract (s m) ∈ Set.Icc c 1) => ⟨hm.1, Int.fract_lt_one _⟩) N)
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [(tendsto_order.1 (h c d hc hcd hd)).1 a ha] with N hN
      exact lt_of_lt_of_le hN (mono _ _ (fun m hm => Set.Ico_subset_Icc_self hm) N)
    · intro b hb
      set ε : ℝ := min ((b - (d - c)) / 2) (1 - d) with hε
      have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
      have hε1 : ε ≤ 1 - d := min_le_right _ _
      have hε2 : ε ≤ (b - (d - c)) / 2 := min_le_left _ _
      have hlim := h c (d + ε) hc (by linarith) (by linarith)
      have hb' : d + ε - c < b := by linarith
      filter_upwards [(tendsto_order.1 hlim).2 b hb'] with N hN
      refine lt_of_le_of_lt (mono _ _ ?_ N) hN
      intro m hx
      exact ⟨hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩

end Mo366757Glue

theorem OMA.solution : type_of% @OMA.S_mo_366757.main := by
  have h := OMA.Mo366757.sqrtPrimeEquidistributed 1 one_ne_zero 0
  have hs : (fun n => (1 : ℝ) * Real.sqrt (Nat.nth Nat.Prime n) +
      (((0 : ℚ) : ℝ)) * (Nat.nth Nat.Prime n : ℝ)) = fun n => Real.sqrt (Nat.nth Nat.Prime n) := by
    funext n
    simp
  rw [hs] at h
  exact OMA.Mo366757.ico_to_icc _ h
