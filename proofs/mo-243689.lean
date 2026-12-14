import OMAStatements.S_mo_243689
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Proof for `mo-243689`: Weak `L^1` Completeness, Density, and Extension of `T`

Source: https://mathoverflow.net/questions/243689

We prove all parts of `OMA.S_mo_243689.main`:
1. Basic properties of `weakL1Norm` (a.e. invariance, vanishing iff a.e. zero, weighted
   quasi-triangle inequality, and sharp constant preservation under weak-`L^1` limits).
2. Completeness of `L^{1,∞}(ℝⁿ)` for `AEStronglyMeasurable` functions via a `4⁻ᵐ`-rapidly
   convergent subsequence, Borel-Cantelli, and countable subadditivity.
3. Density of `A = {f ∈ L^1(ℝⁿ) ∩ L^2(ℝⁿ) : HasCompactSupport f}` in `L^1(ℝⁿ)` (and simultaneous
   `L^1 ∩ L^2` approximation on `L^1(ℝⁿ) ∩ L^2(ℝⁿ)`) via ball-and-height truncation and dominated
   convergence.
4. Existence, sharp weak-`(1, 1)` bound, weak-`L^1` convergence for every `L^1`-approximating
   sequence in `A`, a.e. compatibility with `T` on `L^1(ℝⁿ) ∩ L^2(ℝⁿ)` via Chebyshev's inequality,
   and a.e. uniqueness of the extension `T_ext`.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace OMA.P_mo_243689

open OMA.S_mo_243689

/-! ### Section 1: Basic properties of `weakL1Norm` -/

private lemma weakL1Norm_congr_ae {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℂ} (h : g₁ =ᵐ[volume] g₂) :
    weakL1Norm g₁ = weakL1Norm g₂ := by
  refine iSup_congr fun t => congrArg ((t : ℝ≥0∞) * ·) (measure_congr ?_)
  filter_upwards [h] with x hx
  show ((t : ℝ) < ‖g₁ x‖) = ((t : ℝ) < ‖g₂ x‖)
  rw [hx]

private lemma weakL1Norm_zero (n : ℕ) :
    weakL1Norm (fun _ : Fin n → ℝ => (0 : ℂ)) = 0 := by
  unfold weakL1Norm
  refine iSup_eq_bot.mpr fun t => ?_
  have hset : {x : Fin n → ℝ | (t : ℝ) < ‖(0 : ℂ)‖} = ∅ := by
    ext x
    simp [not_lt.mpr t.2]
  simp [hset]

private lemma weakL1Norm_neg {n : ℕ} (g : (Fin n → ℝ) → ℂ) :
    weakL1Norm (fun x => -g x) = weakL1Norm g := by
  unfold weakL1Norm
  congr 1
  funext t
  congr 1
  congr 1
  ext x
  simp

private lemma weakL1Norm_sub_comm {n : ℕ} (g₁ g₂ : (Fin n → ℝ) → ℂ) :
    weakL1Norm (fun x => g₁ x - g₂ x) = weakL1Norm (fun x => g₂ x - g₁ x) := by
  have h : (fun x => g₁ x - g₂ x) = (fun x => -(g₂ x - g₁ x)) := by
    funext x; ring
  rw [h, weakL1Norm_neg]

private lemma mul_meas_gt_le_weakL1Norm {n : ℕ} (g : (Fin n → ℝ) → ℂ) (t : ℝ≥0) :
    (t : ℝ≥0∞) * volume {x : Fin n → ℝ | (t : ℝ) < ‖g x‖} ≤ weakL1Norm g :=
  le_iSup (fun s : ℝ≥0 => (s : ℝ≥0∞) * volume {x : Fin n → ℝ | (s : ℝ) < ‖g x‖}) t

private lemma weakL1Norm_eq_zero_iff {n : ℕ} (g : (Fin n → ℝ) → ℂ) :
    weakL1Norm g = 0 ↔ g =ᵐ[volume] (0 : (Fin n → ℝ) → ℂ) := by
  constructor
  · intro h0
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x : Fin n → ℝ | ¬g x = 0} ⊆
        ⋃ m : ℕ, {x : Fin n → ℝ | ((1 : ℝ≥0) / ((m : ℝ≥0) + 1) : ℝ) < ‖g x‖} := by
      intro x hx
      have hpos : 0 < ‖g x‖ := norm_pos_iff.mpr hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      simpa using hm
    refine measure_mono_null hsub (measure_iUnion_null fun m => ?_)
    let t : ℝ≥0 := 1 / ((m : ℝ≥0) + 1)
    have ht_pos : (0 : ℝ≥0∞) < (t : ℝ≥0∞) := by
      rw [ENNReal.coe_pos]
      positivity
    have hmul : (t : ℝ≥0∞) * volume {x : Fin n → ℝ | (t : ℝ) < ‖g x‖} = 0 :=
      le_antisymm (h0 ▸ mul_meas_gt_le_weakL1Norm g t) bot_le
    exact (mul_eq_zero.mp hmul).resolve_left ht_pos.ne'
  · intro hae
    rw [weakL1Norm_congr_ae hae]
    exact weakL1Norm_zero n

private lemma weakL1Norm_add_le_weighted {n : ℕ} (g₁ g₂ : (Fin n → ℝ) → ℂ)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    weakL1Norm (fun x => g₁ x + g₂ x) ≤
      (a : ℝ≥0∞)⁻¹ * weakL1Norm g₁ + (b : ℝ≥0∞)⁻¹ * weakL1Norm g₂ := by
  refine iSup_le fun t => ?_
  have hsub : {x : Fin n → ℝ | (t : ℝ) < ‖g₁ x + g₂ x‖} ⊆
      {x : Fin n → ℝ | ((a * t : ℝ≥0) : ℝ) < ‖g₁ x‖} ∪
      {x : Fin n → ℝ | ((b * t : ℝ≥0) : ℝ) < ‖g₂ x‖} := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hnot
    have hsum : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    have hle : ‖g₁ x + g₂ x‖ ≤ (t : ℝ) := by
      calc ‖g₁ x + g₂ x‖ ≤ ‖g₁ x‖ + ‖g₂ x‖ := norm_add_le _ _
        _ ≤ (a : ℝ) * (t : ℝ) + (b : ℝ) * (t : ℝ) := add_le_add hnot.1 hnot.2
        _ = ((a : ℝ) + (b : ℝ)) * (t : ℝ) := by ring
        _ = (t : ℝ) := by rw [hsum, one_mul]
    exact not_lt.mpr hle hx
  have hmeas : volume {x : Fin n → ℝ | (t : ℝ) < ‖g₁ x + g₂ x‖} ≤
      volume {x : Fin n → ℝ | ((a * t : ℝ≥0) : ℝ) < ‖g₁ x‖} +
      volume {x : Fin n → ℝ | ((b * t : ℝ≥0) : ℝ) < ‖g₂ x‖} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha.ne'
  have hb0 : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hb.ne'
  have ha_top : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hb_top : (b : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  calc (t : ℝ≥0∞) * volume {x : Fin n → ℝ | (t : ℝ) < ‖g₁ x + g₂ x‖}
      ≤ (t : ℝ≥0∞) * (volume {x : Fin n → ℝ | ((a * t : ℝ≥0) : ℝ) < ‖g₁ x‖} +
          volume {x : Fin n → ℝ | ((b * t : ℝ≥0) : ℝ) < ‖g₂ x‖}) := by gcongr
    _ = (a : ℝ≥0∞)⁻¹ * (((a * t : ℝ≥0) : ℝ≥0∞) *
          volume {x : Fin n → ℝ | ((a * t : ℝ≥0) : ℝ) < ‖g₁ x‖}) +
        (b : ℝ≥0∞)⁻¹ * (((b * t : ℝ≥0) : ℝ≥0∞) *
          volume {x : Fin n → ℝ | ((b * t : ℝ≥0) : ℝ) < ‖g₂ x‖}) := by
        rw [mul_add, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_assoc, ← mul_assoc,
          ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel ha0 ha_top,
          ENNReal.inv_mul_cancel hb0 hb_top, one_mul]
    _ ≤ (a : ℝ≥0∞)⁻¹ * weakL1Norm g₁ + (b : ℝ≥0∞)⁻¹ * weakL1Norm g₂ := by
        gcongr
        · exact mul_meas_gt_le_weakL1Norm g₁ (a * t)
        · exact mul_meas_gt_le_weakL1Norm g₂ (b * t)

private lemma weakL1Norm_add_le_two {n : ℕ} (g₁ g₂ : (Fin n → ℝ) → ℂ) :
    weakL1Norm (fun x => g₁ x + g₂ x) ≤ 2 * (weakL1Norm g₁ + weakL1Norm g₂) := by
  have h := weakL1Norm_add_le_weighted g₁ g₂ (a := (2 : ℝ≥0)⁻¹) (b := (2 : ℝ≥0)⁻¹)
    (by positivity) (by positivity) (by norm_num)
  have hinv : (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)⁻¹ = 2 := by
    rw [ENNReal.coe_inv (by norm_num), inv_inv]
    norm_num
  rw [hinv, ← mul_add] at h
  exact h

private lemma weakL1Norm_sub_le_two {n : ℕ} (g₁ g₂ g₃ : (Fin n → ℝ) → ℂ) :
    weakL1Norm (fun x => g₁ x - g₃ x) ≤
      2 * (weakL1Norm (fun x => g₁ x - g₂ x) + weakL1Norm (fun x => g₂ x - g₃ x)) := by
  have heq : (fun x => g₁ x - g₃ x) =
      (fun x => (g₁ x - g₂ x) + (g₂ x - g₃ x)) := by
    funext x; ring
  rw [heq]
  exact weakL1Norm_add_le_two _ _

private lemma tendstoWeakL1_unique {n : ℕ} {g : ℕ → (Fin n → ℝ) → ℂ}
    {h₁ h₂ : (Fin n → ℝ) → ℂ} (h1 : TendstoWeakL1 g h₁) (h2 : TendstoWeakL1 g h₂) :
    h₁ =ᵐ[volume] h₂ := by
  have hzero : weakL1Norm (fun x => h₁ x - h₂ x) = 0 := by
    have hbound : ∀ j : ℕ, weakL1Norm (fun x => h₁ x - h₂ x) ≤
        2 * (weakL1Norm (fun x => g j x - h₁ x) + weakL1Norm (fun x => g j x - h₂ x)) := by
      intro j
      calc weakL1Norm (fun x => h₁ x - h₂ x)
          ≤ 2 * (weakL1Norm (fun x => h₁ x - g j x) + weakL1Norm (fun x => g j x - h₂ x)) :=
            weakL1Norm_sub_le_two h₁ (g j) h₂
        _ = 2 * (weakL1Norm (fun x => g j x - h₁ x) + weakL1Norm (fun x => g j x - h₂ x)) := by
            rw [weakL1Norm_sub_comm h₁ (g j)]
    have htend : Tendsto (fun j => 2 * (weakL1Norm (fun x => g j x - h₁ x) +
        weakL1Norm (fun x => g j x - h₂ x))) atTop (𝓝 0) := by
      have hsum : Tendsto (fun j => weakL1Norm (fun x => g j x - h₁ x) +
          weakL1Norm (fun x => g j x - h₂ x)) atTop (𝓝 (0 + 0)) := h1.add h2
      rw [add_zero] at hsum
      simpa using (ENNReal.Tendsto.const_mul hsum (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)))
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hbound)) bot_le
  have hsub := (weakL1Norm_eq_zero_iff _).mp hzero
  filter_upwards [hsub] with x hx
  exact sub_eq_zero.mp hx

private lemma weakL1Norm_le_of_tendstoWeakL1_of_le {n : ℕ} {g : ℕ → (Fin n → ℝ) → ℂ}
    {h : (Fin n → ℝ) → ℂ} {M : ℝ≥0∞}
    (hg : TendstoWeakL1 g h)
    (hbound : ∀ j : ℕ, weakL1Norm (g j) ≤ M) :
    weakL1Norm h ≤ M := by
  by_cases hM : M = ⊤
  · simp [hM]
  · suffices hε : ∀ ε : ℝ≥0, 0 < ε → ε < 1 → weakL1Norm h ≤ ((1 - ε : ℝ≥0) : ℝ≥0∞)⁻¹ * M by
      have htend : Tendsto (fun k : ℕ => ((1 - (1 / ((k : ℝ≥0) + 2)) : ℝ≥0) : ℝ≥0∞)⁻¹ * M)
          atTop (𝓝 M) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ≥0) / ((k : ℝ≥0) + 2)) atTop (𝓝 0) := by
          have hreal : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
            have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            refine hc.congr fun k => ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring
          exact NNReal.tendsto_coe.mp (by simpa using hreal)
        have h2 : Tendsto (fun k : ℕ => (1 : ℝ≥0) - 1 / ((k : ℝ≥0) + 2)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub h1
        have h3 : Tendsto (fun k : ℕ => ((1 - 1 / ((k : ℝ≥0) + 2) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 1) :=
          ENNReal.tendsto_coe.mpr h2
        have h4 : Tendsto (fun k : ℕ => ((1 - 1 / ((k : ℝ≥0) + 2) : ℝ≥0) : ℝ≥0∞)⁻¹) atTop (𝓝 1) := by
          simpa only [inv_one] using tendsto_inv_iff.mpr h3
        simpa using ENNReal.Tendsto.mul_const h4 (Or.inr hM)
      refine ge_of_tendsto htend (Eventually.of_forall fun k => ?_)
      have hk_pos : (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 2) := by positivity
      have hk_lt : (1 : ℝ≥0) / ((k : ℝ≥0) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (by linarith : (1 : ℝ) < (k : ℝ) + 2)
      exact hε _ hk_pos hk_lt
    intro ε hε0 hε1
    have ha_pos : 0 < (1 - ε : ℝ≥0) := tsub_pos_of_lt hε1
    have hab : (1 - ε : ℝ≥0) + ε = 1 := tsub_add_cancel_of_le hε1.le
    have hstep : ∀ j : ℕ, weakL1Norm h ≤
        ((1 - ε : ℝ≥0) : ℝ≥0∞)⁻¹ * M +
        (ε : ℝ≥0∞)⁻¹ * weakL1Norm (fun x => g j x - h x) := by
      intro j
      have hdecomp : h = fun x => g j x + (h x - g j x) := by funext x; ring
      conv_lhs => rw [hdecomp]
      calc weakL1Norm (fun x => g j x + (h x - g j x))
          ≤ ((1 - ε : ℝ≥0) : ℝ≥0∞)⁻¹ * weakL1Norm (g j) +
            (ε : ℝ≥0∞)⁻¹ * weakL1Norm (fun x => h x - g j x) :=
            weakL1Norm_add_le_weighted _ _ ha_pos hε0 hab
        _ ≤ ((1 - ε : ℝ≥0) : ℝ≥0∞)⁻¹ * M +
            (ε : ℝ≥0∞)⁻¹ * weakL1Norm (fun x => g j x - h x) := by
            rw [weakL1Norm_sub_comm]
            gcongr
            exact hbound j
    have h2 : Tendsto (fun j => (ε : ℝ≥0∞)⁻¹ * weakL1Norm (fun x => g j x - h x)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hg
        (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hε0.ne')))
    have hsum : Tendsto (fun j => ((1 - ε : ℝ≥0) : ℝ≥0∞)⁻¹ * M +
        (ε : ℝ≥0∞)⁻¹ * weakL1Norm (fun x => g j x - h x)) atTop
        (𝓝 (((1 - ε : ℝ≥0) : ℝ≥0∞)⁻¹ * M)) := by
      simpa using tendsto_const_nhds.add h2
    exact ge_of_tendsto hsum (Eventually.of_forall hstep)

/-! ### Section 2: Completeness of `L^{1,∞}(ℝⁿ)` -/

private lemma geom_half_sum_le_one (N : ℕ) :
    ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ (k + 1) ≤ 1 := by
  suffices h : ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ (k + 1) = 1 - ((2 : ℝ)⁻¹) ^ N by
    rw [h]
    have : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ N := by positivity
    linarith
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma weakL1_complete {n : ℕ} (g : ℕ → (Fin n → ℝ) → ℂ)
    (hg_meas : ∀ j, AEStronglyMeasurable (g j) volume)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      weakL1Norm (fun x => g j x - g k x) < ε) :
    ∃ h : (Fin n → ℝ) → ℂ,
      AEStronglyMeasurable h volume ∧
      TendstoWeakL1 g h ∧
      ∀ h' : (Fin n → ℝ) → ℂ, TendstoWeakL1 g h' → h' =ᵐ[volume] h := by
  have hexN : ∀ m : ℕ, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      weakL1Norm (fun x => g j x - g k x) < (4⁻¹ : ℝ≥0∞) ^ m := by
    intro m
    exact hcauchy ((4⁻¹ : ℝ≥0∞) ^ m) (ENNReal.pow_pos (by norm_num) m)
  choose N hN using hexN
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun m prev => max (prev + 1) (N (m + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ m)) (le_max_left _ _)
  have hφ_ge : ∀ m, N m ≤ φ m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hφ_step : ∀ m, weakL1Norm (fun x => g (φ (m + 1)) x - g (φ m) x) ≤ (4⁻¹ : ℝ≥0∞) ^ m := by
    intro m
    exact (hN m (φ (m + 1)) ((hφ_ge m).trans (hφ_strict (Nat.lt_succ_self m)).le)
      (φ m) (hφ_ge m)).le
  let E : ℕ → Set (Fin n → ℝ) := fun m =>
    {x | ((2⁻¹ : ℝ≥0) ^ m : ℝ) < ‖g (φ (m + 1)) x - g (φ m) x‖}
  have hE_meas : ∀ m, volume (E m) ≤ (2⁻¹ : ℝ≥0∞) ^ m := by
    intro m
    have hmul : (((2⁻¹ : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) * volume (E m) ≤ (4⁻¹ : ℝ≥0∞) ^ m :=
      (mul_meas_gt_le_weakL1Norm (fun x => g (φ (m + 1)) x - g (φ m) x) ((2⁻¹ : ℝ≥0) ^ m)).trans
        (hφ_step m)
    have h2m_ne0 : (((2⁻¹ : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero]; positivity
    have h2m_ne_top : (((2⁻¹ : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hcoef : (((2⁻¹ : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m = (4⁻¹ : ℝ≥0∞) ^ m := by
      rw [ENNReal.coe_pow, ← mul_pow]
      congr 1
      have h2inv : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by
        rw [ENNReal.coe_inv (by norm_num)]; norm_num
      rw [h2inv, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [← hcoef] at hmul
    exact (ENNReal.mul_le_mul_iff_right h2m_ne0 h2m_ne_top).mp hmul
  have htsum_ne_top : ∑' m : ℕ, volume (E m) ≠ ∞ := by
    have hle : ∑' m : ℕ, volume (E m) ≤ ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m :=
      ENNReal.tsum_le_tsum hE_meas
    rw [ENNReal.tsum_geometric_two] at hle
    exact ne_top_of_le_ne_top (by norm_num) hle
  have hbc : volume (limsup E atTop) = 0 :=
    measure_limsup_atTop_eq_zero htsum_ne_top
  let h : (Fin n → ℝ) → ℂ := fun x => limUnder atTop (fun m => g (φ m) x)
  have hconv_ae : ∀ᵐ x ∂volume, Tendsto (fun m => g (φ m) x) atTop (𝓝 (h x)) := by
    have hae_not_limsup : ∀ᵐ x ∂volume, x ∉ limsup E atTop := by
      rw [ae_iff]
      simpa using hbc
    filter_upwards [hae_not_limsup] with x hx
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      not_forall, not_exists] at hx
    obtain ⟨M, hM⟩ := hx
    have hc : CauchySeq (fun m => g (φ (M + m)) x) := by
      refine cauchySeq_of_le_geometric (1 / 2) ((1 / 2) ^ M) (by norm_num) fun m => ?_
      have hnotE : x ∉ E (M + m) := hM (M + m) (Nat.le_add_right M m)
      simp only [E, Set.mem_setOf_eq, not_lt, NNReal.coe_pow, NNReal.coe_inv,
        NNReal.coe_ofNat] at hnotE
      rw [dist_eq_norm, norm_sub_rev, ← add_assoc]
      simpa [one_div, pow_add] using hnotE
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    have hy' : Tendsto (fun m => g (φ m) x) atTop (𝓝 y) := by
      have hy_comm : Tendsto (fun m => g (φ (m + M)) x) atTop (𝓝 y) := by
        simpa only [add_comm] using hy
      exact (tendsto_add_atTop_iff_nat M).mp hy_comm
    exact tendsto_nhds_limUnder ⟨y, hy'⟩
  have hh_meas : AEStronglyMeasurable h volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => hg_meas (φ m)) hconv_ae
  have hsub_weak : ∀ m : ℕ, weakL1Norm (fun x => g (φ m) x - h x) ≤ 4 * (4⁻¹ : ℝ≥0∞) ^ m := by
    intro m
    refine iSup_le fun t => ?_
    by_cases ht0 : t = 0
    · simp [ht0]
    let F : ℕ → Set (Fin n → ℝ) := fun k =>
      {x | (((2⁻¹ : ℝ≥0) ^ (k + 1) * t : ℝ≥0) : ℝ) <
        ‖g (φ (m + k + 1)) x - g (φ (m + k)) x‖}
    have hnull_sub : {x : Fin n → ℝ | (t : ℝ) < ‖g (φ m) x - h x‖} ⊆
        (⋃ k : ℕ, F k) ∪ {x : Fin n → ℝ | ¬Tendsto (fun r => g (φ r) x) atTop (𝓝 (h x))} := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
        not_not] at hnot
      obtain ⟨hF, hlimx⟩ := hnot
      have hpartial : ∀ N : ℕ, ‖g (φ m) x - g (φ (m + N)) x‖ ≤ (t : ℝ) := by
        intro N
        have htele : ‖g (φ m) x - g (φ (m + N)) x‖ ≤
            ∑ k ∈ Finset.range N, ‖g (φ (m + k + 1)) x - g (φ (m + k)) x‖ := by
          induction N with
          | zero => simp
          | succ N ih =>
            calc ‖g (φ m) x - g (φ (m + (N + 1))) x‖
                = ‖(g (φ m) x - g (φ (m + N)) x) - (g (φ (m + N + 1)) x - g (φ (m + N)) x)‖ := by
                  congr 1; ring
              _ ≤ ‖g (φ m) x - g (φ (m + N)) x‖ + ‖g (φ (m + N + 1)) x - g (φ (m + N)) x‖ :=
                  norm_sub_le _ _
              _ ≤ (∑ k ∈ Finset.range N, ‖g (φ (m + k + 1)) x - g (φ (m + k)) x‖) +
                  ‖g (φ (m + N + 1)) x - g (φ (m + N)) x‖ := by gcongr
              _ = ∑ k ∈ Finset.range (N + 1), ‖g (φ (m + k + 1)) x - g (φ (m + k)) x‖ :=
                  (Finset.sum_range_succ _ N).symm
        calc ‖g (φ m) x - g (φ (m + N)) x‖
            ≤ ∑ k ∈ Finset.range N, ‖g (φ (m + k + 1)) x - g (φ (m + k)) x‖ := htele
          _ ≤ ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ (k + 1) * (t : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hk := hF k
              simp only [F, Set.mem_setOf_eq, not_lt, NNReal.coe_mul, NNReal.coe_pow,
                NNReal.coe_inv, NNReal.coe_ofNat] at hk
              exact hk
          _ = (∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ (k + 1)) * (t : ℝ) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (t : ℝ) := mul_le_mul_of_nonneg_right (geom_half_sum_le_one N) t.2
          _ = (t : ℝ) := one_mul _
      have hnorm_lim : Tendsto (fun N => ‖g (φ m) x - g (φ (m + N)) x‖) atTop
          (𝓝 ‖g (φ m) x - h x‖) := by
        have hshift : Tendsto (fun N => g (φ (m + N)) x) atTop (𝓝 (h x)) := by
          simpa only [add_comm] using (tendsto_add_atTop_iff_nat m).mpr hlimx
        exact (tendsto_const_nhds.sub hshift).norm
      have hle : ‖g (φ m) x - h x‖ ≤ (t : ℝ) :=
        le_of_tendsto hnorm_lim (Eventually.of_forall hpartial)
      exact not_lt.mpr hle hx
    have hnull0 : volume {x : Fin n → ℝ | ¬Tendsto (fun r => g (φ r) x) atTop (𝓝 (h x))} = 0 :=
      ae_iff.mp hconv_ae
    have hmeas_le : volume {x : Fin n → ℝ | (t : ℝ) < ‖g (φ m) x - h x‖} ≤
        ∑' k : ℕ, volume (F k) := by
      calc volume {x : Fin n → ℝ | (t : ℝ) < ‖g (φ m) x - h x‖}
          ≤ volume (⋃ k : ℕ, F k) +
            volume {x : Fin n → ℝ | ¬Tendsto (fun r => g (φ r) x) atTop (𝓝 (h x))} :=
            (measure_mono hnull_sub).trans (measure_union_le _ _)
        _ = volume (⋃ k : ℕ, F k) := by rw [hnull0, add_zero]
        _ ≤ ∑' k : ℕ, volume (F k) := measure_iUnion_le F
    have hFk_bound : ∀ k : ℕ, (t : ℝ≥0∞) * volume (F k) ≤
        2 * (4⁻¹ : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      have hmul : (((2⁻¹ : ℝ≥0) ^ (k + 1) * t : ℝ≥0) : ℝ≥0∞) * volume (F k) ≤
          (4⁻¹ : ℝ≥0∞) ^ (m + k) :=
        (mul_meas_gt_le_weakL1Norm (fun x => g (φ (m + k + 1)) x - g (φ (m + k)) x)
          ((2⁻¹ : ℝ≥0) ^ (k + 1) * t)).trans (hφ_step (m + k))
      have h2k : (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
        rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num)]; norm_num
      have h2k_inv : (2 : ℝ≥0∞) ^ (k + 1) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
      have h4_eq : (2 : ℝ≥0∞) ^ (k + 1) * (4⁻¹ : ℝ≥0∞) ^ (m + k) =
          2 * (4⁻¹ : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) ^ k := by
        rw [pow_add (4⁻¹ : ℝ≥0∞) m k, pow_succ (2 : ℝ≥0∞) k, mul_comm ((2 : ℝ≥0∞) ^ k) 2]
        have h24 : (2 : ℝ≥0∞) ^ k * (4⁻¹ : ℝ≥0∞) ^ k = (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [← mul_pow]
          congr 1
          have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
          rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        calc 2 * (2 : ℝ≥0∞) ^ k * ((4⁻¹ : ℝ≥0∞) ^ m * (4⁻¹ : ℝ≥0∞) ^ k)
            = 2 * (4⁻¹ : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞) ^ k * (4⁻¹ : ℝ≥0∞) ^ k) := by ring
          _ = 2 * (4⁻¹ : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) ^ k := by rw [h24]
      calc (t : ℝ≥0∞) * volume (F k)
          = (2 : ℝ≥0∞) ^ (k + 1) * (((2⁻¹ : ℝ≥0) ^ (k + 1) * t : ℝ≥0) : ℝ≥0∞) * volume (F k) := by
            rw [ENNReal.coe_mul, h2k, ← mul_assoc, h2k_inv, one_mul]
        _ = (2 : ℝ≥0∞) ^ (k + 1) * ((((2⁻¹ : ℝ≥0) ^ (k + 1) * t : ℝ≥0) : ℝ≥0∞) * volume (F k)) :=
            mul_assoc _ _ _
        _ ≤ (2 : ℝ≥0∞) ^ (k + 1) * (4⁻¹ : ℝ≥0∞) ^ (m + k) := by gcongr
        _ = 2 * (4⁻¹ : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) ^ k := h4_eq
    calc (t : ℝ≥0∞) * volume {x : Fin n → ℝ | (t : ℝ) < ‖g (φ m) x - h x‖}
        ≤ (t : ℝ≥0∞) * ∑' k : ℕ, volume (F k) := by gcongr
      _ = ∑' k : ℕ, (t : ℝ≥0∞) * volume (F k) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, (2 * (4⁻¹ : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) ^ k) := ENNReal.tsum_le_tsum hFk_bound
      _ = 2 * (4⁻¹ : ℝ≥0∞) ^ m * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = 2 * (4⁻¹ : ℝ≥0∞) ^ m * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = 4 * (4⁻¹ : ℝ≥0∞) ^ m := by ring
  have htend : TendstoWeakL1 g h := by
    rw [TendstoWeakL1, ENNReal.tendsto_atTop_zero]
    intro ε hε
    have h4pow : Tendsto (fun m : ℕ => 4 * (4⁻¹ : ℝ≥0∞) ^ m) atTop (𝓝 0) := by
      have hp : Tendsto (fun m : ℕ => (4⁻¹ : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      simpa using ENNReal.Tendsto.const_mul hp (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))
    have hε4 : (0 : ℝ≥0∞) < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨M₁, hM₁⟩ := (ENNReal.tendsto_atTop_zero.mp h4pow) (ε / 4) hε4
    obtain ⟨M₂, hM₂⟩ := hcauchy (ε / 4) hε4
    let m₀ : ℕ := max M₁ M₂
    refine ⟨M₂, fun j hj => ?_⟩
    have hφm₀_ge : M₂ ≤ φ m₀ := (le_max_right M₁ M₂).trans (hφ_strict.id_le m₀)
    calc weakL1Norm (fun x => g j x - h x)
        ≤ 2 * (weakL1Norm (fun x => g j x - g (φ m₀) x) +
            weakL1Norm (fun x => g (φ m₀) x - h x)) :=
          weakL1Norm_sub_le_two (g j) (g (φ m₀)) h
      _ ≤ 2 * (ε / 4 + 4 * (4⁻¹ : ℝ≥0∞) ^ m₀) := by
          gcongr
          · exact (hM₂ j hj (φ m₀) hφm₀_ge).le
          · exact hsub_weak m₀
      _ ≤ 2 * (ε / 4 + ε / 4) := by
          gcongr
          exact hM₁ m₀ (le_max_left M₁ M₂)
      _ = ε := by
          rw [← two_mul, ← mul_assoc]
          have h4 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
          rw [h4, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  exact ⟨h, hh_meas, htend, fun h' hh' => tendstoWeakL1_unique hh' htend⟩

/-! ### Section 3: Density of `A` in `L^1(ℝⁿ)` and simultaneous `L^1 ∩ L^2` approximation -/

private noncomputable def truncFunc {n : ℕ} (f : (Fin n → ℝ) → ℂ) (j : ℕ) : (Fin n → ℝ) → ℂ :=
  Set.indicator (Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) ∩ {x | ‖f x‖ ≤ (j : ℝ)}) f

private lemma truncFunc_hasCompactSupport {n : ℕ} (f : (Fin n → ℝ) → ℂ) (j : ℕ) :
    HasCompactSupport (truncFunc f j) := by
  rw [HasCompactSupport]
  have hsub : Function.support (truncFunc f j) ⊆ Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) := by
    intro x hx
    by_contra hnot
    apply hx
    have hnot' : x ∉ Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) ∩ {y | ‖f y‖ ≤ (j : ℝ)} :=
      fun h => hnot h.1
    simp [truncFunc, Set.indicator_of_notMem hnot']
  exact (isCompact_closedBall (0 : Fin n → ℝ) (j : ℝ)).of_isClosed_subset isClosed_closure
    (closure_minimal hsub Metric.isClosed_closedBall)

private lemma truncFunc_stronglyMeasurable {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : StronglyMeasurable f) (j : ℕ) :
    StronglyMeasurable (truncFunc f j) := by
  have hset : MeasurableSet
      (Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) ∩ {x | ‖f x‖ ≤ (j : ℝ)}) :=
    Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_le hf.norm.measurable measurable_const)
  exact hf.indicator hset

private lemma norm_truncFunc_le {n : ℕ} (f : (Fin n → ℝ) → ℂ) (j : ℕ) (x : Fin n → ℝ) :
    ‖truncFunc f j x‖ ≤ ‖f x‖ := by
  by_cases hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) ∩ {y | ‖f y‖ ≤ (j : ℝ)}
  · simp [truncFunc, Set.indicator_of_mem hx]
  · simp [truncFunc, Set.indicator_of_notMem hx]

private lemma norm_truncFunc_sub_le {n : ℕ} (f : (Fin n → ℝ) → ℂ) (j : ℕ) (x : Fin n → ℝ) :
    ‖truncFunc f j x - f x‖ ≤ ‖f x‖ := by
  by_cases hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) ∩ {y | ‖f y‖ ≤ (j : ℝ)}
  · simp [truncFunc, Set.indicator_of_mem hx]
  · simp [truncFunc, Set.indicator_of_notMem hx]

private lemma truncFunc_memLp_one {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : StronglyMeasurable f) (hf1 : MemLp f 1 volume) (j : ℕ) :
    MemLp (truncFunc f j) 1 volume :=
  hf1.norm.mono' (truncFunc_stronglyMeasurable hf j).aestronglyMeasurable
    (Eventually.of_forall (norm_truncFunc_le f j))

private lemma truncFunc_memLp_two {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : StronglyMeasurable f) (j : ℕ) :
    MemLp (truncFunc f j) 2 volume := by
  refine ⟨(truncFunc_stronglyMeasurable hf j).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hto]
  have hle : ∫⁻ x, ‖truncFunc f j x‖ₑ ^ (2 : ℝ) ∂volume ≤
      ((j : ℝ≥0∞) ^ (2 : ℝ)) * volume (Metric.closedBall (0 : Fin n → ℝ) (j : ℝ)) := by
    calc ∫⁻ x, ‖truncFunc f j x‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ x, (Metric.closedBall (0 : Fin n → ℝ) (j : ℝ)).indicator
            (fun _ => (j : ℝ≥0∞) ^ (2 : ℝ)) x ∂volume := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) (j : ℝ)
          · rw [Set.indicator_of_mem hx]
            by_cases hfx : ‖f x‖ ≤ (j : ℝ)
            · have hmem : x ∈ Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) ∩ {y | ‖f y‖ ≤ (j : ℝ)} :=
                ⟨hx, hfx⟩
              simp only [truncFunc, Set.indicator_of_mem hmem]
              gcongr
              rw [← ofReal_norm_eq_enorm]
              exact (ENNReal.ofReal_le_ofReal hfx).trans (by simp)
            · have hnot : x ∉ Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) ∩ {y | ‖f y‖ ≤ (j : ℝ)} :=
                fun h => hfx h.2
              simp [truncFunc, Set.indicator_of_notMem hnot]
          · have hnot : x ∉ Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) ∩ {y | ‖f y‖ ≤ (j : ℝ)} :=
              fun h => hx h.1
            simp [truncFunc, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx]
      _ = ((j : ℝ≥0∞) ^ (2 : ℝ)) * volume (Metric.closedBall (0 : Fin n → ℝ) (j : ℝ)) := by
          rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const]
  have hfin : ((j : ℝ≥0∞) ^ (2 : ℝ)) * volume (Metric.closedBall (0 : Fin n → ℝ) (j : ℝ)) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top j))
      (isCompact_closedBall (0 : Fin n → ℝ) (j : ℝ)).measure_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt hle hfin).ne

private lemma truncFunc_eventually_eq {n : ℕ} (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    ∀ᶠ j : ℕ in atTop, truncFunc f j x = f x := by
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (max ‖x‖ ‖f x‖), fun j hj => ?_⟩
  have hmax : max ‖x‖ ‖f x‖ ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_left _ _).trans hmax
  have hfx : ‖f x‖ ≤ (j : ℝ) := (le_max_right _ _).trans hmax
  have hmem : x ∈ Metric.closedBall (0 : Fin n → ℝ) (j : ℝ) ∩ {y | ‖f y‖ ≤ (j : ℝ)} :=
    Set.mem_inter hx hfx
  simp [truncFunc, Set.indicator_of_mem hmem]

private lemma truncFunc_tendsto_L1 {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : StronglyMeasurable f) (hf1 : MemLp f 1 volume) :
    Tendsto (fun j => eLpNorm (fun x => truncFunc f j x - f x) 1 volume) atTop (𝓝 0) := by
  simp_rw [eLpNorm_one_eq_lintegral_enorm]
  have h0 : ∫⁻ _ : Fin n → ℝ, (0 : ℝ≥0∞) ∂volume = 0 := by simp
  rw [← h0]
  refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖f x‖ₑ) ?_ ?_ ?_ ?_
  · intro j
    exact ((truncFunc_stronglyMeasurable hf j).sub hf).enorm.aemeasurable
  · intro j
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (norm_truncFunc_sub_le f j x)
  · have hlt := hf1.eLpNorm_lt_top
    rw [eLpNorm_one_eq_lintegral_enorm] at hlt
    exact hlt.ne
  · refine Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [truncFunc_eventually_eq f x] with j hj
    simp [hj]

private lemma truncFunc_tendsto_L2 {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : StronglyMeasurable f) (hf2 : MemLp f 2 volume) :
    Tendsto (fun j => eLpNorm (fun x => truncFunc f j x - f x) 2 volume) atTop (𝓝 0) := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [hto]
  have hlint : Tendsto (fun j => ∫⁻ x, ‖truncFunc f j x - f x‖ₑ ^ (2 : ℝ) ∂volume) atTop (𝓝 0) := by
    have h0 : ∫⁻ _ : Fin n → ℝ, (0 : ℝ≥0∞) ∂volume = 0 := by simp
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖f x‖ₑ ^ (2 : ℝ)) ?_ ?_ ?_ ?_
    · intro j
      exact (((truncFunc_stronglyMeasurable hf j).sub hf).enorm.pow_const (2 : ℝ)).aemeasurable
    · intro j
      refine Eventually.of_forall fun x => ?_
      dsimp only
      gcongr
      rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (norm_truncFunc_sub_le f j x)
    · have hlt := hf2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), hto] at hlt
      by_contra htop
      rw [htop] at hlt
      have : (∞ : ℝ≥0∞) ^ (1 / (2 : ℝ)) = ∞ := ENNReal.top_rpow_of_pos (by norm_num)
      rw [this] at hlt
      exact lt_irrefl ∞ hlt
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [truncFunc_eventually_eq f x] with j hj
      simp [hj]
  have hcont : ContinuousAt (fun r : ℝ≥0∞ => r ^ (1 / (2 : ℝ))) 0 :=
    ENNReal.continuous_rpow_const.continuousAt
  have hzero : (0 : ℝ≥0∞) ^ (1 / (2 : ℝ)) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  simpa [Function.comp_def, hzero] using hcont.tendsto.comp hlint

private lemma denseDomain_dense_L1 {n : ℕ} (f : (Fin n → ℝ) → ℂ) (hf1 : MemLp f 1 volume) :
    ∃ u : ℕ → (Fin n → ℝ) → ℂ,
      (∀ j, u j ∈ DenseDomain n) ∧
      Tendsto (fun j => eLpNorm (fun x => u j x - f x) 1 volume) atTop (𝓝 0) := by
  let f' : (Fin n → ℝ) → ℂ := hf1.aestronglyMeasurable.mk f
  have hf'_meas : StronglyMeasurable f' := hf1.aestronglyMeasurable.stronglyMeasurable_mk
  have hf'_ae : f =ᵐ[volume] f' := hf1.aestronglyMeasurable.ae_eq_mk
  have hf'_1 : MemLp f' 1 volume := hf1.ae_eq hf'_ae
  refine ⟨fun j => truncFunc f' j, fun j =>
    ⟨truncFunc_memLp_one hf'_meas hf'_1 j, truncFunc_memLp_two hf'_meas j,
      truncFunc_hasCompactSupport f' j⟩, ?_⟩
  have hcongr : ∀ j, eLpNorm (fun x => truncFunc f' j x - f x) 1 volume =
      eLpNorm (fun x => truncFunc f' j x - f' x) 1 volume := by
    intro j
    apply eLpNorm_congr_ae
    filter_upwards [hf'_ae] with x hx
    simp [hx]
  simp_rw [hcongr]
  exact truncFunc_tendsto_L1 hf'_meas hf'_1

/-! ### Section 4: Extension of `T` to `L^1(ℝⁿ) → L^{1,∞}(ℝⁿ)` and `L^1 ∩ L^2` compatibility -/

private lemma weakL1Norm_T_sub_le {n : ℕ} {C : ℝ≥0}
    (T : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)))
    (hweak : ∀ (h : (Fin n → ℝ) → ℂ) (hh1 : MemLp h 1 volume) (hh2 : MemLp h 2 volume),
      HasCompactSupport h →
      weakL1Norm (T (hh2.toLp h)) ≤ (C : ℝ≥0∞) * eLpNorm h 1 volume)
    {u v : (Fin n → ℝ) → ℂ}
    (hu1 : MemLp u 1 volume) (hu2 : MemLp u 2 volume) (hsu : HasCompactSupport u)
    (hv1 : MemLp v 1 volume) (hv2 : MemLp v 2 volume) (hsv : HasCompactSupport v) :
    weakL1Norm (fun x => (T (hu2.toLp u) : (Fin n → ℝ) → ℂ) x -
      (T (hv2.toLp v) : (Fin n → ℝ) → ℂ) x) ≤
      (C : ℝ≥0∞) * eLpNorm (fun x => u x - v x) 1 volume := by
  have huv1 : MemLp (fun x => u x - v x) 1 volume := hu1.sub hv1
  have huv2 : MemLp (fun x => u x - v x) 2 volume := hu2.sub hv2
  have hsuv : HasCompactSupport (fun x => u x - v x) := hsu.sub hsv
  have hsub_ae : (fun x => (T (hu2.toLp u) : (Fin n → ℝ) → ℂ) x -
      (T (hv2.toLp v) : (Fin n → ℝ) → ℂ) x) =ᵐ[volume]
      (T (huv2.toLp (fun x => u x - v x)) : (Fin n → ℝ) → ℂ) := by
    have htoLp : hu2.toLp u - hv2.toLp v = huv2.toLp (fun x => u x - v x) :=
      (MemLp.toLp_sub hu2 hv2).symm
    have hT : T (hu2.toLp u) - T (hv2.toLp v) = T (huv2.toLp (fun x => u x - v x)) := by
      rw [← map_sub, htoLp]
    rw [← hT]
    exact (Lp.coeFn_sub (T (hu2.toLp u)) (T (hv2.toLp v))).symm
  rw [weakL1Norm_congr_ae hsub_ae]
  exact hweak (fun x => u x - v x) huv1 huv2 hsuv

private lemma eLpNorm_sub_le_add_one {n : ℕ} {u v f : (Fin n → ℝ) → ℂ}
    (hu : AEStronglyMeasurable (fun x => u x - f x) volume)
    (hv : AEStronglyMeasurable (fun x => v x - f x) volume) :
    eLpNorm (fun x => u x - v x) 1 volume ≤
      eLpNorm (fun x => u x - f x) 1 volume + eLpNorm (fun x => v x - f x) 1 volume := by
  have hdecomp : (fun x => u x - v x) = (fun x => (u x - f x) + -(v x - f x)) := by
    funext x; ring
  rw [hdecomp]
  calc eLpNorm (fun x => (u x - f x) + -(v x - f x)) 1 volume
      ≤ eLpNorm (fun x => u x - f x) 1 volume + eLpNorm (fun x => -(v x - f x)) 1 volume :=
        eLpNorm_add_le hu hv.neg le_rfl
    _ = eLpNorm (fun x => u x - f x) 1 volume + eLpNorm (fun x => v x - f x) 1 volume := by
        change eLpNorm (fun x => u x - f x) 1 volume +
            eLpNorm (-(fun x => v x - f x)) 1 volume = _
        rw [eLpNorm_neg]

private lemma ae_eq_of_tendstoWeakL1_and_L2 {n : ℕ}
    {g : ℕ → (Fin n → ℝ) → ℂ} {h₁ h₂ : (Fin n → ℝ) → ℂ}
    (hg_meas : ∀ j, AEStronglyMeasurable (g j) volume)
    (hh2_meas : AEStronglyMeasurable h₂ volume)
    (h1 : TendstoWeakL1 g h₁)
    (h2 : Tendsto (fun j => eLpNorm (fun x => g j x - h₂ x) 2 volume) atTop (𝓝 0)) :
    h₁ =ᵐ[volume] h₂ := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : Fin n → ℝ | ¬h₁ x = h₂ x} ⊆
      ⋃ m : ℕ, {x : Fin n → ℝ | ((1 : ℝ≥0) / ((m : ℝ≥0) + 1) : ℝ) < ‖h₁ x - h₂ x‖} := by
    intro x hx
    have hpos : 0 < ‖h₁ x - h₂ x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    simpa using hm
  refine measure_mono_null hsub (measure_iUnion_null fun m => ?_)
  let t : ℝ≥0 := 1 / ((m : ℝ≥0) + 1)
  have ht_pos : (0 : ℝ≥0) < t := by positivity
  let t2 : ℝ≥0 := t / 2
  have ht2_pos : (0 : ℝ≥0) < t2 := by positivity
  have hbound : ∀ j : ℕ, volume {x : Fin n → ℝ | (t : ℝ) < ‖h₁ x - h₂ x‖} ≤
      (t2 : ℝ≥0∞)⁻¹ * weakL1Norm (fun x => g j x - h₁ x) +
      ((t2 : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * (eLpNorm (fun x => g j x - h₂ x) 2 volume) ^ (2 : ℝ) := by
    intro j
    have hinc : {x : Fin n → ℝ | (t : ℝ) < ‖h₁ x - h₂ x‖} ⊆
        {x : Fin n → ℝ | (t2 : ℝ) < ‖g j x - h₁ x‖} ∪
        {x : Fin n → ℝ | (t2 : ℝ≥0∞) ≤ ‖g j x - h₂ x‖ₑ} := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_le] at hnot
      have h2le : ‖g j x - h₂ x‖ ≤ (t2 : ℝ) := by
        have hlt := hnot.2
        rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_coe_nnreal] at hlt
        exact ((ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr ht2_pos)).mp hlt).le
      have hle : ‖h₁ x - h₂ x‖ ≤ (t : ℝ) := by
        calc ‖h₁ x - h₂ x‖ = ‖(h₁ x - g j x) + (g j x - h₂ x)‖ := by congr 1; ring
          _ ≤ ‖h₁ x - g j x‖ + ‖g j x - h₂ x‖ := norm_add_le _ _
          _ = ‖g j x - h₁ x‖ + ‖g j x - h₂ x‖ := by rw [norm_sub_rev]
          _ ≤ (t2 : ℝ) + (t2 : ℝ) := add_le_add hnot.1 h2le
          _ = (t : ℝ) := by simp [t2, add_halves]
      exact not_lt.mpr hle hx
    have hm1 : volume {x : Fin n → ℝ | (t2 : ℝ) < ‖g j x - h₁ x‖} ≤
        (t2 : ℝ≥0∞)⁻¹ * weakL1Norm (fun x => g j x - h₁ x) := by
      have hmul := mul_meas_gt_le_weakL1Norm (fun x => g j x - h₁ x) t2
      have hne0 : (t2 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ht2_pos.ne'
      calc volume {x : Fin n → ℝ | (t2 : ℝ) < ‖g j x - h₁ x‖}
          = (t2 : ℝ≥0∞)⁻¹ * ((t2 : ℝ≥0∞) * volume {x : Fin n → ℝ | (t2 : ℝ) < ‖g j x - h₁ x‖}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.coe_ne_top, one_mul]
        _ ≤ (t2 : ℝ≥0∞)⁻¹ * weakL1Norm (fun x => g j x - h₁ x) := by gcongr
    have hm2 : volume {x : Fin n → ℝ | (t2 : ℝ≥0∞) ≤ ‖g j x - h₂ x‖ₑ} ≤
        ((t2 : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * (eLpNorm (fun x => g j x - h₂ x) 2 volume) ^ (2 : ℝ) := by
      have hcheb := mul_meas_ge_le_pow_eLpNorm' volume (p := 2) (by norm_num) (by norm_num)
        ((hg_meas j).sub hh2_meas) (t2 : ℝ≥0∞)
      have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [hto] at hcheb
      have hne0 : (t2 : ℝ≥0∞) ^ (2 : ℝ) ≠ 0 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        exact pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr ht2_pos.ne')
      have hnetop : (t2 : ℝ≥0∞) ^ (2 : ℝ) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top).ne
      calc volume {x : Fin n → ℝ | (t2 : ℝ≥0∞) ≤ ‖g j x - h₂ x‖ₑ}
          = ((t2 : ℝ≥0∞) ^ (2 : ℝ))⁻¹ *
              ((t2 : ℝ≥0∞) ^ (2 : ℝ) * volume {x : Fin n → ℝ | (t2 : ℝ≥0∞) ≤ ‖g j x - h₂ x‖ₑ}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
        _ ≤ ((t2 : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * (eLpNorm (fun x => g j x - h₂ x) 2 volume) ^ (2 : ℝ) := by
            gcongr; exact hcheb
    exact ((measure_mono hinc).trans (measure_union_le _ _)).trans (add_le_add hm1 hm2)
  have ht1 : Tendsto (fun j => (t2 : ℝ≥0∞)⁻¹ * weakL1Norm (fun x => g j x - h₁ x)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h1
      (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr ht2_pos.ne')))
  have ht2_pow : Tendsto (fun j => (eLpNorm (fun x => g j x - h₂ x) 2 volume) ^ (2 : ℝ))
      atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ≥0∞ => r ^ (2 : ℝ)) 0 :=
      ENNReal.continuous_rpow_const.continuousAt
    have hzero : (0 : ℝ≥0∞) ^ (2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
    simpa [Function.comp_def, hzero] using hcont.tendsto.comp h2
  have ht2 : Tendsto (fun j => ((t2 : ℝ≥0∞) ^ (2 : ℝ))⁻¹ *
      (eLpNorm (fun x => g j x - h₂ x) 2 volume) ^ (2 : ℝ)) atTop (𝓝 0) := by
    have hne0 : (t2 : ℝ≥0∞) ^ (2 : ℝ) ≠ 0 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      exact pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr ht2_pos.ne')
    simpa using ENNReal.Tendsto.const_mul ht2_pow (Or.inr (ENNReal.inv_ne_top.mpr hne0))
  have hsum : Tendsto (fun j => (t2 : ℝ≥0∞)⁻¹ * weakL1Norm (fun x => g j x - h₁ x) +
      ((t2 : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * (eLpNorm (fun x => g j x - h₂ x) 2 volume) ^ (2 : ℝ))
      atTop (𝓝 0) := by
    simpa using ht1.add ht2
  exact le_antisymm (ge_of_tendsto hsum (Eventually.of_forall hbound)) bot_le

private lemma operator_extension {n : ℕ} (C : ℝ≥0)
    (T : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)))
    (hstrong : ∀ h : Lp ℂ 2 (volume : Measure (Fin n → ℝ)),
      eLpNorm (T h) 2 volume ≤ (C : ℝ≥0∞) * eLpNorm h 2 volume)
    (hweak : ∀ (h : (Fin n → ℝ) → ℂ) (hh1 : MemLp h 1 volume) (hh2 : MemLp h 2 volume),
      HasCompactSupport h →
      weakL1Norm (T (hh2.toLp h)) ≤ (C : ℝ≥0∞) * eLpNorm h 1 volume) :
    ∃ T_ext : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ),
      (∀ (f : (Fin n → ℝ) → ℂ), MemLp f 1 volume →
        AEStronglyMeasurable (T_ext f) volume ∧
        weakL1Norm (T_ext f) ≤ (C : ℝ≥0∞) * eLpNorm f 1 volume ∧
        ∀ (u : ℕ → (Fin n → ℝ) → ℂ)
          (hu1 : ∀ j, MemLp (u j) 1 volume)
          (hu2 : ∀ j, MemLp (u j) 2 volume),
          (∀ j, HasCompactSupport (u j)) →
          Tendsto (fun j => eLpNorm (fun x => u j x - f x) 1 volume) atTop (𝓝 0) →
          TendstoWeakL1 (fun j => (T ((hu2 j).toLp (u j)) : (Fin n → ℝ) → ℂ)) (T_ext f)) ∧
      (∀ (f : (Fin n → ℝ) → ℂ) (hf1 : MemLp f 1 volume) (hf2 : MemLp f 2 volume),
        T_ext f =ᵐ[volume] (T (hf2.toLp f) : (Fin n → ℝ) → ℂ)) ∧
      (∀ S : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ),
        (∀ (f : (Fin n → ℝ) → ℂ), MemLp f 1 volume →
          ∀ (u : ℕ → (Fin n → ℝ) → ℂ)
            (hu1 : ∀ j, MemLp (u j) 1 volume)
            (hu2 : ∀ j, MemLp (u j) 2 volume),
            (∀ j, HasCompactSupport (u j)) →
            Tendsto (fun j => eLpNorm (fun x => u j x - f x) 1 volume) atTop (𝓝 0) →
            TendstoWeakL1 (fun j => (T ((hu2 j).toLp (u j)) : (Fin n → ℝ) → ℂ)) (S f)) →
        ∀ (f : (Fin n → ℝ) → ℂ), MemLp f 1 volume → S f =ᵐ[volume] T_ext f) := by
  classical
  have hex_for_f : ∀ (f : (Fin n → ℝ) → ℂ) (hf1 : MemLp f 1 volume),
      ∃ h : (Fin n → ℝ) → ℂ,
        AEStronglyMeasurable h volume ∧
        weakL1Norm h ≤ (C : ℝ≥0∞) * eLpNorm f 1 volume ∧
        ∀ (u : ℕ → (Fin n → ℝ) → ℂ)
          (hu1 : ∀ j, MemLp (u j) 1 volume)
          (hu2 : ∀ j, MemLp (u j) 2 volume),
          (∀ j, HasCompactSupport (u j)) →
          Tendsto (fun j => eLpNorm (fun x => u j x - f x) 1 volume) atTop (𝓝 0) →
          TendstoWeakL1 (fun j => (T ((hu2 j).toLp (u j)) : (Fin n → ℝ) → ℂ)) h := by
    intro f hf1
    let f' : (Fin n → ℝ) → ℂ := hf1.aestronglyMeasurable.mk f
    have hf'_meas : StronglyMeasurable f' := hf1.aestronglyMeasurable.stronglyMeasurable_mk
    have hf'_ae : f =ᵐ[volume] f' := hf1.aestronglyMeasurable.ae_eq_mk
    have hf'_1 : MemLp f' 1 volume := hf1.ae_eq hf'_ae
    let v : ℕ → (Fin n → ℝ) → ℂ := fun j => truncFunc f' j
    have hv1 : ∀ j, MemLp (v j) 1 volume := fun j => truncFunc_memLp_one hf'_meas hf'_1 j
    have hv2 : ∀ j, MemLp (v j) 2 volume := fun j => truncFunc_memLp_two hf'_meas j
    have hsv : ∀ j, HasCompactSupport (v j) := fun j => truncFunc_hasCompactSupport f' j
    have hv_tend : Tendsto (fun j => eLpNorm (fun x => v j x - f x) 1 volume) atTop (𝓝 0) := by
      have hcongr : ∀ j, eLpNorm (fun x => v j x - f x) 1 volume =
          eLpNorm (fun x => truncFunc f' j x - f' x) 1 volume := fun j =>
        eLpNorm_congr_ae (hf'_ae.mono fun x hx => by simp [v, hx])
      simp_rw [hcongr]
      exact truncFunc_tendsto_L1 hf'_meas hf'_1
    let Tv : ℕ → (Fin n → ℝ) → ℂ := fun j => (T ((hv2 j).toLp (v j)) : (Fin n → ℝ) → ℂ)
    have hTv_meas : ∀ j, AEStronglyMeasurable (Tv j) volume :=
      fun j => Lp.aestronglyMeasurable (T ((hv2 j).toLp (v j)))
    have hTv_cauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
        weakL1Norm (fun x => Tv j x - Tv k x) < ε := by
      intro ε hε
      by_cases hC0 : C = 0
      · refine ⟨0, fun j _ k _ => ?_⟩
        have hle := weakL1Norm_T_sub_le T hweak (hv1 j) (hv2 j) (hsv j) (hv1 k) (hv2 k) (hsv k)
        simp only [hC0, ENNReal.coe_zero, zero_mul] at hle
        exact lt_of_le_of_lt hle hε
      · have hCpos : (0 : ℝ≥0∞) < (C : ℝ≥0∞) := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC0)
        let ε' : ℝ≥0∞ := min ε 1
        have hε'pos : 0 < ε' := lt_min hε (by norm_num)
        have hε'top : ε' ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_right ε 1)
        have hδ : (0 : ℝ≥0∞) < ε' / (4 * (C : ℝ≥0∞)) :=
          ENNReal.div_pos hε'pos.ne' (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top)
        obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hv_tend) (ε' / (4 * (C : ℝ≥0∞))) hδ
        refine ⟨N, fun j hj k hk => ?_⟩
        have hle := weakL1Norm_T_sub_le T hweak (hv1 j) (hv2 j) (hsv j) (hv1 k) (hv2 k) (hsv k)
        have htri := eLpNorm_sub_le_add_one
          ((hv1 j).aestronglyMeasurable.sub hf1.aestronglyMeasurable)
          ((hv1 k).aestronglyMeasurable.sub hf1.aestronglyMeasurable)
        calc weakL1Norm (fun x => Tv j x - Tv k x)
            ≤ (C : ℝ≥0∞) * eLpNorm (fun x => v j x - v k x) 1 volume := hle
          _ ≤ (C : ℝ≥0∞) * (eLpNorm (fun x => v j x - f x) 1 volume +
              eLpNorm (fun x => v k x - f x) 1 volume) := by gcongr
          _ ≤ (C : ℝ≥0∞) * (ε' / (4 * (C : ℝ≥0∞)) + ε' / (4 * (C : ℝ≥0∞))) := by
              gcongr
              · exact hN j hj
              · exact hN k hk
          _ < ε' := by
              rw [← two_mul, ← mul_assoc, mul_comm (C : ℝ≥0∞) 2, mul_assoc]
              have hdiv : (C : ℝ≥0∞) * (ε' / (4 * (C : ℝ≥0∞))) = ε' / 4 := by
                rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num))
                  (Or.inl (by norm_num)), ← mul_assoc, ← mul_assoc, mul_comm (C : ℝ≥0∞) (4 : ℝ≥0∞)⁻¹,
                  mul_assoc (4 : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel hCpos.ne' ENNReal.coe_ne_top,
                  mul_one, ENNReal.div_eq_inv_mul]
              rw [hdiv]
              have h24 : (2 : ℝ≥0∞) * (ε' / 4) = ε' / 2 := by
                rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc]
                congr 1
                have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
                rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                  ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
              rw [h24]
              exact ENNReal.half_lt_self hε'pos.ne' hε'top
          _ ≤ ε := min_le_left ε 1
    obtain ⟨h, hh_meas, hh_tend, _⟩ := weakL1_complete Tv hTv_meas hTv_cauchy
    have hh_bound : weakL1Norm h ≤ (C : ℝ≥0∞) * eLpNorm f 1 volume := by
      refine weakL1Norm_le_of_tendstoWeakL1_of_le hh_tend fun j => ?_
      calc weakL1Norm (Tv j)
          ≤ (C : ℝ≥0∞) * eLpNorm (v j) 1 volume := hweak (v j) (hv1 j) (hv2 j) (hsv j)
        _ ≤ (C : ℝ≥0∞) * eLpNorm f' 1 volume := by
            gcongr
            exact eLpNorm_mono (norm_truncFunc_le f' j)
        _ = (C : ℝ≥0∞) * eLpNorm f 1 volume := by
            rw [eLpNorm_congr_ae hf'_ae.symm]
    refine ⟨h, hh_meas, hh_bound, fun u hu1 hu2 hsu hu_tend => ?_⟩
    rw [TendstoWeakL1, ENNReal.tendsto_atTop_zero]
    intro ε hε
    have hdiff_tend : Tendsto (fun j => (C : ℝ≥0∞) *
        (eLpNorm (fun x => u j x - f x) 1 volume + eLpNorm (fun x => v j x - f x) 1 volume))
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun j => eLpNorm (fun x => u j x - f x) 1 volume +
          eLpNorm (fun x => v j x - f x) 1 volume) atTop (𝓝 0) := by
        simpa using hu_tend.add hv_tend
      simpa using ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.coe_ne_top)
    have hε4 : (0 : ℝ≥0∞) < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨N₁, hN₁⟩ := (ENNReal.tendsto_atTop_zero.mp hdiff_tend) (ε / 4) hε4
    obtain ⟨N₂, hN₂⟩ := (ENNReal.tendsto_atTop_zero.mp hh_tend) (ε / 4) hε4
    refine ⟨max N₁ N₂, fun j hj => ?_⟩
    have h1 := weakL1Norm_T_sub_le T hweak (hu1 j) (hu2 j) (hsu j) (hv1 j) (hv2 j) (hsv j)
    have htri := eLpNorm_sub_le_add_one
      ((hu1 j).aestronglyMeasurable.sub hf1.aestronglyMeasurable)
      ((hv1 j).aestronglyMeasurable.sub hf1.aestronglyMeasurable)
    calc weakL1Norm (fun x => (T ((hu2 j).toLp (u j)) : (Fin n → ℝ) → ℂ) x - h x)
        ≤ 2 * (weakL1Norm (fun x => (T ((hu2 j).toLp (u j)) : (Fin n → ℝ) → ℂ) x - Tv j x) +
            weakL1Norm (fun x => Tv j x - h x)) :=
          weakL1Norm_sub_le_two _ (Tv j) h
      _ ≤ 2 * ((C : ℝ≥0∞) * (eLpNorm (fun x => u j x - f x) 1 volume +
            eLpNorm (fun x => v j x - f x) 1 volume) +
            weakL1Norm (fun x => Tv j x - h x)) := by
          gcongr
          exact h1.trans (by gcongr)
      _ ≤ 2 * (ε / 4 + ε / 4) := by
          gcongr
          · exact hN₁ j ((le_max_left N₁ N₂).trans hj)
          · exact hN₂ j ((le_max_right N₁ N₂).trans hj)
      _ = ε := by
          rw [← two_mul, ← mul_assoc]
          have h4 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
          rw [h4, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  let T_ext : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ) := fun f =>
    if hf1 : MemLp f 1 volume then Classical.choose (hex_for_f f hf1) else 0
  have hT_ext : ∀ (f : (Fin n → ℝ) → ℂ) (hf1 : MemLp f 1 volume),
      AEStronglyMeasurable (T_ext f) volume ∧
      weakL1Norm (T_ext f) ≤ (C : ℝ≥0∞) * eLpNorm f 1 volume ∧
      ∀ (u : ℕ → (Fin n → ℝ) → ℂ)
        (hu1 : ∀ j, MemLp (u j) 1 volume)
        (hu2 : ∀ j, MemLp (u j) 2 volume),
        (∀ j, HasCompactSupport (u j)) →
        Tendsto (fun j => eLpNorm (fun x => u j x - f x) 1 volume) atTop (𝓝 0) →
        TendstoWeakL1 (fun j => (T ((hu2 j).toLp (u j)) : (Fin n → ℝ) → ℂ)) (T_ext f) := by
    intro f hf1
    simp only [T_ext, dif_pos hf1]
    exact Classical.choose_spec (hex_for_f f hf1)
  refine ⟨T_ext, hT_ext, ?_, ?_⟩
  · intro f hf1 hf2
    let f' : (Fin n → ℝ) → ℂ := hf1.aestronglyMeasurable.mk f
    have hf'_meas : StronglyMeasurable f' := hf1.aestronglyMeasurable.stronglyMeasurable_mk
    have hf'_ae : f =ᵐ[volume] f' := hf1.aestronglyMeasurable.ae_eq_mk
    have hf'_1 : MemLp f' 1 volume := hf1.ae_eq hf'_ae
    have hf'_2 : MemLp f' 2 volume := hf2.ae_eq hf'_ae
    let v : ℕ → (Fin n → ℝ) → ℂ := fun j => truncFunc f' j
    have hv1 : ∀ j, MemLp (v j) 1 volume := fun j => truncFunc_memLp_one hf'_meas hf'_1 j
    have hv2 : ∀ j, MemLp (v j) 2 volume := fun j => truncFunc_memLp_two hf'_meas j
    have hsv : ∀ j, HasCompactSupport (v j) := fun j => truncFunc_hasCompactSupport f' j
    have hv_L1 : Tendsto (fun j => eLpNorm (fun x => v j x - f x) 1 volume) atTop (𝓝 0) := by
      have hcongr : ∀ j, eLpNorm (fun x => v j x - f x) 1 volume =
          eLpNorm (fun x => truncFunc f' j x - f' x) 1 volume := fun j =>
        eLpNorm_congr_ae (hf'_ae.mono fun x hx => by simp [v, hx])
      simp_rw [hcongr]
      exact truncFunc_tendsto_L1 hf'_meas hf'_1
    have hv_L2 : Tendsto (fun j => eLpNorm (fun x => v j x - f x) 2 volume) atTop (𝓝 0) := by
      have hcongr : ∀ j, eLpNorm (fun x => v j x - f x) 2 volume =
          eLpNorm (fun x => truncFunc f' j x - f' x) 2 volume := fun j =>
        eLpNorm_congr_ae (hf'_ae.mono fun x hx => by simp [v, hx])
      simp_rw [hcongr]
      exact truncFunc_tendsto_L2 hf'_meas hf'_2
    have hweak_lim : TendstoWeakL1 (fun j => (T ((hv2 j).toLp (v j)) : (Fin n → ℝ) → ℂ)) (T_ext f) :=
      (hT_ext f hf1).2.2 v hv1 hv2 hsv hv_L1
    have hL2_lim : Tendsto (fun j => eLpNorm (fun x =>
        (T ((hv2 j).toLp (v j)) : (Fin n → ℝ) → ℂ) x -
        (T (hf2.toLp f) : (Fin n → ℝ) → ℂ) x) 2 volume) atTop (𝓝 0) := by
      have hbound : ∀ j, eLpNorm (fun x =>
          (T ((hv2 j).toLp (v j)) : (Fin n → ℝ) → ℂ) x -
          (T (hf2.toLp f) : (Fin n → ℝ) → ℂ) x) 2 volume ≤
          (C : ℝ≥0∞) * eLpNorm (fun x => v j x - f x) 2 volume := by
        intro j
        have hsub1 : (fun x => (T ((hv2 j).toLp (v j)) : (Fin n → ℝ) → ℂ) x -
            (T (hf2.toLp f) : (Fin n → ℝ) → ℂ) x) =ᵐ[volume]
            (T ((hv2 j).toLp (v j) - hf2.toLp f) : (Fin n → ℝ) → ℂ) := by
          rw [map_sub]
          exact (Lp.coeFn_sub (T ((hv2 j).toLp (v j))) (T (hf2.toLp f))).symm
        have hsub2 : (⇑((hv2 j).toLp (v j) - hf2.toLp f)) =ᵐ[volume]
            (fun x => v j x - f x) := by
          filter_upwards [Lp.coeFn_sub ((hv2 j).toLp (v j)) (hf2.toLp f),
            (hv2 j).coeFn_toLp, hf2.coeFn_toLp] with x hx1 hx2 hx3
          rw [hx1, Pi.sub_apply, hx2, hx3]
        rw [eLpNorm_congr_ae hsub1]
        calc eLpNorm (T ((hv2 j).toLp (v j) - hf2.toLp f)) 2 volume
            ≤ (C : ℝ≥0∞) * eLpNorm ((hv2 j).toLp (v j) - hf2.toLp f) 2 volume :=
              hstrong ((hv2 j).toLp (v j) - hf2.toLp f)
          _ = (C : ℝ≥0∞) * eLpNorm (fun x => v j x - f x) 2 volume := by
              rw [eLpNorm_congr_ae hsub2]
      have hC_tend : Tendsto (fun j => (C : ℝ≥0∞) * eLpNorm (fun x => v j x - f x) 2 volume)
          atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hv_L2 (Or.inr ENNReal.coe_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC_tend
        (fun _ => bot_le) hbound
    exact ae_eq_of_tendstoWeakL1_and_L2
      (fun j => Lp.aestronglyMeasurable (T ((hv2 j).toLp (v j))))
      (Lp.aestronglyMeasurable (T (hf2.toLp f))) hweak_lim hL2_lim
  · intro S hS f hf1
    obtain ⟨u, hu, hu_tend⟩ := denseDomain_dense_L1 f hf1
    have h1 := hS f hf1 u (fun j => (hu j).1) (fun j => (hu j).2.1) (fun j => (hu j).2.2) hu_tend
    have h2 := (hT_ext f hf1).2.2 u (fun j => (hu j).1) (fun j => (hu j).2.1)
      (fun j => (hu j).2.2) hu_tend
    exact tendstoWeakL1_unique h1 h2

end OMA.P_mo_243689

/-! ### Section 5: Main Theorem -/

open OMA.S_mo_243689 OMA.P_mo_243689 in
theorem OMA.solution : type_of% @OMA.S_mo_243689.main :=
  ⟨fun _ g hg hc => weakL1_complete g hg hc,
   fun _ f hf => denseDomain_dense_L1 f hf,
   fun _ C T hstrong hweak => operator_extension C T hstrong hweak⟩
