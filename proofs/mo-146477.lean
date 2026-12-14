import OMAStatements.S_mo_146477
import Mathlib

open Filter Topology MeasureTheory OMA.S_mo_146477

private abbrev H := ↥(lp (fun _ : ℕ => ℝ) 2)

private noncomputable def e (n : ℕ) : H := lp.single 2 n 1

private lemma pet (x : H) : HasPettisIntegral (Measure.dirac ()) (fun _ => x) x := by
  refine ⟨fun _ => integrable_const _, fun A _ => ⟨(Measure.dirac ()).real A • x, fun f => ?_⟩, fun f => ?_⟩ <;> simp [integral_const, Measure.real, measureReal_def]

private noncomputable def a (n : ℕ) : H := (n+1 : ℝ) • e n

private noncomputable def d : ℕ → H | 0 => a 0 | n+1 => a (n+1) - a n

private lemma avg (n : ℕ) : cesaroAvg d n = e n := by
  have hs : ∑ i ∈ Finset.range (n+1), d i = a n := by
    induction n with
    | zero => simp [d]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [d]
  rw [cesaroAvg, hs, a, inv_smul_smul₀] <;> positivity

private lemma orth : Orthonormal ℝ e := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j <;> simp [e, lp.inner_single_left, lp.single_apply, Pi.single_apply, h, eq_comm] at *
  all_goals grind [Pi.single_apply]

private lemma weak (f : H →L[ℝ] ℝ) : Tendsto (fun n => f (e n)) atTop (𝓝 0) := by
  let x := (InnerProductSpace.toDual ℝ H).symm f
  have hx := orth.inner_products_summable x
  have ht := hx.tendsto_atTop_zero
  have hf : f = InnerProductSpace.toDual ℝ H x := by simp [x]
  rw [hf]
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, real_inner_comm x] using ht.sqrt

private lemma cm (σ : Equiv.Perm ℕ) : Tendsto (cesaroAvg (fun n => e (σ n))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ho := orth.comp σ σ.injective
  simp only [cesaroAvg, norm_smul]
  convert (tendsto_one_div_add_atTop_nhds_zero_nat.sqrt) using 1
  funext N
  have hi := orthonormal_iff_ite.mp ho
  have hs : ‖∑ i ∈ Finset.range (N+1), e (σ i)‖ ^ 2 = (N+1 : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
    change (∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1), inner ℝ ((e ∘ σ) i) ((e ∘ σ) j)) = _
    simp only [hi]
    simp
    rw [Finset.filter_true_of_mem (fun _ h => Nat.le_of_lt_succ (Finset.mem_range.mp h))]
    simp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one, ← hs, Real.sqrt_sq (norm_nonneg _)]
  have hp : 0 < ‖∑ i ∈ Finset.range (N+1), e (σ i)‖ := by nlinarith [norm_nonneg (∑ i ∈ Finset.range (N+1), e (σ i)), Nat.cast_nonneg (α := ℝ) N]
  field_simp <;> ring
  all_goals simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146477.main) := by
  intro h
  have sep : DualSeparatesPoints H := by
    intro x y he
    have hh := he (InnerProductSpace.toDual ℝ H (x-y))
    have hz := sub_eq_zero.mpr hh
    rw [← map_sub] at hz
    change inner ℝ (x-y) (x-y) = 0 at hz
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have hh := h Unit (Measure.dirac ()) H sep (fun n _ => d n) d 0 (fun n => pet _) (fun n => pet _) (by simpa only [avg] using cm) (by simpa only [avg, map_zero] using weak)
  simp only [avg] at hh
  rw [tendsto_zero_iff_norm_tendsto_zero] at hh
  simp only [orth.1] at hh
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)
