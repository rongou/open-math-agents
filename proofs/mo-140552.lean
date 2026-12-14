import OMAStatements.S_mo_140552
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_140552

open MeasureTheory

private lemma integral_Ioo_one (R : ℝ) (hR : 0 < R) :
    ∫ _t in Set.Ioo (-R) R, (1 : ℝ) = 2 * R := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma integral_Ioo_sq (R : ℝ) (hR : 0 < R) :
    ∫ t in Set.Ioo (-R) R, t ^ 2 = 2 * R ^ 3 / 3 := by
  have h1 : ∫ t in Set.Ioo (-R) R, t ^ 2 = ∫ t in Set.Ioc (-R) R, t ^ 2 :=
    setIntegral_congr_set Ioo_ae_eq_Ioc
  rw [h1, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hderiv : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    intro x _
    simpa using hasDerivAt_pow 3 x
  have hcont : ContinuousOn (fun t : ℝ => (3 : ℝ) * t ^ 2) (Set.uIcc (-R) R) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at h3
  linarith

private lemma integral_cube_const {N : ℕ} (R : ℝ) (hR : 0 < R) (a : ℝ) :
    ∫ _x in Set.univ.pi (fun _ : Fin N => Set.Ioo (-R) R), a = a * (2 * R) ^ N := by
  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  change (Measure.pi (fun _ : Fin N => (volume : Measure ℝ))
    (Set.univ.pi (fun _ : Fin N => Set.Ioo (-R) R))).toReal * a = a * (2 * R) ^ N
  rw [Measure.pi_pi]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma integral_cube_coord_sq {N : ℕ} (R : ℝ) (hR : 0 < R) (k : Fin N) :
    ∫ x in Set.univ.pi (fun _ : Fin N => Set.Ioo (-R) R), (x k) ^ 2 =
      (R ^ 2 / 3) * (2 * R) ^ N := by
  have hmeas : MeasurableSet (Set.univ.pi (fun _ : Fin N => Set.Ioo (-R) R)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  rw [← integral_indicator hmeas]
  let f : Fin N → ℝ → ℝ := fun j t =>
    if j = k then Set.indicator (Set.Ioo (-R) R) (fun s => s ^ 2) t
    else Set.indicator (Set.Ioo (-R) R) (fun _ => (1 : ℝ)) t
  have hind : Set.indicator (Set.univ.pi (fun _ : Fin N => Set.Ioo (-R) R))
      (fun x : Fin N → ℝ => (x k) ^ 2) = fun x => ∏ j : Fin N, f j (x j) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi (fun _ : Fin N => Set.Ioo (-R) R)
    · rw [Set.indicator_of_mem hx]
      have hprod : ∏ j : Fin N, f j (x j) = ∏ j : Fin N, (if j = k then (x k) ^ 2 else 1) := by
        apply Finset.prod_congr rfl
        intro j _
        have hxj : x j ∈ Set.Ioo (-R) R := hx j (Set.mem_univ j)
        by_cases hjk : j = k
        · subst hjk; simp [f, Set.indicator_of_mem hxj]
        · simp [f, hjk, Set.indicator_of_mem hxj]
      rw [hprod, Finset.prod_ite_eq' Finset.univ k (fun _ => (x k) ^ 2)]
      simp
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨j₀, hj₀⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j₀)
      by_cases hjk : j₀ = k
      · subst hjk; simp [f, Set.indicator_of_notMem hj₀]
      · simp [f, hjk, Set.indicator_of_notMem hj₀]
  rw [hind, integral_fintype_prod_volume_eq_prod]
  have hprod_eval : ∏ j : Fin N, ∫ t : ℝ, f j t =
      ∏ j : Fin N, (if j = k then 2 * R ^ 3 / 3 else 2 * R) := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hjk : j = k
    · simp only [f, hjk, ↓reduceIte, integral_indicator measurableSet_Ioo]
      exact integral_Ioo_sq R hR
    · simp only [f, hjk, ↓reduceIte, integral_indicator measurableSet_Ioo]
      exact integral_Ioo_one R hR
  rw [hprod_eval]
  have hsplit : ∏ j : Fin N, (if j = k then 2 * R ^ 3 / 3 else 2 * R) =
      (2 * R ^ 3 / 3) * (2 * R) ^ (N - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    congr 1
    have hrest : ∏ j ∈ Finset.univ.erase k, (if j = k then 2 * R ^ 3 / 3 else 2 * R) =
        ∏ _j ∈ Finset.univ.erase k, (2 * R) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  rw [hsplit]
  have hN : 1 ≤ N := Fin.pos k
  have hpow : (2 * R) ^ N = (2 * R) * (2 * R) ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  ring

end OMA.P_mo_140552

theorem OMA.solution : type_of% @OMA.S_mo_140552.main := by
  open MeasureTheory in
  intro N R c hN hR
  dsimp only
  intro hKorn
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congr_arg Fin.val h
    simp [i0, i1] at this
  let v : (Fin N → ℝ) → (Fin N → ℝ) := fun x i =>
    if i = i0 then -x i1 else if i = i1 then x i0 else 0
  have hv_diff : Differentiable ℝ v := by
    rw [differentiable_pi]
    intro i
    by_cases h0 : i = i0
    · simp only [v, h0, ↓reduceIte]
      exact (differentiable_apply i1).neg
    · by_cases h1 : i = i1
      · simp only [v, h1, ↓reduceIte]
        exact differentiable_apply i0
      · simp only [v, h0, h1, ↓reduceIte]
        exact differentiable_const 0
  have hspec := hKorn v hv_diff
  let Ω : Set (Fin N → ℝ) := Set.univ.pi (fun _ => Set.Ioo (-R) R)
  have hdv : ∀ x i j,
      deriv (fun t => v (Function.update x j t) i) (x j) =
        if i = i0 ∧ j = i1 then -1 else if i = i1 ∧ j = i0 then 1 else 0 := by
    intro x i j
    by_cases hi0 : i = i0
    · subst hi0
      by_cases hj1 : j = i1
      · subst hj1
        have hfun : (fun t => v (Function.update x i1 t) i0) = fun t => -t := by
          ext t; simp [v]
        rw [hfun]
        simp
      · have hfun : (fun t => v (Function.update x j t) i0) = fun _ => -x i1 := by
          ext t; simp [v, Function.update_of_ne (Ne.symm hj1)]
        rw [hfun, deriv_const]
        simp [hj1, h01]
    · by_cases hi1 : i = i1
      · subst hi1
        by_cases hj0 : j = i0
        · subst hj0
          have hfun : (fun t => v (Function.update x i0 t) i1) = fun t => t := by
            ext t; simp [v, h01.symm]
          rw [hfun]
          simp [hi0]
        · have hfun : (fun t => v (Function.update x j t) i1) = fun _ => x i0 := by
            ext t; simp [v, h01.symm, Function.update_of_ne (Ne.symm hj0)]
          rw [hfun, deriv_const]
          simp [hj0, h01.symm]
      · have hfun : (fun t => v (Function.update x j t) i) = fun _ => 0 := by
          ext t; simp [v, hi0, hi1]
        rw [hfun, deriv_const]
        simp [hi0, hi1]
  have hsym : ∀ x,
      ∑ i : Fin N, ∑ j : Fin N,
        ((deriv (fun t => v (Function.update x j t) i) (x j) +
          deriv (fun t => v (Function.update x i t) j) (x i)) / 2) ^ 2 = 0 := by
    intro x
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [hdv x i j, hdv x j i]
    by_cases h1 : i = i0 ∧ j = i1
    · rcases h1 with ⟨rfl, rfl⟩
      simp [h01, h01.symm]
    · by_cases h2 : i = i1 ∧ j = i0
      · rcases h2 with ⟨rfl, rfl⟩
        simp [h01, h01.symm]
      · have h1' : ¬ (j = i1 ∧ i = i0) := fun h => h1 ⟨h.2, h.1⟩
        have h2' : ¬ (j = i0 ∧ i = i1) := fun h => h2 ⟨h.2, h.1⟩
        simp [h1, h2, h1', h2']
  have hgrad : ∀ x,
      ∑ i : Fin N, ∑ j : Fin N,
        (deriv (fun t => v (Function.update x j t) i) (x j)) ^ 2 = 2 := by
    intro x
    simp_rw [hdv x]
    have hinner : ∀ i : Fin N,
        ∑ j : Fin N, (if i = i0 ∧ j = i1 then (-1 : ℝ) else if i = i1 ∧ j = i0 then 1 else 0) ^ 2 =
          if i = i0 then 1 else if i = i1 then 1 else 0 := by
      intro i
      by_cases hi0 : i = i0
      · subst hi0
        simp only [true_and, h01, false_and, ↓reduceIte]
        rw [Finset.sum_eq_single i1]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ i1) h
      · by_cases hi1 : i = i1
        · subst hi1
          simp only [hi0, false_and, true_and, ↓reduceIte]
          rw [Finset.sum_eq_single i0]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i0) h
        · simp [hi0, hi1]
    simp_rw [hinner]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    simp only [h01.symm, ↓reduceIte]
    have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1,
        (if x = i0 then (1 : ℝ) else if x = i1 then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj1 : j ≠ i1 := Finset.ne_of_mem_erase hj
      have hj0 : j ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp [hj0, hj1]
    rw [hrest]
    norm_num
  have hv_sq : ∀ x, ∑ i : Fin N, (v x i) ^ 2 = (x i1) ^ 2 + (x i0) ^ 2 := by
    intro x
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (v x i) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj1 : j ≠ i1 := Finset.ne_of_mem_erase hj
      have hj0 : j ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp [v, hj0, hj1]
    rw [hrest]
    simp [v, h01.symm]
  have hint_sym : ∫ x in Ω, ∑ i : Fin N, ∑ j : Fin N,
      ((deriv (fun t => v (Function.update x j t) i) (x j) +
        deriv (fun t => v (Function.update x i t) j) (x i)) / 2) ^ 2 = 0 := by
    simp_rw [hsym]
    simp
  have hint_grad : ∫ x in Ω, ∑ i : Fin N, ∑ j : Fin N,
      (deriv (fun t => v (Function.update x j t) i) (x j)) ^ 2 = 2 * (2 * R) ^ N := by
    simp_rw [hgrad]
    exact OMA.P_mo_140552.integral_cube_const R hR 2
  have hint_v : ∫ x in Ω, ∑ i : Fin N, (v x i) ^ 2 = (2 * R ^ 2 / 3) * (2 * R) ^ N := by
    simp_rw [hv_sq]
    have hcont : ∀ k : Fin N, IntegrableOn (fun x : Fin N → ℝ => (x k) ^ 2) Ω := by
      intro k
      have hsub : Ω ⊆ Set.univ.pi (fun _ : Fin N => Set.Icc (-R) R) :=
        Set.pi_mono (fun _ _ => Set.Ioo_subset_Icc_self)
      have hcomp : IsCompact (Set.univ.pi (fun _ : Fin N => Set.Icc (-R) R)) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hcont_fn : Continuous (fun x : Fin N → ℝ => (x k) ^ 2) :=
        (continuous_apply k).pow 2
      exact (hcont_fn.continuousOn.integrableOn_compact hcomp).mono_set hsub
    rw [integral_add (hcont i1) (hcont i0),
      OMA.P_mo_140552.integral_cube_coord_sq R hR i1,
      OMA.P_mo_140552.integral_cube_coord_sq R hR i0]
    ring
  rw [hint_sym, hint_grad, hint_v, zero_add] at hspec
  have hvol_pos : 0 < (2 * R) ^ N := by positivity
  have hden_pos : 0 < R ^ 2 + 3 := by positivity
  have hcancel : c * (2 * R ^ 2 / 3 + 2) ≤ 2 * R ^ 2 / 3 := by
    have h1 : (2 * R ^ 2 / 3) * (2 * R) ^ N + 2 * (2 * R) ^ N =
        (2 * R ^ 2 / 3 + 2) * (2 * R) ^ N := by ring
    rw [h1, ← mul_assoc] at hspec
    exact le_of_mul_le_mul_right hspec hvol_pos
  rw [le_div_iff₀ hden_pos]
  nlinarith
