import OMAReductions.R_mo_153420_R1
import Mathlib

-- Problem: mo-153420
-- Upstream: https://mathoverflow.net/questions/153420
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


namespace OMA.Aux_mo_153420
open OMA.S_mo_153420 MeasureTheory Set Filter
open scoped Interval NNReal ENNReal BigOperators Topology

private theorem denom_ne (x : ℝ) : 1 + (x : ℂ)^2 ≠ 0 := by
  have h : (0 : ℝ) < 1 + x^2 := by positivity
  exact_mod_cast h.ne'

private theorem matrix_cont (a : ℂ) (b : ℝ) (z : ℂ) :
    Continuous (S_mo_153420.matrix a b z) := by
  unfold S_mo_153420.matrix
  refine (ContinuousLinearMap.prodₗᵢ ℂ :
    ((V →L[ℝ] ℂ) × (V →L[ℝ] ℂ)) ≃ₗᵢ[ℂ] (V →L[ℝ] V)).continuous.comp
      (continuous_const.prodMk ?_)
  exact ((continuous_const.mul (Complex.continuous_ofReal.pow 2) |>.sub continuous_const).div
    (continuous_const.add (Complex.continuous_ofReal.pow 2)) denom_ne |>.smul continuous_const).add
    ((continuous_const.mul Complex.continuous_ofReal).div
      (continuous_const.add (Complex.continuous_ofReal.pow 2)) denom_ne |>.smul continuous_const)

private theorem term_hasDeriv (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (v : V) :
    ∀ n, Continuous (term A v n) ∧
      ∀ x, HasDerivAt (term A v (n+1)) (A x (term A v n x)) x := by
  have step (n : ℕ) (hn : Continuous (term A v n)) (x : ℝ) :
      HasDerivAt (term A v (n+1)) (A x (term A v n x)) x := by
    have hc : Continuous (fun t => A t (term A v n t)) := hA.clm_apply hn
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  intro n
  induction n with
  | zero => exact ⟨continuous_const, step 0 continuous_const⟩
  | succ n ih =>
    have hc : Continuous (term A v (n+1)) :=
      continuous_iff_continuousAt.mpr fun x => (ih.2 x).continuousAt
    exact ⟨hc, step (n+1) hc⟩

private theorem bound_on (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |x| ≤ R → ‖A x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.image hA.norm).bddAbove
  exact ⟨max K 0, le_max_right _ _, fun x hx =>
    (hK ⟨x, abs_le.mp hx, rfl⟩).trans (le_max_left _ _)⟩

-- The absolute endpoint handles intervals on either side of the origin.
private theorem term_bound {A : ℝ → V →L[ℝ] V} (hA : Continuous A) (v : V)
    {R K : ℝ} (hK : 0 ≤ K) (hAR : ∀ x, |x| ≤ R → ‖A x‖ ≤ K) :
    ∀ n x, |x| ≤ R → ‖term A v n x‖ ≤ ‖v‖ * K^n / n.factorial * |x|^n := by
  intro n
  induction n with
  | zero => simp [term]
  | succ n ih =>
    intro x hx
    rw [term]
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    have hc := (hA.clm_apply (term_hasDeriv A hA v n).1).norm
    have hm : Continuous (fun t : ℝ => (K * (‖v‖ * K^n / n.factorial)) * |t|^n) := by
      fun_prop
    calc
      _ ≤ ∫ t in Ι (0 : ℝ) x, (K * (‖v‖ * K^n / n.factorial)) * |t|^n := by
        apply setIntegral_mono_on ((hc.intervalIntegrable 0 x).def')
          ((hm.intervalIntegrable 0 x).def') measurableSet_uIoc
        intro t ht
        have ht' : |t| ≤ R := by
          have hm := uIoc_subset_uIcc ht
          rcases le_total 0 x with h | h
          · rw [uIcc_of_le h] at hm
            exact by simpa only [abs_of_nonneg hm.1] using hm.2.trans (by simpa [abs_of_nonneg h] using hx)
          · rw [uIcc_of_ge h] at hm
            rw [abs_of_nonpos hm.2]
            exact (neg_le_neg hm.1).trans (by simpa [abs_of_nonpos h] using hx)
        calc
          _ ≤ ‖A t‖ * ‖term A v n t‖ := (A t).le_opNorm _
          _ ≤ K * (‖v‖ * K^n / n.factorial * |t|^n) :=
            mul_le_mul (hAR t ht') (ih t ht') (norm_nonneg _) hK
          _ = _ := by ring
      _ = _ := by
        rw [integral_const_mul]
        have hi : (∫ t in Ι (0 : ℝ) x, |t|^n) = |x|^(n+1) / (n+1 : ℝ) := by
          simpa only [sub_zero, Nat.cast_succ] using
            (integral_pow_abs_sub_uIoc (a := 0) (b := x) (n := n))
        rw [hi, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ K]
        simp only [div_eq_mul_inv, mul_inv]
        ring

private theorem series_bound {A : ℝ → V →L[ℝ] V} (hA : Continuous A) (v : V)
    {R K : ℝ} (hK : 0 ≤ K) (hAR : ∀ x, |x| ≤ R → ‖A x‖ ≤ K)
    (n : ℕ) (x : ℝ) (hx : |x| ≤ R) :
    ‖term A v n x‖ ≤ ‖v‖ * ((K * R)^n / n.factorial) := by
  refine (term_bound hA v hK hAR n x hx).trans ?_
  rw [mul_pow]
  calc
    _ ≤ ‖v‖ * K^n / n.factorial * R^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)
    _ = _ := by ring

private theorem series_local {A : ℝ → V →L[ℝ] V} (hA : Continuous A) (v : V)
    {R : ℝ} (_hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ m x, |x| ≤ R → ‖∑ n ∈ Finset.range m, term A v n x‖ ≤ C) ∧
      (∀ x, |x| ≤ R → Summable (fun n => term A v n x)) ∧
      TendstoUniformlyOn (fun m x => ∑ n ∈ Finset.range m, A x (term A v n x))
        (fun x => A x (wave A v x)) atTop {x | |x| ≤ R} := by
  obtain ⟨K, hK, hAR⟩ := bound_on A hA R
  let c (n : ℕ) : ℝ := ‖v‖ * ((K * R)^n / n.factorial)
  have hc : Summable c := (Real.summable_pow_div_factorial (K * R)).mul_left _
  have hn (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  have hb := series_bound hA v hK hAR
  have hs (x : ℝ) (hx : |x| ≤ R) : Summable (fun n => term A v n x) :=
    .of_norm_bounded hc (fun n => hb n x hx)
  refine ⟨∑' n, c n, tsum_nonneg hn, ?_, hs, ?_⟩
  · intro m x hx
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hb n x hx).trans
      (hc.sum_le_tsum _ (fun n _ => hn n)))
  have ht := tendstoUniformlyOn_tsum_nat (f := fun n x => A x (term A v n x)) (s := {x | |x| ≤ R})
    (hc.mul_left K) (fun n x hx => ((A x).le_opNorm _).trans
      (mul_le_mul (hAR x hx) (hb n x hx) (norm_nonneg _) hK))
  refine ht.congr_right ?_
  intro x hx
  exact ((A x).map_tsum (hs x hx)).symm

private theorem wave_deriv {A : ℝ → V →L[ℝ] V} (hA : Continuous A) (v : V) (x : ℝ) :
    HasDerivAt (wave A v) (A x (wave A v x)) x := by
  let R := |x| + 1
  obtain ⟨_, _, _, hs, ht⟩ := series_local hA v (R := R) (by dsimp [R]; positivity)
  have hx : x ∈ Ioo (-R) R := by
    apply abs_lt.mp
    dsimp [R]
    linarith
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun m y =>
    v + ∑ n ∈ Finset.range m, term A v (n+1) y) isOpen_Ioo
    (ht.mono fun y hy => abs_le.mpr ⟨hy.1.le, hy.2.le⟩) (Eventually.of_forall ?_) ?_ hx
  · intro m y _
    have hd := HasDerivAt.fun_sum (u := Finset.range m) (fun n _ => (term_hasDeriv A hA v n).2 y)
    simpa using hd.const_add v
  · intro y hy
    have hl := (hs y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)).hasSum.tendsto_sum_nat
    have hshift : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
    simpa only [Function.comp_def, Finset.sum_range_succ', term, add_comm, wave] using hl.comp hshift

private theorem wave_zero (A : ℝ → V →L[ℝ] V) (v : V) :
    wave A v 0 = v := by
  unfold wave
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact intervalIntegral.integral_same

private theorem trajectory_unique {A : ℝ → V →L[ℝ] V} (hA : Continuous A) {u v : ℝ → V}
    (hu : ∀ x, HasDerivAt u (A x (u x)) x)
    (hv : ∀ x, HasDerivAt v (A x (v x)) x) (h0 : u 0 = v 0) : u = v := by
  let d := u - v
  have hd (x : ℝ) : HasDerivAt d (A x (d x)) x := by
    simpa only [d, Pi.sub_apply, map_sub] using (hu x).sub (hv x)
  have hc : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hz : d 0 = 0 := sub_eq_zero.mpr h0
  funext x
  apply sub_eq_zero.mp
  change d x = 0
  obtain ⟨K, _, hK⟩ := bound_on A hA |x|
  rcases le_total 0 x with hx | hx
  · refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) hc.continuousOn
      (fun t _ => (hd t).hasDerivWithinAt) hz ?_ x ⟨hx, le_rfl⟩
    intro t ht
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hK t (by simpa [abs_of_nonneg ht.1, abs_of_nonneg hx] using ht.2.le)) (norm_nonneg _))
  · have hrefl (t : ℝ) :
        HasDerivAt (fun y : ℝ => d (-y)) (-(A (-t) (d (-t)))) t := by
      simpa only [neg_smul, one_smul, Function.comp_def] using
        (hd (-t)).scomp t (hasDerivAt_id t).neg
    have hh := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (a := 0) (b := -x) (K := K) (hc.comp continuous_neg).continuousOn
      (fun t _ => (hrefl t).hasDerivWithinAt) (by simpa only [Function.comp_def, neg_zero] using hz) ?_ (-x)
      ⟨neg_nonneg.mpr hx, le_rfl⟩
    · simpa only [Function.comp_def, neg_neg] using hh
    · intro t ht
      rw [norm_neg]
      exact ((A (-t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hK (-t) (by simpa [abs_of_nonneg ht.1, abs_of_nonpos hx] using ht.2.le)) (norm_nonneg _))

private noncomputable abbrev mat := S_mo_153420.matrix

private theorem mat_apply (a : ℂ) (b : ℝ) (z : ℂ) (x : ℝ) (v : V) :
    mat a b z x v =
      (v.2, (((b : ℂ) * x^2 - z) / (1 + (x : ℂ)^2)) * v.1 +
        ((a * x) / (1 + (x : ℂ)^2)) * v.2) := rfl

private theorem solves_iff_system {a : ℂ} {b : ℝ} {z : ℂ} {f : ℝ → ℂ} :
    solves a b z f ↔ ∀ x, HasDerivAt (fun t => (f t, deriv f t))
      (mat a b z x (f x, deriv f x)) x := by
  constructor
  · rintro ⟨hf, hd, heq⟩ x
    have h := (hf x).hasDerivAt.prodMk (hd x).hasDerivAt
    rw [mat_apply]
    have h₂ : deriv (deriv f) x = (((b : ℂ) * x^2 - z) / (1 + (x : ℂ)^2)) * f x +
        ((a * x) / (1 + (x : ℂ)^2)) * deriv f x := by
      have hh := heq x
      field_simp [denom_ne]
      linear_combination -hh
    rw [← h₂]
    exact h
  · intro h
    have hf (x : ℝ) : HasDerivAt f (deriv f x) x :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (h x)
    have hd (x : ℝ) := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (h x)
    refine ⟨fun x => (hf x).differentiableAt, fun x => (hd x).differentiableAt, ?_⟩
    intro x
    have he := (hd x).deriv
    change deriv (deriv f) x = (mat a b z x (f x, deriv f x)).2 at he
    rw [he, mat_apply]
    dsimp only
    field_simp [denom_ne]
    ring

private noncomputable def fundamental (a : ℂ) (b : ℝ) (z : ℂ) (v : V) (x : ℝ) : ℂ :=
  (wave (mat a b z) v x).1

private theorem fundamental_spec (a : ℂ) (b : ℝ) (z : ℂ) (v : V) :
    solves a b z (fundamental a b z v) ∧
      (fundamental a b z v 0, deriv (fundamental a b z v) 0) = v := by
  let w := wave (mat a b z) v
  have h (x : ℝ) : HasDerivAt w (mat a b z x (w x)) x := wave_deriv (matrix_cont a b z) v x
  have hd (x : ℝ) : HasDerivAt (fundamental a b z v) (w x).2 x :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (h x)
  have he (x : ℝ) : (fundamental a b z v x, deriv (fundamental a b z v) x) = w x := by
    rw [(hd x).deriv]
    rfl
  refine ⟨solves_iff_system.mpr ?_, (he 0).trans (wave_zero (mat a b z) v)⟩
  intro x
  simpa only [he] using h x

private theorem solves_unique {a : ℂ} {b : ℝ} {z : ℂ} {f g : ℝ → ℂ}
    (hf : solves a b z f) (hg : solves a b z g)
    (h0 : (f 0, deriv f 0) = (g 0, deriv g 0)) : f = g := by
  have he := trajectory_unique (matrix_cont a b z)
    (solves_iff_system.mp hf) (solves_iff_system.mp hg) h0
  exact funext fun x => congrArg Prod.fst (congrFun he x)

private def cell (k : ℤ) : Set ℝ := Ico (k : ℝ) (k + 1)

-- The integer cells partition the real line.
private theorem cell_disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
  intro i j hij
  have aux (i j : ℤ) (hij : i < j) : Disjoint (cell i) (cell j) := by
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    have h : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
    exact (hi.2.trans_le (h.trans hj.1)).false
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h
  · exact (aux j i h).symm

private theorem integrable_iff_cell_bound {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ x, 0 ≤ g x) :
    Integrable g volume ↔ ∃ B : ℝ, ∀ s : Finset ℤ, ∑ k ∈ s, (∫ x in cell k, g x) ≤ B := by
  let c (k : ℤ) := ∫ x in cell k, g x
  have hn (k : ℤ) : 0 ≤ c k := integral_nonneg hg
  have hi (k : ℤ) : IntegrableOn g (cell k) volume :=
    hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have he (k : ℤ) : ENNReal.ofReal (c k) = ∫⁻ x in cell k, ENNReal.ofReal (g x) :=
    ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall hg)
  have he' : (∫⁻ x : ℝ, ENNReal.ofReal (g x)) = ∑' k, ENNReal.ofReal (c k) := by
    simp_rw [he]
    rw [← lintegral_iUnion (s := cell) (fun _ => measurableSet_Ico) cell_disjoint]
    simp only [cell, iUnion_Ico_intCast, Measure.restrict_univ]
  rw [Integrable, hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg), he']
  let C := ∑' k, ENNReal.ofReal (c k)
  change (_ ∧ C < ∞) ↔ _
  have hs (s : Finset ℤ) : ENNReal.ofReal (∑ k ∈ s, c k) = ∑ k ∈ s, ENNReal.ofReal (c k) :=
    ENNReal.ofReal_sum_of_nonneg (fun k _ => hn k)
  constructor
  · rintro ⟨_, hC⟩
    refine ⟨C.toReal, fun s => ?_⟩
    have hh := ENNReal.sum_le_tsum (f := fun k => ENNReal.ofReal (c k)) s
    change (∑ k ∈ s, ENNReal.ofReal (c k)) ≤ C at hh
    rw [← hs, ← ENNReal.ofReal_toReal hC.ne] at hh
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hh
  · rintro ⟨B, hB⟩
    refine ⟨hc.aestronglyMeasurable, lt_of_le_of_lt (b := ENNReal.ofReal B) ?_ ENNReal.ofReal_lt_top⟩
    change (∑' k, ENNReal.ofReal (c k)) ≤ ENNReal.ofReal B
    rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le fun s => (hs s).symm.le.trans (ENNReal.ofReal_le_ofReal (hB s))

private theorem mass_limit {A : ℝ → V →L[ℝ] V} (hA : Continuous A) {p : ℝ} (hp : 0 ≤ p)
    (v : V) (k : ℤ) :
    Tendsto (mass A p v k) atTop (𝓝 (∫ x in cell k, ‖(wave A v x).1‖ ^ p)) := by
  let R := |(k : ℝ)| + 1
  obtain ⟨C, hC, hsum, hs, _⟩ := series_local hA v (R := R) (by dsimp [R]; positivity)
  have hR : ∀ x ∈ cell k, |x| ≤ R := by
    intro x hx
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := le_abs_self (-(k : ℝ))
      rw [abs_neg] at h
      have hl := hx.1
      dsimp [R]
      linarith
    · have h := le_abs_self (k : ℝ)
      have hu := hx.2
      dsimp [R]
      linarith
  apply tendsto_integral_of_dominated_convergence (fun _ => C ^ p)
  · intro m
    apply Continuous.aestronglyMeasurable
    exact ((continuous_finsetSum _ (fun n _ => (term_hasDeriv A hA v n).1)).fst.norm).rpow_const
      (fun _ => Or.inr hp)
  · exact (continuous_const.integrableOn_Icc (a := (k : ℝ)) (b := (k : ℝ) + 1)).mono_set
      Ico_subset_Icc_self
  · intro m
    filter_upwards [ae_restrict_mem (μ := volume) (s := cell k) measurableSet_Ico] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp
    exact (norm_fst_le (∑ n ∈ Finset.range m, term A v n x)).trans (hsum m x (hR x hx))
  · filter_upwards [ae_restrict_mem (μ := volume) (s := cell k) measurableSet_Ico] with x hx
    have ht := (hs x (hR x hx)).hasSum.tendsto_sum_nat
    exact (continuous_fst.continuousAt.tendsto.comp ht).norm.rpow_const (Or.inr hp)

private theorem test_iff_memLp {A : ℝ → V →L[ℝ] V} (hA : Continuous A) {p : ℝ} (hp : 0 < p) (v : V) :
    test A p v ↔ MemLp (fun x => (wave A v x).1) (ENNReal.ofReal p) volume := by
  have hc : Continuous (fun x => (wave A v x).1) :=
    (continuous_iff_continuousAt.mpr fun x => (wave_deriv hA v x).continuousAt).fst
  rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,
    integrable_iff_cell_bound (hc.norm.rpow_const fun _ => Or.inr hp.le)
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  have ht (s : Finset ℤ) : Tendsto (fun m => ∑ k ∈ s, mass A p v k m) atTop
      (𝓝 (∑ k ∈ s, ∫ x in cell k, ‖(wave A v x).1‖ ^ p)) :=
    tendsto_finsetSum _ (fun k _ => mass_limit hA hp.le v k)
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B, fun s => le_of_tendsto (ht s) (hB s)⟩
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun s => ?_⟩
    exact ((ht s).eventually (gt_mem_nhds (by linarith [hB s] : _ < B + 1))).mono
      (fun _ h => h.le)

private theorem solves_reflect {a : ℂ} {b : ℝ} {z : ℂ} {f : ℝ → ℂ} (hf : solves a b z f) :
    solves a b z (fun x => f (-x)) ∧
      deriv (fun x => f (-x)) 0 = -deriv f 0 := by
  have hd (x : ℝ) : HasDerivAt (fun t => f (-t)) (-deriv f (-x)) x := by
    simpa only [Function.comp_def, neg_smul, one_smul] using
      (hf.1 (-x)).hasDerivAt.scomp x (hasDerivAt_id x).neg
  have he : deriv (fun t => f (-t)) = fun x => -deriv f (-x) := funext fun x => (hd x).deriv
  have hd₂ (x : ℝ) : HasDerivAt (fun t => -deriv f (-t)) (deriv (deriv f) (-x)) x := by
    change HasDerivAt (-(fun t : ℝ => deriv f (-t))) (deriv (deriv f) (-x)) x
    simpa only [Function.comp_def, neg_smul, one_smul, neg_neg] using
      ((hf.2.1 (-x)).hasDerivAt.scomp x (hasDerivAt_id x).neg).neg
  refine ⟨⟨fun x => (hd x).differentiableAt, ?_, ?_⟩, by simp only [he, neg_zero]⟩
  · rw [he]
    exact fun x => (hd₂ x).differentiableAt
  · intro x
    rw [he, (hd₂ x).deriv]
    simpa only [Complex.ofReal_neg, neg_sq, mul_neg, neg_mul, neg_neg] using hf.2.2 (-x)

private theorem solves_combo {a : ℂ} {b : ℝ} {z : ℂ} {f g : ℝ → ℂ}
    (hf : solves a b z f) (hg : solves a b z g) (c d : ℂ) :
    solves a b z (c • f + d • g) ∧
      deriv (c • f + d • g) = c • deriv f + d • deriv g := by
  have hd (x : ℝ) : HasDerivAt (c • f + d • g) (c * deriv f x + d * deriv g x) x :=
    ((hf.1 x).hasDerivAt.const_smul c).add ((hg.1 x).hasDerivAt.const_smul d)
  have he : deriv (c • f + d • g) = c • deriv f + d • deriv g := funext fun x => (hd x).deriv
  have hd₂ (x : ℝ) : HasDerivAt (c • deriv f + d • deriv g)
      (c * deriv (deriv f) x + d * deriv (deriv g) x) x :=
    ((hf.2.1 x).hasDerivAt.const_smul c).add ((hg.2.1 x).hasDerivAt.const_smul d)
  refine ⟨⟨fun x => (hd x).differentiableAt, ?_, ?_⟩, he⟩
  · rw [he]
    exact fun x => (hd₂ x).differentiableAt
  · intro x
    rw [he, (hd₂ x).deriv]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination c * hf.2.2 x + d * hg.2.2 x

private theorem solves_zero (a : ℂ) (b : ℝ) (z : ℂ) : solves a b z 0 := by
  have h : deriv (0 : ℝ → ℂ) = 0 := by funext x; exact deriv_const x 0
  refine ⟨differentiable_const _, ?_, ?_⟩
  · rw [h]
    exact differentiable_const _
  · intro x
    simp [h]

private theorem admissible {a : ℂ} {b : ℝ} {z : ℂ} {p : ℝ} (hp : 0 < p) {f : ℝ → ℂ}
    (hf : solves a b z f) :
    MemLp f (ENNReal.ofReal p) volume ↔
      (f 0 ≠ 0 → test (mat a b z) p (1,0)) ∧
      (deriv f 0 ≠ 0 → test (mat a b z) p (0,1)) := by
  let e := fundamental a b z (1,0)
  let o := fundamental a b z (0,1)
  have ⟨he, he0⟩ : solves a b z e ∧ (e 0, deriv e 0) = (1,0) := fundamental_spec _ _ _ _
  have ⟨ho, ho0⟩ : solves a b z o ∧ (o 0, deriv o 0) = (0,1) := fundamental_spec _ _ _ _
  have he₁ : e 0 = 1 := congrArg Prod.fst he0
  have he₂ : deriv e 0 = 0 := congrArg Prod.snd he0
  have ho₁ : o 0 = 0 := congrArg Prod.fst ho0
  have ho₂ : deriv o 0 = 1 := congrArg Prod.snd ho0
  have hE : test (mat a b z) p (1,0) ↔ MemLp e (ENNReal.ofReal p) volume :=
    test_iff_memLp (matrix_cont a b z) hp _
  have hO : test (mat a b z) p (0,1) ↔ MemLp o (ENNReal.ofReal p) volume :=
    test_iff_memLp (matrix_cont a b z) hp _
  constructor
  · intro hm
    -- Reflection gives the normalized even and odd solutions when their initial data are nonzero.
    let r : ℝ → ℂ := fun x => f (-x)
    have ⟨hr, hr₂⟩ := solves_reflect hf
    have hr₁ : r 0 = f 0 := by simp [r]
    have hrm : MemLp r (ENNReal.ofReal p) volume :=
      hm.comp_measurePreserving (Measure.measurePreserving_neg volume)
    constructor
    · intro hf₁
      let c : ℂ := (2 * f 0)⁻¹
      have ⟨hs, hd⟩ := solves_combo hf hr c c
      have eq : c • f + c • r = e := by
        apply solves_unique hs he
        change ((c • f + c • r) 0, deriv (c • f + c • r) 0) = (e 0, deriv e 0)
        rw [hd, he₁, he₂]
        apply Prod.ext
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr₁]
          rw [← mul_add, ← two_mul]
          exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) hf₁)
        · simp [hr₂]
      apply hE.mpr
      rw [← eq]
      exact (hm.const_smul c).add (hrm.const_smul c)
    · intro hf₂
      let c : ℂ := (2 * deriv f 0)⁻¹
      have ⟨hs, hd⟩ := solves_combo hf hr c (-c)
      have eq : c • f + (-c) • r = o := by
        apply solves_unique hs ho
        change ((c • f + (-c) • r) 0, deriv (c • f + (-c) • r) 0) = (o 0, deriv o 0)
        rw [hd, ho₁, ho₂]
        apply Prod.ext
        · simp [hr₁]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr₂, mul_neg, neg_mul, neg_neg]
          rw [← mul_add, ← two_mul]
          exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) hf₂)
      apply hO.mpr
      rw [← eq]
      exact (hm.const_smul c).add (hrm.const_smul (-c))
  · rintro ⟨h₁, h₂⟩
    have ⟨hs, hd⟩ := solves_combo (f := e) (g := o) he ho (f 0) (deriv f 0)
    have eq : f 0 • e + deriv f 0 • o = f := by
      apply solves_unique hs hf
      rw [hd]
      simp [he₁, he₂, ho₁, ho₂]
    rw [← eq]
    apply MemLp.add
    · by_cases h : f 0 = 0
      · simp [h]
      · exact (hE.mp (h₁ h)).const_smul _
    · by_cases h : deriv f 0 = 0
      · simp [h]
      · exact (hO.mp (h₂ h)).const_smul _

end OMA.Aux_mo_153420

-- Step H3 of mo-153420.R1: the `L^p` criterion by uniform convergence on closed unit cells.
-- Same proof as the accepted `test_iff_memLp`, with `mass_limit` replaced by dominated convergence
-- (the uniform convergence gives an eventual uniform bound on each compact cell).
open OMA.Aux_mo_153420 OMA.S_mo_153420 MeasureTheory Set Filter Topology in
theorem OMA.solution : OMA.R_mo_153420_R1.H3 := by
  intro u f p hp hu hf hconv
  have hmass : ∀ k : ℤ, Tendsto (fun m : ℕ => ∫ x in Ico (k : ℝ) ((k : ℝ) + 1), ‖u m x‖ ^ p)
      atTop (𝓝 (∫ x in cell k, ‖f x‖ ^ p)) := by
    intro k
    show Tendsto (fun m : ℕ => ∫ x in Ico (k : ℝ) ((k : ℝ) + 1), ‖u m x‖ ^ p)
      atTop (𝓝 (∫ x in Ico (k : ℝ) ((k : ℝ) + 1), ‖f x‖ ^ p))
    have hU := hconv k
    obtain ⟨C0, hC0⟩ :=
      ((isCompact_Icc (a := (k : ℝ)) (b := (k : ℝ) + 1)).image hf.norm).bddAbove
    have hev : ∀ᶠ m in atTop, ∀ x ∈ Icc (k : ℝ) ((k : ℝ) + 1), ‖u m x‖ ≤ C0 + 1 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU 1 one_pos] with m hm x hx
      have h1 : ‖u m x - f x‖ < 1 := by
        rw [← dist_eq_norm, dist_comm]
        exact hm x hx
      have h2 : ‖f x‖ ≤ C0 := hC0 ⟨x, hx, rfl⟩
      have h3 : ‖u m x‖ ≤ ‖f x‖ + ‖u m x - f x‖ := by
        calc ‖u m x‖ = ‖f x + (u m x - f x)‖ := by congr 1; ring
          _ ≤ ‖f x‖ + ‖u m x - f x‖ := norm_add_le _ _
      linarith
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C0 + 1) ^ p)
      (Eventually.of_forall fun m => ?_) ?_ ?_ ?_
    · exact ((hu m).norm.rpow_const (fun _ => Or.inr hp.le)).aestronglyMeasurable
    · filter_upwards [hev] with m hm
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ico (k : ℝ) ((k : ℝ) + 1))
        measurableSet_Ico] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hm x (Ico_subset_Icc_self hx)) hp.le
    · exact (continuous_const.integrableOn_Icc (a := (k : ℝ)) (b := (k : ℝ) + 1)).mono_set
        Ico_subset_Icc_self
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ico (k : ℝ) ((k : ℝ) + 1))
        measurableSet_Ico] with x hx
      exact (hU.tendsto_at (Ico_subset_Icc_self hx)).norm.rpow_const (Or.inr hp.le)
  have ht (s : Finset ℤ) : Tendsto
      (fun m : ℕ => ∑ k ∈ s, ∫ x in Ico (k : ℝ) ((k : ℝ) + 1), ‖u m x‖ ^ p) atTop
      (𝓝 (∑ k ∈ s, ∫ x in cell k, ‖f x‖ ^ p)) :=
    tendsto_finsetSum _ (fun k _ => hmass k)
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,
    integrable_iff_cell_bound (hf.norm.rpow_const fun _ => Or.inr hp.le)
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun s => ?_⟩
    exact ((ht s).eventually (gt_mem_nhds (by linarith [hB s] : _ < B + 1))).mono
      (fun _ h => h.le)
  · rintro ⟨B, hB⟩
    exact ⟨B, fun s => le_of_tendsto (ht s) (hB s)⟩
