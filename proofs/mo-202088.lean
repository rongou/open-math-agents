import OMAStatements.S_mo_202088
import Mathlib.Algebra.Module.ZLattice.Summable

/-
The crux is the Schwartz atom decomposition.
∀ (d : ℕ) (I : Finset (ℕ × ℕ)),
  ∃ (g : ℕ → TestFunctions d) (b : ℕ → TestFunctions d →ₗ[ℝ] ℝ)
    (J : Finset (ℕ × ℕ)) (w : ℕ → ℝ),
    Summable (fun n => (I.sup (schwartzFamily d)) (g n)) ∧
    Summable w ∧ (∀ n : ℕ, 0 ≤ w n) ∧
    (∀ (n : ℕ) (x : TestFunctions d), ‖b n x‖ ≤ w n * (J.sup (schwartzFamily d)) x) ∧
    (∀ (x : TestFunctions d) (k l : ℕ),
      Summable fun n => SchwartzMap.seminorm ℝ k l (b n x • g n)) ∧
    (∀ (x : TestFunctions d) (t : EuclideanSpace ℝ (Fin d)),
      (∑' n, b n x * g n t) = x t).
-/

open OMA.S_mo_202088
open Filter MeasureTheory Set Bornology
open scoped Topology ENNReal ContDiff BigOperators Uniformity

private theorem weighted_derivative_sum_le {d : ℕ} (f : ℕ → TestFunctions d)
    (hf : ∀ k l : ℕ, Summable fun n => SchwartzMap.seminorm ℝ k l (f n))
    (k l : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (fun y => ∑' n, f n y) x‖ ≤
      ∑' n, SchwartzMap.seminorm ℝ k l (f n) := by
  have hb (l : ℕ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      ‖iteratedFDeriv ℝ l (f n) x‖ ≤ SchwartzMap.seminorm ℝ 0 l (f n) :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ _ _
  rw [iteratedFDeriv_tsum_apply (N := ⊤) (fun n => (f n).smooth _) (fun l _ => hf 0 l)
      (fun l n x _ => hb l n x) (by simp)]
  have hs : Summable (fun n => ‖iteratedFDeriv ℝ l (f n) x‖) :=
    (hf 0 l).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb l n x)
  calc
    _ ≤ ‖x‖ ^ k * ∑' n, ‖iteratedFDeriv ℝ l (f n) x‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (by positivity)
    _ = ∑' n, ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (f n) x‖ := tsum_mul_left.symm
    _ ≤ _ := (hs.mul_left _).tsum_le_tsum (fun n => SchwartzMap.le_seminorm ℝ k l _ _) (hf k l)

private noncomputable def seminormSum {d : ℕ} (f : ℕ → TestFunctions d)
    (hf : ∀ k l : ℕ, Summable fun n => SchwartzMap.seminorm ℝ k l (f n)) : TestFunctions d where
  toFun x := ∑' n, f n x
  smooth' := contDiff_tsum (fun n => (f n).smooth _) (fun l _ => hf 0 l)
    (fun l n x _ => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ _ _)
  decay' k l := ⟨_, weighted_derivative_sum_le f hf k l⟩

private theorem seminormSum_le {d : ℕ} (f : ℕ → TestFunctions d)
    (hf : ∀ k l : ℕ, Summable fun n => SchwartzMap.seminorm ℝ k l (f n)) (k l : ℕ) :
    SchwartzMap.seminorm ℝ k l (seminormSum f hf) ≤ ∑' n, SchwartzMap.seminorm ℝ k l (f n) :=
  SchwartzMap.seminorm_le_bound ℝ k l _ (tsum_nonneg fun _ => apply_nonneg _ _)
    (weighted_derivative_sum_le f hf k l)

private theorem tendsto_seminormSum {d : ℕ} (f : ℕ → TestFunctions d)
    (hf : ∀ k l : ℕ, Summable fun n => SchwartzMap.seminorm ℝ k l (f n)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (seminormSum f hf)) := by
  let tail (N : ℕ) := seminormSum (fun n => f (n + N))
    (fun k l => (summable_nat_add_iff N).2 (hf k l))
  have he (N : ℕ) : (∑ n ∈ Finset.range N, f n) + tail N = seminormSum f hf := by
    ext x
    have hs : Summable fun n => f n x :=
      Summable.of_norm_bounded (hf 0 0) (fun n => SchwartzMap.norm_le_seminorm ℝ (f n) x)
    simp only [SchwartzMap.add_apply, SchwartzMap.sum_apply]
    change (∑ n ∈ Finset.range N, f n x) + (∑' n, f (n + N) x) = ∑' n, f n x
    exact hs.sum_add_tsum_nat_add N
  rw [(schwartz_withSeminorms ℝ _ ℝ).tendsto_nhds]
  rintro ⟨k, l⟩ ε hε
  have ht : Tendsto (fun N => ∑' n, SchwartzMap.seminorm ℝ k l (f (n + N))) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := ∑' n, SchwartzMap.seminorm ℝ k l (f n)) (f := atTop)).sub
      (hf k l).hasSum.tendsto_sum_nat
    simp only [sub_self] at hh
    convert hh using 1
    ext N
    rw [← (hf k l).sum_add_tsum_nat_add N]
    ring
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with N hN
  rw [← he N, sub_add_cancel_left, map_neg_eq_map]
  exact (seminormSum_le _ _ _ _).trans_lt hN

private theorem schwartz_complete (d : ℕ) : CompleteSpace (TestFunctions d) := by
  letI : (𝓤 (TestFunctions d)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  let p := schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  let r : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let V (n : ℕ) : SetRel (TestFunctions d) (TestFunctions d) :=
    { ab | (Finset.Iic (n, n)).sup p (ab.1 - ab.2) < r n }
  have hV (n : ℕ) : V n ∈ 𝓤 (TestFunctions d) := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    have hmem : ((Finset.Iic (n, n)).sup p).ball 0 (r n) ∈ 𝓝 (0 : TestFunctions d) :=
      (schwartz_withSeminorms ℝ _ ℝ).hasBasis_zero_ball.mem_of_mem
        (i := (Finset.Iic (n, n), r n)) (hr n)
    simpa only [V, preimage_setOf_eq, Seminorm.ball, sub_zero] using
      (preimage_mem_comap (m := fun ab : TestFunctions d × TestFunctions d => ab.1 - ab.2) hmem)
  obtain ⟨φ, hφ, hfast⟩ := hu.subseq_mem hV
  let g (n : ℕ) := u (φ (n + 1)) - u (φ n)
  have hs (k l : ℕ) : Summable fun n => SchwartzMap.seminorm ℝ k l (g n) := by
    have hsum : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← summable_nat_add_iff (max k l)]
    exact ((summable_nat_add_iff (max k l)).2 hsum).of_nonneg_of_le
      (fun _ => apply_nonneg _ _) fun n => by
        have hi : (k, l) ∈ Finset.Iic (n + max k l, n + max k l) := by
          simp only [Finset.mem_Iic, Prod.mk_le_mk]
          omega
        exact ((Seminorm.le_def.mp (Finset.le_sup hi)) (g _)).trans
          (hfast (n + max k l)).le
  refine ⟨seminormSum g hs + u (φ 0), tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ?_⟩
  have ht := (tendsto_seminormSum g hs).add
    (tendsto_const_nhds (x := u (φ 0)) (f := atTop))
  convert ht using 1
  funext n
  change u (φ n) = (∑ i ∈ Finset.range n, ((u ∘ φ) (i + 1) - (u ∘ φ) i)) + u (φ 0)
  rw [Finset.sum_range_sub]
  simp

private theorem schwartz_baire (d : ℕ) : BaireSpace (TestFunctions d) := by
  letI := schwartz_complete d
  letI : (𝓤 (TestFunctions d)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  infer_instance

private noncomputable def truncEval {d : ℕ} [MeasurableSpace (Distribution d)]
    (ν : ProbabilityMeasure (Distribution d)) (a : TestFunctions d) : ℝ :=
  ∫ T, min 1 |T a| ∂(ν : Measure (Distribution d))

private theorem trunc_integrable {d : ℕ} [MeasurableSpace (Distribution d)]
    [BorelSpace (Distribution d)] (ν : ProbabilityMeasure (Distribution d))
    (a : TestFunctions d) :
    Integrable (fun T : Distribution d => min 1 |T a|) (ν : Measure (Distribution d)) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun T => ?_)
  · exact (continuous_const.min (continuous_eval_const a).abs).measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
    exact min_le_left _ _

private theorem trunc_continuous {d : ℕ} [MeasurableSpace (Distribution d)]
    [BorelSpace (Distribution d)] (ν : ProbabilityMeasure (Distribution d)) :
    Continuous (truncEval ν) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun _ => (trunc_integrable ν _).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _
  · exact integrable_const _
  · exact ae_of_all _ fun T => (continuous_const.min T.continuous.abs).continuousAt

private theorem trunc_sub_le {d : ℕ} [MeasurableSpace (Distribution d)]
    [BorelSpace (Distribution d)] (ν : ProbabilityMeasure (Distribution d))
    (a b : TestFunctions d) : truncEval ν (a - b) ≤ truncEval ν a + truncEval ν b := by
  unfold truncEval
  rw [← integral_add (trunc_integrable ν a) (trunc_integrable ν b)]
  refine integral_mono (trunc_integrable ν _) ((trunc_integrable ν a).add (trunc_integrable ν b))
    fun T => ?_
  change min 1 |T (a - b)| ≤ min 1 |T a| + min 1 |T b|
  rw [map_sub]
  by_cases ha : |T a| ≤ 1
  · by_cases hb : |T b| ≤ 1
    · rw [min_eq_right ha, min_eq_right hb]
      exact (min_le_right _ _).trans (abs_sub _ _)
    · rw [min_eq_right ha, min_eq_left (le_of_not_ge hb)]
      exact (min_le_left _ _).trans (by linarith [abs_nonneg (T a)])
  · rw [min_eq_left (le_of_not_ge ha)]
    exact (min_le_left _ _).trans (by linarith [le_min zero_le_one (abs_nonneg (T b))])

private theorem trunc_mono_smul {d : ℕ} [MeasurableSpace (Distribution d)]
    [BorelSpace (Distribution d)] (ν : ProbabilityMeasure (Distribution d))
    (a : TestFunctions d) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) :
    truncEval ν (b • a) ≤ truncEval ν (c • a) := by
  refine integral_mono (trunc_integrable ν _) (trunc_integrable ν _) fun T => ?_
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul, abs_mul,
    abs_of_nonneg hb, abs_of_nonneg (hb.trans hbc)]
  exact min_le_min_left _ (mul_le_mul_of_nonneg_right hbc (abs_nonneg _))

private theorem trunc_tendsto {d : ℕ} [MeasurableSpace (Distribution d)]
    [BorelSpace (Distribution d)] (μs : ℕ → ProbabilityMeasure (Distribution d))
    (μ : ProbabilityMeasure (Distribution d)) (h : weaklyConverges (weakStarTopology d) μs μ)
    (a : TestFunctions d) :
    Tendsto (fun n => truncEval (μs n) a) atTop (𝓝 (truncEval μ a)) := by
  let F : WeakDual ℝ (TestFunctions d) → ℝ := fun T => min 1 |T a|
  have hf : Continuous F := continuous_const.min (WeakDual.eval_continuous a).abs
  have hw : @Continuous _ _ (weakStarTopology d) _
      (fun x : Distribution d => StrongDual.toWeakDual x) := continuous_induced_dom
  refine h (fun x => F (StrongDual.toWeakDual x))
    (@Continuous.comp _ _ _ (weakStarTopology d) _ _ _ F hf hw) ⟨1, fun x => ?_⟩
  dsimp [F]
  rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
  exact min_le_left _ _

private theorem trunc_uniform {d : ℕ} [MeasurableSpace (Distribution d)]
    [BorelSpace (Distribution d)] [BaireSpace (TestFunctions d)]
    (μs : ℕ → ProbabilityMeasure (Distribution d))
    (μ : ProbabilityMeasure (Distribution d)) (h : weaklyConverges (weakStarTopology d) μs μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (0 : TestFunctions d), ∀ n, truncEval (μs n) a ≤ ε := by
  let s : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hs0 : Tendsto s atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
      ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hspos (k : ℕ) : 0 < s k := by dsimp [s]; positivity
  have hsmono : Antitone s := fun i j hij =>
    by
      simp only [s, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hij) 1)
  have hzero (ν : ProbabilityMeasure (Distribution d)) (a : TestFunctions d) :
      Tendsto (fun k => truncEval ν (s k • a)) atTop (𝓝 0) := by
    have hsm : Tendsto (fun k => s k • a) atTop (𝓝 ((0 : ℝ) • a)) :=
      hs0.smul (tendsto_const_nhds (x := a) (f := atTop))
    have ht := ((trunc_continuous ν).tendsto _).comp hsm
    have hz : truncEval ν ((0 : ℝ) • a) = 0 := by simp [truncEval]
    rw [hz] at ht
    exact ht
  let A (k : ℕ) : Set (TestFunctions d) :=
    { a | ∀ n, truncEval (μs n) (s k • a) ≤ ε / 2 }
  have hclosed (k : ℕ) : IsClosed (A k) := by
    have he : A k = ⋂ n, { a | truncEval (μs n) (s k • a) ≤ ε / 2 } := by
      ext a
      simp [A]
    rw [he]
    exact isClosed_iInter fun n =>
      isClosed_le ((trunc_continuous (μs n)).comp (continuous_const_smul (s k)))
        continuous_const
  have hcover : (⋃ k, A k) = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨k₀, h₀⟩ := ((tendsto_order.mp (hzero μ a)).2 _ (by positivity : 0 < ε / 2)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_order.mp (trunc_tendsto μs μ h (s k₀ • a))).2 _ h₀)
    have hev : ∀ᶠ k in atTop, ∀ n ∈ Finset.range N, truncEval (μs n) (s k • a) < ε / 2 :=
      (Finset.eventually_all (Finset.range N)).2 fun n _ =>
        (tendsto_order.mp (hzero (μs n) a)).2 _ (by positivity)
    obtain ⟨k, hk, hinit⟩ := ((eventually_ge_atTop k₀).and hev).exists
    refine mem_iUnion.mpr ⟨k, fun n => ?_⟩
    by_cases hn : n < N
    · exact (hinit n (Finset.mem_range.mpr hn)).le
    · exact (trunc_mono_smul (μs n) a (hspos k).le (hsmono hk)).trans (hN n (by omega)).le
  obtain ⟨k, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have han : ∀ᶠ z : TestFunctions d in 𝓝 0, a + (s k)⁻¹ • z ∈ A k := by
    have hc : Continuous (fun z : TestFunctions d => a + (s k)⁻¹ • z) := by fun_prop
    have ht := (hc.continuousAt (x := 0)).tendsto
    simp only [smul_zero, add_zero] at ht
    exact ht (mem_interior_iff_mem_nhds.mp ha)
  filter_upwards [han] with z hz n
  have hh : s k • (a + (s k)⁻¹ • z) - s k • a = z := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ (hspos k).ne', one_smul, add_sub_cancel_left]
  calc
    truncEval (μs n) z =
        truncEval (μs n) (s k • (a + (s k)⁻¹ • z) - s k • a) :=
      congrArg (truncEval (μs n)) hh.symm
    _ ≤ truncEval (μs n) (s k • (a + (s k)⁻¹ • z)) + truncEval (μs n) (s k • a) :=
      trunc_sub_le _ _ _
    _ ≤ ε := by
      have h1 := hz n
      have h2 := interior_subset ha n
      linarith

private noncomputable def signedSum {d N : ℕ} (g : ℕ → TestFunctions d)
    (s : Fin N → Bool) : TestFunctions d :=
  ∑ i, (if s i then (1 : ℝ) else -1) • g i.val

private theorem average_bound {d N : ℕ} (g : ℕ → TestFunctions d)
    (T : Distribution d) (i : Fin N) (hi : 1 < |T (g i.val)|) :
    (Fintype.card (Fin N → Bool) : ℝ) ≤
      2 * ∑ s : Fin N → Bool, min 1 |T (signedSum g s)| := by
  classical
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    Equiv.piCongrRight (fun j => if j = i then Equiv.boolNot else Equiv.refl Bool)
  let a (s : Fin N → Bool) : ℝ := min 1 |T (signedSum g s)|
  have he (s : Fin N → Bool) (j : Fin N) : e s j = if j = i then !s j else s j := by
    by_cases h : j = i <;> simp [e, h]
  have hpair (s : Fin N → Bool) : 1 ≤ a s + a (e s) := by
    have hab : 2 * |T (g i.val)| = |T (signedSum g s) - T (signedSum g (e s))| := by
      have hs : ∀ t : Fin N → Bool, T (signedSum g t) =
          (∑ j ∈ Finset.univ.erase i, (if t j then (1 : ℝ) else -1) * T (g j.val)) +
            (if t i then (1 : ℝ) else -1) * T (g i.val) := by
        intro t
        simp only [signedSum, map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]
        exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      have hsame :
          (∑ j ∈ Finset.univ.erase i, (if e s j then (1 : ℝ) else -1) * T (g j.val)) =
          ∑ j ∈ Finset.univ.erase i, (if s j then (1 : ℝ) else -1) * T (g j.val) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [he, if_neg (Finset.ne_of_mem_erase hj)]
      rw [hs s, hs (e s), hsame, he, if_pos rfl, add_sub_add_left_eq_sub]
      cases h : s i
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, mul_comm (1 : ℝ), mul_one]
        rw [show -1 * T (g i.val) - T (g i.val) = -(2 * T (g i.val)) by ring,
          abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, one_mul]
        rw [show T (g i.val) - -1 * T (g i.val) = 2 * T (g i.val) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hor : 1 ≤ |T (signedSum g s)| ∨ 1 ≤ |T (signedSum g (e s))| := by
      by_contra! h
      linarith [abs_sub (T (signedSum g s)) (T (signedSum g (e s)))]
    rcases hor with h | h
    · exact le_add_of_nonneg_right (a := a s) (b := a (e s))
        (le_min zero_le_one (abs_nonneg _)) |>.trans' (le_min le_rfl h)
    · exact (le_min le_rfl h).trans (le_add_of_nonneg_left (le_min zero_le_one (abs_nonneg _)))
  calc
    _ = ∑ _ : Fin N → Bool, (1 : ℝ) := by simp
    _ ≤ ∑ s, (a s + a (e s)) := Finset.sum_le_sum fun s _ => hpair s
    _ = _ := by
      rw [Finset.sum_add_distrib, e.sum_comp a, two_mul]

private theorem bad_coordinates_bound {d : ℕ} [MeasurableSpace (Distribution d)]
    [BorelSpace (Distribution d)] (ν : ProbabilityMeasure (Distribution d))
    (g : ℕ → TestFunctions d) (ε : ℝ) (hε : 0 ≤ ε)
    (hg : ∀ (N : ℕ) (s : Fin N → Bool), truncEval ν (signedSum g s) ≤ ε) :
    (ν : Measure (Distribution d)).real {T | ∃ i, 1 < |T (g i)|} ≤ 2 * ε := by
  let m : Measure (Distribution d) := ν
  let A (N : ℕ) : Set (Distribution d) := {T | ∃ i : Fin N, 1 < |T (g i.val)|}
  have hm (N : ℕ) : MeasurableSet (A N) := by
    rw [show A N = ⋃ i : Fin N, {T | 1 < |T (g i.val)|} by ext T; simp [A]]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      (continuous_eval_const (g i.val)).abs.measurable
  have hmono : Monotone A := fun N M hnm T ⟨i, hi⟩ => ⟨⟨i, i.isLt.trans_le hnm⟩, hi⟩
  have hbound (N : ℕ) : m.real (A N) ≤ 2 * ε := by
    let c : ℝ := Fintype.card (Fin N → Bool)
    have hc : 0 < c := by dsimp [c]; exact_mod_cast Fintype.card_pos
    let b (s : Fin N → Bool) (T : Distribution d) : ℝ := min 1 |T (signedSum g s)|
    have hb (s : Fin N → Bool) : Integrable (b s) m := trunc_integrable ν _
    have hpt (T : Distribution d) :
        (A N).indicator (fun _ => (1 : ℝ)) T ≤ (2 / c) * ∑ s, b s T := by
      by_cases hT : T ∈ A N
      · rw [indicator_of_mem hT]
        obtain ⟨i, hi⟩ := hT
        rw [div_mul_eq_mul_div, le_div_iff₀ hc, one_mul]
        exact average_bound g T i hi
      · rw [indicator_of_notMem hT]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ =>
          le_min zero_le_one (abs_nonneg _))
    have hi := integral_mono (μ := m) ((integrable_const (1 : ℝ)).indicator (hm N))
      ((integrable_finsetSum Finset.univ fun s _ => hb s).const_mul (2 / c)) hpt
    change (∫ x, (A N).indicator (1 : Distribution d → ℝ) x ∂m) ≤ _ at hi
    rw [integral_indicator_one (hm N), integral_const_mul, integral_finsetSum _ (fun s _ => hb s)] at hi
    calc
      _ ≤ (2 / c) * ∑ s, truncEval ν (signedSum g s) := hi
      _ ≤ (2 / c) * ∑ _s : Fin N → Bool, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hg N s) (by positivity)
      _ = 2 * ε := by simp [← mul_assoc, c, div_mul_cancel₀ _ hc.ne']
  have he : {T : Distribution d | ∃ i, 1 < |T (g i)|} = ⋃ N, A N := by
    ext T
    constructor
    · rintro ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨i + 1, ⟨⟨i, Nat.lt_succ_self i⟩, hi⟩⟩
    · intro hT
      obtain ⟨N, i, hi⟩ := mem_iUnion.mp hT
      exact ⟨i, hi⟩
  change m.real _ ≤ _
  rw [he, measureReal_def, hmono.measure_iUnion]
  apply (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) hε)) _
  exact iSup_le fun N => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top m _) (by positivity)).2 (hbound N)

private theorem atomic_compact {d : ℕ}
    (g : ℕ → TestFunctions d) (b : ℕ → TestFunctions d →ₗ[ℝ] ℝ)
    (I : Finset (ℕ × ℕ)) (w : ℕ → ℝ) (hw : Summable w) (hw₀ : ∀ n, 0 ≤ w n)
    (hb : ∀ n x, ‖b n x‖ ≤ w n * (I.sup (schwartzSeminormFamily ℝ _ ℝ)) x)
    (hrepr : ∀ x, Tendsto (fun N => ∑ n ∈ Finset.range N, b n x • g n) atTop (𝓝 x)) :
    ∃ K : Set (Distribution d), IsCompact K ∧ ∀ T : Distribution d, (∀ n, |T (g n)| ≤ 1) → T ∈ K := by
  let q := I.sup (schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin d)) ℝ)
  let Y := ℕ → Set.Icc (-1 : ℝ) 1
  have hY (y : Y) (n : ℕ) : ‖(y n : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact (y n).property
  have ht (y : Y) (x : TestFunctions d) (n : ℕ) :
      ‖b n x * (y n : ℝ)‖ ≤ w n * q x := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hY y n) (norm_nonneg _)).trans (by simpa using hb n x)
  have hs (y : Y) (x : TestFunctions d) : Summable (fun n => ‖b n x * (y n : ℝ)‖) :=
    (hw.mul_right (q x)).of_nonneg_of_le (fun _ => norm_nonneg _) (ht y x)
  let L (y : Y) : TestFunctions d →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑' n, b n x * (y n : ℝ)
      map_add' := fun x z => by
        simp_rw [map_add, add_mul]
        exact ((hs y x).of_norm.tsum_add (hs y z).of_norm)
      map_smul' := fun a x => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact tsum_mul_left }
  let F (y : Y) : Distribution d := ⟨L y, by
    apply (schwartz_withSeminorms ℝ _ ℝ).continuous_normedSpace_rng ℝ
    refine ⟨I, ⟨∑' n, w n, tsum_nonneg hw₀⟩, ?_⟩
    intro x
    change ‖∑' n, b n x * (y n : ℝ)‖ ≤ (∑' n, w n) * q x
    rw [← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm (hs y x)).trans
      ((hs y x).tsum_le_tsum (ht y x) (hw.mul_right _))⟩
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    show Tendsto F (𝓝 y) (𝓝 (F y))
    apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn
      (RingHom.id ℝ) ℝ { S : Set (TestFunctions d) | IsVonNBounded ℝ S }
      (a := F) (a₀ := F y)).mpr
    intro S hS
    obtain ⟨C, hC, hCS⟩ := (schwartz_withSeminorms ℝ _ ℝ).isVonNBounded_iff_finset_seminorm_bounded.mp hS I
    let a (z : Y) (n : ℕ) : ℝ := w n * ‖(y n : ℝ) - (z n : ℝ)‖
    have ha (z : Y) (n : ℕ) : a z n ≤ w n * 2 := by
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hY y n, hY z n])) (hw₀ n)
    have has (z : Y) : Summable (a z) :=
      (hw.mul_right 2).of_nonneg_of_le (fun _ => mul_nonneg (hw₀ _) (norm_nonneg _)) (ha z)
    have hav : Tendsto (fun z => ∑' n, a z n) (𝓝 y) (𝓝 0) := by
      have hc (n : ℕ) : Continuous (a · n) := by
        dsimp only [a]
        exact continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp (continuous_apply n))).norm
      have H := tendsto_tsum_of_dominated_convergence (hw.mul_right 2)
        (fun n => (hc n).continuousAt (x := y))
        (Eventually.of_forall fun z n => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw₀ _) (norm_nonneg _))]
          exact ha z n)
      simpa [a] using H
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp (tendsto_const_nhds.mul hav : Tendsto
      (fun z => C * ∑' n, a z n) (𝓝 y) (𝓝 (C * 0)))).2 ε (by simpa)] with z hz x hx
    rw [dist_eq_norm]
    change ‖(∑' n, b n x * (y n : ℝ)) - ∑' n, b n x * (z n : ℝ)‖ < ε
    rw [← (hs y x).of_norm.tsum_sub (hs z x).of_norm]
    have H (n : ℕ) : ‖b n x * (y n : ℝ) - b n x * (z n : ℝ)‖ ≤ C * a z n := by
      rw [← mul_sub, norm_mul]
      calc
        _ ≤ (w n * q x) * ‖(y n : ℝ) - (z n : ℝ)‖ :=
          mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)
        _ = q x * a z n := by dsimp [a]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hCS x hx).le (mul_nonneg (hw₀ _) (norm_nonneg _))
    have hsn := ((has z).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) H
    exact (norm_tsum_le_tsum_norm hsn).trans_lt
      ((hsn.tsum_le_tsum H ((has z).mul_left C)).trans_lt (by simpa only [tsum_mul_left] using hz))
  letI : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨range F, isCompact_range hF, ?_⟩
  intro T hT
  let y : Y := fun n => ⟨T (g n), abs_le.mp (hT n)⟩
  refine ⟨y, ?_⟩
  ext x
  have h₁ := (T.continuous.tendsto x).comp (hrepr x)
  have h₂ := (hs y x).of_norm.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique h₂ (by
    change Tendsto (fun N => T (∑ n ∈ Finset.range N, b n x • g n)) atTop (𝓝 (T x)) at h₁
    simpa only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul, y] using h₁)

private noncomputable def schwartzFamily (d : ℕ) :=
  schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin d)) ℝ

section SchwartzDecomposition

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def transitionWindow (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t + 1) - Real.smoothTransition (4 * t)

private theorem transitionWindow_zero {t : ℝ} (ht : t ≤ -(1 / 4 : ℝ) ∨ (1 / 4 : ℝ) ≤ t) :
    transitionWindow t = 0 := by
  rcases ht with h | h <;> unfold transitionWindow
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem transitionWindow_sum (t : ℝ) :
    let j := ⌊4 * t⌋
    ∑ k ∈ ({j, j + 1} : Finset ℤ), transitionWindow (t - (k : ℝ) / 4) = 1 := by
  dsimp
  let j := ⌊4 * t⌋
  change ∑ k ∈ ({j, j + 1} : Finset ℤ), transitionWindow (t - (k : ℝ) / 4) = 1
  have hj : (j : ℝ) ≤ 4 * t := Int.floor_le _
  have hj' : 4 * t < (j : ℝ) + 1 := Int.lt_floor_add_one _
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [transitionWindow, Int.cast_add, Int.cast_one]
  rw [show 4 * (t - ((j : ℝ) + 1) / 4) + 1 = 4 * (t - (j : ℝ) / 4) by ring,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * (t - (j : ℝ) / 4) + 1 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 4 * (t - ((j : ℝ) + 1) / 4) ≤ 0 by linarith)]
  ring

private noncomputable def latticePoint {d : ℕ} (j : Fin d → ℤ) : V d :=
  WithLp.toLp 2 fun i => (j i : ℝ)

private noncomputable def center {d : ℕ} (j : Fin d → ℤ) : V d :=
  (1 / 4 : ℝ) • latticePoint j

private noncomputable def window {d : ℕ} (x : V d) : ℝ :=
  ∏ i, transitionWindow (x i)

private theorem window_zero {d : ℕ} {x : V d}
    (hx : ∃ i, x i ≤ -(1 / 4 : ℝ) ∨ (1 / 4 : ℝ) ≤ x i) : window x = 0 := by
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (transitionWindow_zero hi)

private theorem window_smooth (d : ℕ) : ContDiff ℝ ∞ (window (d := d)) := by
  refine contDiff_prod fun i _ => ?_
  unfold transitionWindow
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem isCompact_coordinate_box {d : ℕ} (r : ℝ) :
    IsCompact {x : V d | ∀ i, x i ∈ Icc (-r) r} := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have h : IsCompact (univ.pi (fun _ : Fin d => Icc (-r) r)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  convert h.image e.symm.continuous using 1
  ext x
  constructor
  · intro hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    exact fun i _ => hx i
  · rintro ⟨y, hy, rfl⟩
    exact fun i => hy i (mem_univ i)

private theorem window_support (d : ℕ) : HasCompactSupport (window (d := d)) := by
  have hK := isCompact_coordinate_box (d := d) (1 / 4)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  change ∀ i, x i ∈ Icc _ _
  by_contra! h
  obtain ⟨i, hi⟩ := h
  have H : x i ≤ -(1 / 4 : ℝ) ∨ (1 / 4 : ℝ) ≤ x i := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hi
    exact hi.imp le_of_lt le_of_lt
  exact hx (window_zero ⟨i, H⟩)

private theorem window_partition {d : ℕ} (x : V d) :
    Summable (fun j : Fin d → ℤ => window (x - center j)) ∧
    (∑' j : Fin d → ℤ, window (x - center j)) = 1 := by
  let k (i : Fin d) : ℤ := ⌊4 * x i⌋
  let I (i : Fin d) : Finset ℤ := {k i, k i + 1}
  let A := Fintype.piFinset I
  have hzero (j : Fin d → ℤ) (hj : j ∉ A) : window (x - center j) = 0 := by
    simp only [A, Fintype.mem_piFinset, not_forall] at hj
    obtain ⟨i, hi⟩ := hj
    have hne : j i ≠ k i ∧ j i ≠ k i + 1 := by simpa [I] using hi
    have hcase : j i + 1 ≤ k i ∨ k i + 2 ≤ j i := by omega
    have hk : (k i : ℝ) ≤ 4 * x i := Int.floor_le _
    have hk' : 4 * x i < (k i : ℝ) + 1 := Int.lt_floor_add_one _
    apply window_zero
    refine ⟨i, ?_⟩
    change x i - (1 / 4 : ℝ) * (j i : ℝ) ≤ -(1 / 4 : ℝ) ∨
      (1 / 4 : ℝ) ≤ x i - (1 / 4 : ℝ) * (j i : ℝ)
    rcases hcase with h | h
    · right
      have h' : (j i : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast h
      linarith
    · left
      have h' : (k i : ℝ) + 2 ≤ (j i : ℝ) := by exact_mod_cast h
      linarith
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  change (∑ j ∈ A, ∏ i, transitionWindow (x i - (1 / 4 : ℝ) * (j i : ℝ))) = 1
  rw [← Finset.prod_univ_sum I (fun i j => transitionWindow (x i - (1 / 4 : ℝ) * (j : ℝ)))]
  apply Finset.prod_eq_one
  intro i _
  simpa only [div_eq_mul_inv, one_mul, mul_comm ((4 : ℝ)⁻¹)] using transitionWindow_sum (x i)

private noncomputable def outerWindow {d : ℕ} (x : V d) : ℝ :=
  ∏ i, (Real.smoothTransition (12 * x i + 4) * Real.smoothTransition (4 - 12 * x i))

private theorem outerWindow_eq_one {d : ℕ} (x : V d) (hx : ∀ i, |x i| ≤ (1 / 4 : ℝ)) :
    outerWindow x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have h := abs_le.mp (hx i)
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem outerWindow_zero {d : ℕ} {x : V d}
    (hx : ∃ i, x i ≤ -(1 / 3 : ℝ) ∨ (1 / 3 : ℝ) ≤ x i) : outerWindow x = 0 := by
  obtain ⟨i, hi⟩ := hx
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show 4 - 12 * x i ≤ 0 by linarith), mul_zero]

private theorem outerWindow_smooth (d : ℕ) : ContDiff ℝ ∞ (outerWindow (d := d)) :=
  contDiff_prod fun _ _ =>
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem outerWindow_support (d : ℕ) : HasCompactSupport (outerWindow (d := d)) := by
  have hK := isCompact_coordinate_box (d := d) (1 / 3)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  change ∀ i, x i ∈ Icc _ _
  by_contra! h
  obtain ⟨i, hi⟩ := h
  rw [mem_Icc, not_and_or, not_le, not_le] at hi
  exact hx (outerWindow_zero ⟨i, hi.imp le_of_lt le_of_lt⟩)

open scoped SchwartzMap FourierTransform

private noncomputable def realLocalize {d : ℕ} (j : Fin d → ℤ) :
    TestFunctions d →L[ℝ] TestFunctions d :=
  (SchwartzMap.smulLeftCLM ℝ window).comp
    (SchwartzMap.compCLMOfAntilipschitz ℝ
      ((ContinuousLinearMap.id ℝ (V d)).hasTemperateGrowth.add
        (Function.HasTemperateGrowth.const (center j)))
      (isometry_add_right (center j)).antilipschitz)

private theorem realLocalize_apply {d : ℕ} (j : Fin d → ℤ) (f : TestFunctions d) (y : V d) :
    realLocalize j f y = window y * f (y + center j) := by
  rw [realLocalize, ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply
    ((window_support d).hasTemperateGrowth (window_smooth d))]
  rfl

private noncomputable def complexLocalize {d : ℕ} (j : Fin d → ℤ) :
    TestFunctions d →L[ℝ] 𝓢(V d, ℂ) :=
  (SchwartzMap.postcompCLM Complex.ofRealCLM).comp (realLocalize j)

private noncomputable def coefficient {d : ℕ} (j n : Fin d → ℤ) :
    TestFunctions d →ₗ[ℝ] ℂ where
  toFun f := SchwartzMap.fourierTransformCLM ℝ (complexLocalize j f) (latticePoint n)
  map_add' f g := by simp
  map_smul' c f := by simp

private noncomputable def size {d : ℕ} (j : Fin d → ℤ) : ℝ := 1 + ‖latticePoint j‖

private theorem weighted_localize {d : ℕ} (r k l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : Fin d → ℤ) (f : TestFunctions d),
    size j ^ r * SchwartzMap.seminorm ℝ k l (realLocalize j f) ≤
      C * (Finset.Iic (r, l)).sup (schwartzSeminormFamily ℝ (V d) ℝ) f := by
  let χ := (window_support d).toSchwartzMap (window_smooth d)
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V d)).mp
    (window_support d).isBounded
  let R := max 1 R₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let D := 5 + 4 * R
  have hD : 0 < D := by dsimp [D]; positivity
  let C (i : ℕ) := (l.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i χ * D ^ r * 2 ^ r
  have hC (i : ℕ) : 0 ≤ C i := by dsimp [C]; positivity
  refine ⟨R ^ k * (∑ i ∈ Finset.range (l + 1), C i) + 1, by positivity, ?_⟩
  intro j f
  let q := (Finset.Iic (r, l)).sup (schwartzSeminormFamily ℝ (V d) ℝ)
  have hsize : 0 < size j ^ r := by dsimp [size]; positivity
  rw [mul_comm]
  apply (le_div_iff₀ hsize).mp
  apply SchwartzMap.seminorm_le_bound ℝ k l _ (div_nonneg (by positivity) hsize.le)
  intro y
  apply (le_div_iff₀ hsize).mpr
  have hfun : ⇑(realLocalize j f) = fun z => window z * f (z + center j) :=
    funext (realLocalize_apply j f)
  rw [hfun]
  by_cases hy : y ∈ tsupport (window (d := d))
  swap
  · have hz : iteratedFDeriv ℝ l (fun z => window z * f (z + center j)) y = 0 := by
      by_contra h
      exact hy (tsupport_mul_subset_left
        (tsupport_iteratedFDeriv_subset l (subset_tsupport _ h)))
    simp only [hz, norm_zero, mul_zero, zero_mul]
    positivity
  have hyR : ‖y‖ ≤ R := by
    have h := hR₀ hy
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_right _ _)
  have hj : ‖latticePoint j‖ = 4 * ‖center j‖ := by
    rw [_root_.center, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))]
    ring
  have hcenter : ‖center j‖ ≤ ‖y + center j‖ + ‖y‖ := by
    simpa only [add_comm y, add_sub_cancel_right] using norm_sub_le (y + center j) y
  have hjy : size j ≤ D * (1 + ‖y + center j‖) := by
    dsimp [size, D]
    rw [hj]
    nlinarith [norm_nonneg (y + center j), mul_nonneg hR.le (norm_nonneg (y + center j))]
  have hmul : ‖iteratedFDeriv ℝ l (fun z => window z * f (z + center j)) y‖ ≤
      ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i window y‖ * ‖iteratedFDeriv ℝ (l - i) f (y + center j)‖ := by
    have hshift : ContDiff ℝ ∞ (fun z : V d => f (z + center j)) :=
      (f.smooth ⊤).comp (show ContDiff ℝ ∞ (fun z : V d => z + center j) by fun_prop)
    simpa only [iteratedFDeriv_comp_add_right] using
      norm_iteratedFDeriv_mul_le (window_smooth d) hshift y (n := l) (by exact_mod_cast le_top)
  have hterm (i : ℕ) :
      (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i window y‖ *
        ‖iteratedFDeriv ℝ (l - i) f (y + center j)‖ * size j ^ r ≤ C i * q f := by
    have hχ : ‖iteratedFDeriv ℝ i window y‖ ≤ SchwartzMap.seminorm ℝ 0 i χ :=
      SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ i y
    have hf : (1 + ‖y + center j‖) ^ r *
        ‖iteratedFDeriv ℝ (l - i) f (y + center j)‖ ≤ (2 : ℝ) ^ r * q f :=
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (r, l)) le_rfl (Nat.sub_le ..) f _
    calc
      _ ≤ (l.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i χ *
          ‖iteratedFDeriv ℝ (l - i) f (y + center j)‖ *
          (D * (1 + ‖y + center j‖)) ^ r := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ (by positivity)) (norm_nonneg _)
        · exact pow_le_pow_left₀ (by dsimp [size]; positivity) hjy r
        · exact hsize.le
        · positivity
      _ = ((l.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i χ * D ^ r) *
          ((1 + ‖y + center j‖) ^ r * ‖iteratedFDeriv ℝ (l - i) f (y + center j)‖) := by
        rw [mul_pow]
        ring
      _ ≤ C i * q f := by
        dsimp [C]
        rw [mul_assoc ((l.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i χ * D ^ r)]
        gcongr
  calc
    _ ≤ R ^ k * (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i window y‖ *
          ‖iteratedFDeriv ℝ (l - i) f (y + center j)‖) * size j ^ r := by gcongr
    _ ≤ R ^ k * ((∑ i ∈ Finset.range (l + 1), C i) * q f) := by
      rw [mul_assoc, Finset.sum_mul, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (apply_nonneg _ _)
      linarith

private theorem coefficient_decay {d : ℕ} (r s : ℕ) :
    ∃ (J : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (j n : Fin d → ℤ) (f : TestFunctions d),
        size j ^ r * size n ^ s * ‖coefficient j n f‖ ≤
          C * (J.sup (schwartzSeminormFamily ℝ (V d) ℝ)) f := by
  classical
  let p := schwartzSeminormFamily ℝ (V d) ℝ
  let pC := schwartzSeminormFamily ℝ (V d) ℂ
  let K := Finset.Iic (s, 0)
  let FT : TestFunctions d →L[ℝ] 𝓢(V d, ℂ) :=
    (SchwartzMap.fourierTransformCLM ℝ).comp (SchwartzMap.postcompCLM Complex.ofRealCLM)
  let q := (K.sup pC).comp FT.toLinearMap
  have hc : Continuous q := by
    rw [Seminorm.coe_comp]
    exact (Seminorm.continuous_finsetSup (fun i _ => (schwartz_withSeminorms ℝ (V d) ℂ).continuous_seminorm i)).comp FT.continuous
  obtain ⟨I, A, hA, hb⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (V d) ℝ) q hc
  choose B hB hloc using (fun i : ℕ × ℕ => weighted_localize (d := d) r i.1 i.2)
  let J := I.biUnion fun i => Finset.Iic (r, i.2)
  let M := ∑ i ∈ I, B i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (hB i).le
  refine ⟨J, (2 : ℝ) ^ s * (A : ℝ) * (M + 1), by positivity, ?_⟩
  intro j n f
  have hj : 0 ≤ size j ^ r := by dsimp [size]; positivity
  have hfirst : size n ^ s * ‖coefficient j n f‖ ≤ 2 ^ s * q (realLocalize j f) := by
    have hpC : (fun m : ℕ × ℕ => (SchwartzMap.seminorm ℝ m.1 m.2 : Seminorm ℝ 𝓢(V d, ℂ))) =
        pC := by funext m; cases m; rfl
    simpa only [coefficient, LinearMap.coe_mk, AddHom.coe_mk, q, FT,
      Seminorm.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      complexLocalize, K, hpC, norm_iteratedFDeriv_zero, size]
      using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (s, 0)) le_rfl le_rfl
        (FT (realLocalize j f)) (latticePoint n)
  have hsecond : q (realLocalize j f) ≤ (A : ℝ) * (I.sup p) (realLocalize j f) :=
    (Seminorm.le_def.mp hb) _
  have hthird : size j ^ r * (I.sup p) (realLocalize j f) ≤ (M + 1) * (J.sup p) f := by
    have hp : 0 ≤ (J.sup p) f := apply_nonneg _ _
    have hJ : (I.sup p) (realLocalize j f) ≤ ((M + 1) * (J.sup p) f) / size j ^ r := by
      have hj' : 0 < size j ^ r := by dsimp [size]; positivity
      apply Seminorm.finset_sup_apply_le (div_nonneg (by positivity) hj'.le)
      intro i hi
      apply (le_div_iff₀ hj').mpr
      rw [mul_comm]
      apply (hloc i j f).trans
      have hIic : Finset.Iic (r, i.2) ⊆ J :=
        fun k hk => Finset.mem_biUnion.mpr ⟨i, hi, hk⟩
      have hsub : (Finset.Iic (r, i.2)).sup p f ≤ (J.sup p) f :=
        (Seminorm.le_def.mp (Finset.sup_mono hIic)) f
      have hBi : B i ≤ M := Finset.single_le_sum (fun k _ => (hB k).le) hi
      exact mul_le_mul (by linarith) hsub (apply_nonneg _ _) (by positivity)
    rw [mul_comm]
    exact (le_div_iff₀ (by dsimp [size]; positivity : 0 < size j ^ r)).mp hJ
  calc
    _ = size j ^ r * (size n ^ s * ‖coefficient j n f‖) := by ring
    _ ≤ size j ^ r * (2 ^ s * ((A : ℝ) * (I.sup p) (realLocalize j f))) :=
      mul_le_mul_of_nonneg_left (hfirst.trans (mul_le_mul_of_nonneg_left hsecond (by positivity))) hj
    _ = ((2 : ℝ) ^ s * (A : ℝ)) * (size j ^ r * (I.sup p) (realLocalize j f)) := by ring
    _ ≤ _ := by
      simpa only [p, mul_assoc] using
        mul_le_mul_of_nonneg_left hthird (show 0 ≤ (2 : ℝ)^s * (A : ℝ) by positivity)

private noncomputable def torusRep (a : ℝ) {ι : Type*}
    (t : UnitAddTorus ι) : ι → ℝ :=
  fun i => (AddCircle.equivIoc 1 a (t i) : ℝ)

private theorem torusRep_coe {a : ℝ} {ι : Type*} (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Ioc a (a + 1)) :
    torusRep a (fun i => (x i : UnitAddCircle)) = x := by
  funext i
  exact AddCircle.equivIoc_coe_of_mem (hx i)

private theorem torusRep_boundary {a : ℝ} {x : ℝ} (hx : x = a) :
    (AddCircle.equivIoc 1 a (x : UnitAddCircle) : ℝ) = a + 1 := by
  subst x
  rw [← AddCircle.coe_add_period 1 a]
  exact AddCircle.equivIoc_coe_of_mem ⟨by linarith, le_rfl⟩

private theorem torus_lift_eq {a : ℝ} {ι : Type*} {E : Type*} [Zero E] (f : (ι → ℝ) → E)
    (hz : ∀ x, (∃ i, x i ≤ a ∨ a + 1 ≤ x i) → f x = 0)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Icc a (a + 1)) :
    f (torusRep a (fun i => (x i : UnitAddCircle))) = f x := by
  by_cases hi : ∀ i, a < x i
  · rw [torusRep_coe x fun i => ⟨hi i, (hx i).2⟩]
  · push_neg at hi
    obtain ⟨i, hi⟩ := hi
    have hei : x i = a := le_antisymm hi (hx i).1
    rw [hz x ⟨i, Or.inl hi⟩, hz _ ⟨i, Or.inr (torusRep_boundary hei).ge⟩]

private theorem continuous_torus_lift {a : ℝ} {ι : Type*} [Fintype ι]
    {E : Type*} [Zero E] [TopologicalSpace E] (f : (ι → ℝ) → E) (hf : Continuous f)
    (hz : ∀ x, (∃ i, x i ≤ a ∨ a + 1 ≤ x i) → f x = 0) :
    Continuous (fun t : UnitAddTorus ι => f (torusRep a t)) := by
  let X := ι → Icc a (a + 1)
  let q (x : X) : UnitAddTorus ι := fun i => ((x i : ℝ) : UnitAddCircle)
  letI : CompactSpace (Icc a (a + 1)) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace X := inferInstanceAs (CompactSpace (ι → Icc a (a + 1)))
  have hq : Continuous q := continuous_pi fun i =>
    (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp (continuous_apply i))
  have hs : Function.Surjective q := by
    intro t
    refine ⟨fun i => ⟨torusRep a t i, ?_⟩, ?_⟩
    · exact Ioc_subset_Icc_self (AddCircle.equivIoc 1 a (t i)).property
    · funext i
      exact AddCircle.coe_equivIoc
  apply (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.mpr
  have hh (x : X) : f (torusRep a (q x)) = f (fun i => (x i : ℝ)) :=
    torus_lift_eq f hz _ fun i => (x i).property
  simpa only [Function.comp_def, hh] using
    (hf.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)))

private theorem mFourier_coe_formula {d : ℕ} (n : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) =
       Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Complex.ofReal_one, div_one]
  rw [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  ring_nf

open scoped SchwartzMap RealInnerProductSpace

private noncomputable def periodicChart {d : ℕ} (f : V d → ℂ) :
    UnitAddTorus (Fin d) → ℂ :=
  fun t => f (WithLp.toLp 2 (torusRep (-(1 / 2)) t))

private theorem chart_agrees {d : ℕ} (f : V d → ℂ)
    (hz : ∀ x, (∃ i, x i ≤ -(1 / 2 : ℝ) ∨ 1 / 2 ≤ x i) → f x = 0)
    (x : V d) (hx : ∀ i, x i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    periodicChart f (fun i => (x i : UnitAddCircle)) = f x := by
  have h2 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  exact torus_lift_eq (a := -(1 / 2)) (fun y => f (WithLp.toLp 2 y))
    (by intro y hy; exact hz (WithLp.toLp 2 y) (by simpa only [h2] using hy)) (WithLp.ofLp x)
    (by simpa only [h2] using hx)

private theorem chart_continuous {d : ℕ} (f : V d → ℂ) (hf : Continuous f)
    (hz : ∀ x, (∃ i, x i ≤ -(1 / 2 : ℝ) ∨ 1 / 2 ≤ x i) → f x = 0) :
    Continuous (periodicChart f) := by
  have h2 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  exact continuous_torus_lift (fun y => f (WithLp.toLp 2 y))
    (hf.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous)
    (by intro y hy; exact hz (WithLp.toLp 2 y) (by simpa only [h2] using hy))

private theorem chart_coeff {d : ℕ} (f : V d → ℂ)
    (hz : ∀ x, (∃ i, x i ≤ -(1 / 2 : ℝ) ∨ 1 / 2 ≤ x i) → f x = 0)
    (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (periodicChart f) n = (𝓕 f) (latticePoint n) := by
  let a : Fin d → ℝ := fun _ => -(1 / 2)
  let C : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)}
  have h2 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ a, Real.fourier_eq']
  simp only [a, h2]
  let G (x : V d) : ℂ := Complex.exp ((↑(-2 * Real.pi * ⟪x, latticePoint n⟫) * Complex.I)) • f x
  change (∫ x in C, UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) •
    periodicChart f (fun i => (x i : UnitAddCircle))) = ∫ x, G x
  have h₁ : ∀ x ∈ C, UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) •
      periodicChart f (fun i => (x i : UnitAddCircle)) = G (WithLp.toLp 2 x) := by
    intro x hx
    rw [chart_agrees f hz (WithLp.toLp 2 x) (fun i => Ioc_subset_Icc_self (hx i)),
      mFourier_coe_formula]
    dsimp [G, latticePoint]
    congr 2
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.neg_apply, Int.cast_neg,
      Pi.star_apply, star_trivial, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_intCast]
    ring

  rw [setIntegral_congr_fun (by
      have hC : C = ⋂ i : Fin d, (fun x : Fin d → ℝ => x i) ⁻¹' Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
        ext x; simp [C]
      rw [hC]
      exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc) h₁]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact MeasurePreserving.integral_comp' (f := MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (PiLp.volume_preserving_toLp (Fin d)) G
  · intro x hx
    have hbad : ∃ i, x i ≤ -(1 / 2 : ℝ) ∨ 1 / 2 < x i := by
      simpa only [C, mem_setOf_eq, mem_Ioc, not_forall, not_and_or, not_lt, not_le] using hx
    obtain ⟨i, hi⟩ := hbad
    simp [G, hz (WithLp.toLp 2 x) ⟨i, hi.imp id le_of_lt⟩]

private noncomputable def phase {d : ℕ} (n : Fin d → ℤ) : V d →L[ℝ] ℝ :=
  (2 * Real.pi) • innerSL ℝ (latticePoint n)

private noncomputable def trig (e : Bool) : ℝ → ℝ :=
  if e then Real.sin else Real.cos

private theorem trig_smooth (e : Bool) : ContDiff ℝ ∞ (trig e) := by
  cases e <;> simp [trig, Real.contDiff_sin, Real.contDiff_cos]

private theorem trig_deriv_le (e : Bool) (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (trig e) t‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  cases e
  · exact Real.abs_iteratedDeriv_cos_le_one n t
  · exact Real.abs_iteratedDeriv_sin_le_one n t

private noncomputable def atomCore {d : ℕ} (n : Fin d → ℤ) (e : Bool) : TestFunctions d :=
  ((outerWindow_support d).mul_right (f' := trig e ∘ phase n)).toSchwartzMap
    ((outerWindow_smooth d).mul ((trig_smooth e).comp (phase n).contDiff))

private noncomputable def atom {d : ℕ} (j n : Fin d → ℤ) (e : Bool) : TestFunctions d :=
  SchwartzMap.compCLMOfAntilipschitz ℝ
    ((ContinuousLinearMap.id ℝ (V d)).hasTemperateGrowth.add
      (Function.HasTemperateGrowth.const (-center j)))
    (isometry_add_right (-center j)).antilipschitz (atomCore n e)

private theorem atom_apply {d : ℕ} (j n : Fin d → ℤ) (e : Bool) (x : V d) :
    atom j n e x = outerWindow (x - center j) * trig e (phase n (x - center j)) := rfl

private theorem trig_phase_bound {d : ℕ} (n : Fin d → ℤ) (e : Bool) (l : ℕ) (x : V d) :
    ‖iteratedFDeriv ℝ l (trig e ∘ phase n) x‖ ≤ (2 * Real.pi * size n) ^ l := by
  have hn : ‖phase n‖ ≤ 2 * Real.pi * size n := by
    rw [phase, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      innerSL_apply_norm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_left zero_le_one
  rw [(phase n).iteratedFDeriv_comp_right (trig_smooth e) x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ 1 * (2 * Real.pi * size n) ^ l := by
      gcongr
      exact trig_deriv_le e l (phase n x)
    _ = _ := one_mul _

private theorem polynomial_atom {d : ℕ} (k l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j n : Fin d → ℤ) (e : Bool),
      SchwartzMap.seminorm ℝ k l (atom j n e) ≤ C * size j ^ k * size n ^ l := by
  let η := (outerWindow_support d).toSchwartzMap (outerWindow_smooth d)
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V d)).mp
    (outerWindow_support d).isBounded
  let R := max 1 R₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C (i : ℕ) := (l.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i η *
    (2 * Real.pi) ^ (l - i)
  have hC (i : ℕ) : 0 ≤ C i := by dsimp [C]; positivity
  refine ⟨(R + 1)^k * (∑ i ∈ Finset.range (l + 1), C i) + 1, by positivity, ?_⟩
  intro j n e
  have hsj : 1 ≤ size j := le_add_of_nonneg_right (norm_nonneg _)
  have hsn : 1 ≤ size n := le_add_of_nonneg_right (norm_nonneg _)
  apply SchwartzMap.seminorm_le_bound ℝ k l _ (by positivity)
  intro x
  let y := x - center j
  have hfun : ⇑(atom j n e) = fun x => (fun z => outerWindow z * trig e (phase n z))
      (x - center j) := funext (atom_apply j n e)
  rw [hfun, iteratedFDeriv_comp_sub (f := fun z : V d => outerWindow z * trig e (phase n z))]
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (fun z => outerWindow z * trig e (phase n z)) y‖ ≤ _
  by_cases hy : y ∈ tsupport (outerWindow (d := d))
  swap
  · have hz : iteratedFDeriv ℝ l (fun z => outerWindow z * trig e (phase n z)) y = 0 := by
      by_contra h
      exact hy (tsupport_mul_subset_left
        (tsupport_iteratedFDeriv_subset l (subset_tsupport _ h)))
    simp only [hz, norm_zero, mul_zero]
    positivity
  have hyR : ‖y‖ ≤ R := by
    have h := hR₀ hy
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_right _ _)
  have hj : ‖center j‖ = (1 / 4 : ℝ) * ‖latticePoint j‖ := by
    rw [_root_.center, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))]
  have hxy : ‖x‖ ≤ ‖y‖ + ‖center j‖ := by
    simpa [y] using norm_add_le y (center j)
  have hx : ‖x‖ ≤ (R + 1) * size j := by
    dsimp [size]
    rw [hj] at hxy
    nlinarith [norm_nonneg (latticePoint j), mul_nonneg hR.le (norm_nonneg (latticePoint j))]
  have hderiv :
      ‖iteratedFDeriv ℝ l (fun z => outerWindow z * trig e (phase n z)) y‖ ≤
        (∑ i ∈ Finset.range (l + 1), C i) * size n ^ l := by
    apply (norm_iteratedFDeriv_mul_le (outerWindow_smooth d)
      ((trig_smooth e).comp (phase n).contDiff) y (n := l) (by exact_mod_cast le_top)).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hη := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ η i y
    have ht := trig_phase_bound n e (l - i) y
    rw [mul_pow] at ht
    dsimp [C]
    calc
      _ ≤ (l.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i η *
          ((2 * Real.pi) ^ (l - i) * size n ^ (l - i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hη (by positivity)) ht (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsn (Nat.sub_le ..)) (by positivity)
  calc
    _ ≤ ((R + 1) * size j)^k * ((∑ i ∈ Finset.range (l + 1), C i) * size n^l) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) hderiv (norm_nonneg _) (by positivity)
    _ = ((R + 1)^k * (∑ i ∈ Finset.range (l + 1), C i)) * size j^k * size n^l := by
      rw [mul_pow]
      ring
    _ ≤ _ := by gcongr; linarith

private theorem latticePoint_inj (d : ℕ) : Function.Injective (@latticePoint d) := by
  intro j k h
  funext i
  have h' := congrArg (fun x : V d => x i) h
  change (j i : ℝ) = (k i : ℝ) at h'
  exact_mod_cast h'

private theorem lattice_decay (d s : ℕ) (hs : d < s) :
    Summable (fun j : Fin d → ℤ => ((1 + ‖latticePoint j‖) ^ s)⁻¹) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L := Submodule.span ℤ (range b)
  let e (j : Fin d → ℤ) : L :=
    ⟨latticePoint j, (b.mem_span_iff_repr_mem ℤ _).mpr fun i => ⟨j i, rfl⟩⟩
  have he : Function.Injective e := fun _ _ h => latticePoint_inj d (congrArg Subtype.val h)
  have hr : -(s : ℝ) < -(Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ]
    simpa [b, V] using (show -(s : ℝ) < -(d : ℝ) by exact neg_lt_neg (by exact_mod_cast hs))
  have h := (ZLattice.summable_norm_rpow L (-(s : ℝ)) hr).comp_injective he
  have hzero : Summable (fun j : Fin d → ℤ => if j = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => if_neg (by simpa using hj)
  apply (h.add hzero).of_nonneg_of_le (fun _ => by positivity)
  intro j
  change ((1 + ‖latticePoint j‖) ^ s)⁻¹ ≤
    ‖latticePoint j‖ ^ (-(s : ℝ)) + (if j = 0 then 1 else 0)
  have hz : latticePoint (0 : Fin d → ℤ) = 0 := by
    apply WithLp.ofLp_injective
    funext i
    exact Int.cast_zero
  by_cases hj : j = 0
  · subst j
    rw [hz, norm_zero, add_zero, one_pow, inv_one, if_pos rfl]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (by norm_num) _)
  · rw [if_neg hj, add_zero, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
    apply inv_anti₀
    · apply pow_pos
      refine norm_pos_iff.mpr ?_
      intro h
      apply hj
      apply latticePoint_inj d
      exact h.trans hz.symm
    · gcongr
      exact le_add_of_nonneg_left zero_le_one

private noncomputable def realCoefficient {d : ℕ} (j n : Fin d → ℤ) (e : Bool) :
    TestFunctions d →ₗ[ℝ] ℝ :=
  if e then (-Complex.imCLM.toLinearMap).comp (coefficient j n) else
    Complex.reCLM.toLinearMap.comp (coefficient j n)

private theorem complexLocalize_apply {d : ℕ} (j : Fin d → ℤ) (f : TestFunctions d) (y : V d) :
    complexLocalize j f y = ((window y * f (y + center j) : ℝ) : ℂ) := by
  change ((realLocalize j f y : ℝ) : ℂ) = _
  rw [realLocalize_apply]

private theorem windowed_series {d : ℕ} (j : Fin d → ℤ) (f : TestFunctions d) (x : V d)
    (hs : Summable fun n => coefficient j n f) :
    HasSum (fun n => realCoefficient j n false f * atom j n false x +
      realCoefficient j n true f * atom j n true x)
      (window (x - center j) * f x) := by
  let g := complexLocalize j f
  let y := x - center j
  have hz (v : V d) (hv : ∃ i, v i ≤ -(1 / 2 : ℝ) ∨ 1 / 2 ≤ v i) : g v = 0 := by
    obtain ⟨i, hi⟩ := hv
    have h : window v = 0 := window_zero ⟨i, hi.imp (fun h => h.trans (by norm_num)) (fun h => (by norm_num : (1/4 : ℝ) ≤ 1/2).trans h)⟩
    simp [g, complexLocalize_apply, h]
  let F : C(UnitAddTorus (Fin d), ℂ) := ⟨periodicChart g, chart_continuous g g.continuous hz⟩
  have hc (n : Fin d → ℤ) : UnitAddTorus.mFourierCoeff F n = coefficient j n f :=
    chart_coeff g hz n
  have hs' : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [show UnitAddTorus.mFourierCoeff F = fun n => coefficient j n f from funext hc]
    exact hs
  have hsum := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs'
    (fun i => (y i : UnitAddCircle))
  have hreal := (Complex.reCLM.hasSum hsum).mul_left (outerWindow y)
  have hterm (n : Fin d → ℤ) :
      outerWindow y * (UnitAddTorus.mFourierCoeff F n •
        UnitAddTorus.mFourier n (fun i => (y i : UnitAddCircle))).re =
      realCoefficient j n false f * atom j n false x +
        realCoefficient j n true f * atom j n true x := by
    rw [hc, mFourier_coe_formula]
    have hphase : phase n y = 2 * Real.pi * ∑ i, (n i : ℝ) * y i := by
      simp only [phase, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, latticePoint, WithLp.ofLp_toLp,
        dotProduct, Pi.star_apply, star_trivial]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hp : 2 * (Real.pi : ℂ) * Complex.I * ∑ i, (n i : ℂ) * (y i : ℂ) =
        (phase n y : ℂ) * Complex.I := by
      rw [hphase]
      push_cast
      ring
    rw [hp, smul_eq_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp [realCoefficient, atom_apply, trig, y]
    ring
  have hlimit : outerWindow y * (F (fun i => (y i : UnitAddCircle))).re =
      window y * f x := by
    by_cases h : ∀ i, |y i| ≤ (1 / 4 : ℝ)
    · rw [outerWindow_eq_one y h, one_mul]
      change (periodicChart g (fun i => (y i : UnitAddCircle))).re = _
      rw [chart_agrees g hz y (fun i => ⟨by linarith [(abs_le.mp (h i)).1],
        by linarith [(abs_le.mp (h i)).2]⟩)]
      simp [g, complexLocalize_apply, y]
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      have hw : window y = 0 := window_zero ⟨i, by
        by_contra! hb
        exact (not_le_of_gt hi) (abs_le.mpr ⟨hb.1.le, hb.2.le⟩)⟩
      by_cases hy : ∀ i, y i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
      · change outerWindow y * (periodicChart g (fun i => (y i : UnitAddCircle))).re = _
        simp [chart_agrees g hz y hy, g, complexLocalize_apply, hw]
      · simp only [mem_Icc, not_forall, not_and_or, not_le] at hy
        obtain ⟨i, hi⟩ := hy
        have ho : outerWindow y = 0 := outerWindow_zero ⟨i, hi.imp (by intro h; linarith)
          (by intro h; linarith)⟩
        simp [ho, hw]
  simpa only [ContinuousLinearMap.coe_coe, Complex.reCLM_apply, Function.comp_apply, hterm, hlimit]
    using hreal

private abbrev AtomIndex (d : ℕ) := (Fin d → ℤ) × (Fin d → ℤ) × Bool

private noncomputable def decay {d : ℕ} (r s : ℕ) (u : AtomIndex d) : ℝ :=
  (size u.1 ^ r)⁻¹ * (size u.2.1 ^ s)⁻¹

private theorem decay_nonneg {d : ℕ} (r s : ℕ) (u : AtomIndex d) : 0 ≤ decay r s u := by
  unfold decay size
  positivity

private theorem decay_summable {d r s : ℕ} (hr : d < r) (hs : d < s) :
    Summable (decay (d := d) r s) := by
  have hlat (t : ℕ) (ht : d < t) : Summable (fun j : Fin d → ℤ => (size j ^ t)⁻¹) :=
    lattice_decay d t ht
  have hnon (t : ℕ) (j : Fin d → ℤ) : 0 ≤ (size j ^ t)⁻¹ := by
    unfold size
    positivity
  have hbool : Summable (fun _ : Bool => (1 : ℝ)) := Summable.of_finite
  have hs' : Summable (fun u : (Fin d → ℤ) × Bool => (size u.1 ^ s)⁻¹) := by
    simpa only [mul_one] using (hlat s hs).mul_of_nonneg hbool (hnon s) (fun _ => zero_le_one)
  exact (hlat r hr).mul_of_nonneg hs' (hnon r) (fun u => hnon s u.1)

private theorem realCoefficient_le {d : ℕ} (j n : Fin d → ℤ) (e : Bool) (f : TestFunctions d) :
    ‖realCoefficient j n e f‖ ≤ ‖coefficient j n f‖ := by
  cases e
  · simpa [realCoefficient, Real.norm_eq_abs] using Complex.abs_re_le_norm (coefficient j n f)
  · simpa [realCoefficient, Real.norm_eq_abs] using Complex.abs_im_le_norm (coefficient j n f)

private theorem decay_mul_size {d a b : ℕ} (u : AtomIndex d) :
    decay a b u * (size u.1 ^ a * size u.2.1 ^ b) = 1 := by
  have ha : size u.1 ^ a ≠ 0 := by unfold size; positivity
  have hb : size u.2.1 ^ b ≠ 0 := by unfold size; positivity
  unfold decay
  field_simp

private theorem size_one_le {d : ℕ} (j : Fin d → ℤ) : 1 ≤ size j :=
  le_add_of_nonneg_right (norm_nonneg _)

private noncomputable def growth {d : ℕ} (r s : ℕ) (u : AtomIndex d) : ℝ :=
  size u.1 ^ r * size u.2.1 ^ s

private theorem growth_pos {d : ℕ} (r s : ℕ) (u : AtomIndex d) : 0 < growth r s u := by
  unfold growth size
  positivity

private theorem growth_add {d : ℕ} (a b r s : ℕ) (u : AtomIndex d) :
    growth (a + r) (b + s) u = growth a b u * growth r s u := by
  unfold growth
  simp only [pow_add]
  ring

private theorem scaled_le_decay {d : ℕ} (u : AtomIndex d) (a b r s : ℕ) {x y : ℝ}
    (h : growth (a + r) (b + s) u * x ≤ y) :
    growth a b u * x ≤ decay r s u * y := by
  have he : decay r s u * growth r s u = 1 := decay_mul_size u
  calc
    _ = decay r s u * (growth (a + r) (b + s) u * x) := by
      rw [growth_add, ← mul_assoc, mul_left_comm (decay r s u), he, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (decay_nonneg r s u)

private theorem decay_scale_growth {d : ℕ} (u : AtomIndex d) (a b r s : ℕ) :
    decay (a + r) (b + s) u * growth a b u = decay r s u := by
  apply mul_right_cancel₀ (ne_of_gt (growth_pos r s u))
  rw [mul_assoc, ← growth_add]
  exact (decay_mul_size u).trans (decay_mul_size u).symm

private theorem polynomial_sup {d : ℕ} (I : Finset (ℕ × ℕ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : AtomIndex d,
        (I.sup (schwartzFamily d)) (atom u.1 u.2.1 u.2.2) ≤
          C * growth (I.sup Prod.fst) (I.sup Prod.snd) u := by
  classical
  choose C hC hp using (fun i : ℕ × ℕ => polynomial_atom (d := d) i.1 i.2)
  have hsum : 0 ≤ ∑ i ∈ I, C i := Finset.sum_nonneg fun i _ => (hC i).le
  have hA : 0 < (∑ i ∈ I, C i) + 1 := by linarith
  refine ⟨_, hA, ?_⟩
  intro u
  apply Seminorm.finset_sup_apply_le (mul_nonneg hA.le (growth_pos _ _ _).le)
  intro i hi
  have hCsum : C i ≤ ∑ k ∈ I, C k := Finset.single_le_sum (fun k _ => (hC k).le) hi
  have hg : growth i.1 i.2 u ≤ growth (I.sup Prod.fst) (I.sup Prod.snd) u := by
    unfold growth
    apply mul_le_mul
    · exact pow_le_pow_right₀ (size_one_le _) (Finset.le_sup (f := Prod.fst) hi)
    · exact pow_le_pow_right₀ (size_one_le _) (Finset.le_sup (f := Prod.snd) hi)
    · unfold size
      positivity
    · unfold size
      positivity
  change SchwartzMap.seminorm ℝ i.1 i.2 (atom u.1 u.2.1 u.2.2) ≤ _
  calc
    _ ≤ C i * growth i.1 i.2 u := by
      simpa only [growth, mul_assoc] using hp i u.1 u.2.1 u.2.2
    _ ≤ _ := mul_le_mul (by linarith) hg (growth_pos _ _ _).le hA.le

private theorem summable_coefficient {d : ℕ} (j : Fin d → ℤ) (f : TestFunctions d) :
    Summable fun n => coefficient j n f := by
  obtain ⟨J, C, _, h⟩ := coefficient_decay (d := d) 0 (d + 1)
  apply Summable.of_norm_bounded
    ((lattice_decay d (d + 1) (by omega)).mul_right (C * (J.sup (schwartzFamily d)) f))
  intro n
  have hn : 0 < size n ^ (d + 1) := by
    unfold size
    positivity
  have hdiv : ‖coefficient j n f‖ ≤ (C * (J.sup (schwartzFamily d)) f) / size n ^ (d + 1) := by
    apply (le_div_iff₀ hn).mpr
    rw [mul_comm]
    change size n ^ (d + 1) * ‖coefficient j n f‖ ≤
      C * (J.sup (schwartzSeminormFamily ℝ (V d) ℝ)) f
    simpa only [pow_zero, one_mul] using h j n f
  simpa only [div_eq_mul_inv, mul_comm, size] using hdiv

private theorem summable_atom_terms {d : ℕ} (f : TestFunctions d) (k l : ℕ) :
    Summable fun u : AtomIndex d => SchwartzMap.seminorm ℝ k l
      (realCoefficient u.1 u.2.1 u.2.2 f • atom u.1 u.2.1 u.2.2) := by
  obtain ⟨A, hA, ha⟩ := polynomial_atom (d := d) k l
  obtain ⟨J, B, _, hb⟩ := coefficient_decay (d := d) (k + (d + 1)) (l + (d + 1))
  let M := B * (J.sup (schwartzFamily d)) f
  have hd := decay_summable (d := d) (r := d + 1) (s := d + 1) (by omega) (by omega)
  apply ((hd.mul_right M).mul_left A).of_nonneg_of_le (fun _ => apply_nonneg _ _)
  intro u
  have hc := scaled_le_decay u k l (d + 1) (d + 1)
    (x := ‖coefficient u.1 u.2.1 f‖) (y := M) (hb u.1 u.2.1 f)
  have ha' : SchwartzMap.seminorm ℝ k l (atom u.1 u.2.1 u.2.2) ≤ A * growth k l u := by
    simpa only [growth, mul_assoc] using ha u.1 u.2.1 u.2.2
  rw [map_smul_eq_mul]
  calc
    _ ≤ ‖coefficient u.1 u.2.1 f‖ * (A * growth k l u) :=
      mul_le_mul (realCoefficient_le _ _ _ _) ha' (apply_nonneg _ _) (norm_nonneg _)
    _ = A * (growth k l u * ‖coefficient u.1 u.2.1 f‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hA.le

private theorem hasSum_atom_terms {d : ℕ} (f : TestFunctions d) (x : V d) :
    HasSum (fun u : AtomIndex d => realCoefficient u.1 u.2.1 u.2.2 f * atom u.1 u.2.1 u.2.2 x)
      (f x) := by
  let term (u : AtomIndex d) := realCoefficient u.1 u.2.1 u.2.2 f * atom u.1 u.2.1 u.2.2 x
  have h : Summable term := by
    apply Summable.of_norm_bounded (summable_atom_terms f 0 0)
    intro u
    exact SchwartzMap.norm_le_seminorm ℝ
      (realCoefficient u.1 u.2.1 u.2.2 f • atom u.1 u.2.1 u.2.2) x
  convert h.hasSum using 1
  symm
  have hrow (j : Fin d → ℤ) : Summable (fun v : (Fin d → ℤ) × Bool => term (j, v)) :=
    h.comp_injective (i := fun v : (Fin d → ℤ) × Bool => (j, v)) (fun _ _ he => congrArg Prod.snd he)
  rw [h.tsum_prod' hrow]
  have hsplit (j : Fin d → ℤ) :
      (∑' v : (Fin d → ℤ) × Bool, term (j, v)) = window (x - center j) * f x := by
    rw [(hrow j).tsum_prod' (fun _ => Summable.of_finite)]
    simpa only [tsum_fintype, Fintype.sum_bool, term, add_comm] using
      (windowed_series j f x (summable_coefficient j f)).tsum_eq
  simp_rw [hsplit]
  rw [tsum_mul_right, (window_partition x).2, one_mul]

private theorem zero_extend_comp {ι A B : Type*} [Zero A] [Zero B]
    {e : ι → ℕ} (he : Function.Injective e) (f : ι → A) (u : A → B) (hu : u 0 = 0) :
    (fun n => u (Function.extend e f 0 n)) = Function.extend e (fun i => u (f i)) 0 := by
  classical
  funext n
  by_cases h : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := h
    rw [he.extend_apply, he.extend_apply]
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    exact hu

private theorem zero_extend_comp₂ {ι A B C : Type*} [Zero A] [Zero B] [Zero C]
    {e : ι → ℕ} (he : Function.Injective e) (f : ι → A) (g : ι → B)
    (u : A → B → C) (hu : u 0 0 = 0) :
    (fun n => u (Function.extend e f 0 n) (Function.extend e g 0 n)) =
      Function.extend e (fun i => u (f i) (g i)) 0 := by
  classical
  funext n
  by_cases h : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := h
    simp only [he.extend_apply]
  · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, hu]

private theorem pad_atoms {ι : Type*} [Countable ι] {d : ℕ} {q p : Seminorm ℝ (TestFunctions d)}
    (g : ι → TestFunctions d) (b : ι → TestFunctions d →ₗ[ℝ] ℝ) (w : ι → ℝ)
    (hg : Summable fun i => q (g i)) (hw : Summable w) (hw₀ : ∀ i, 0 ≤ w i)
    (hb : ∀ i f, ‖b i f‖ ≤ w i * p f)
    (hs : ∀ f k l, Summable fun i => SchwartzMap.seminorm ℝ k l (b i f • g i))
    (hr : ∀ f t, HasSum (fun i => b i f * g i t) (f t)) :
    ∃ (g' : ℕ → TestFunctions d) (b' : ℕ → TestFunctions d →ₗ[ℝ] ℝ) (w' : ℕ → ℝ),
      Summable (fun n => q (g' n)) ∧ Summable w' ∧ (∀ n, 0 ≤ w' n) ∧
      (∀ n f, ‖b' n f‖ ≤ w' n * p f) ∧
      (∀ f k l, Summable fun n => SchwartzMap.seminorm ℝ k l (b' n f • g' n)) ∧
      (∀ f t, (∑' n, b' n f * g' n t) = f t) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  refine ⟨Function.extend e g 0, Function.extend e b 0, Function.extend e w 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zero_extend_comp he g q (map_zero q)]
    exact ⟨_, (hasSum_extend_zero he).mpr hg.hasSum⟩
  · exact ⟨_, (hasSum_extend_zero he).mpr hw.hasSum⟩
  · intro n
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h
      simpa only [he.extend_apply] using hw₀ i
    · simp [Function.extend_apply' _ _ _ h]
  · intro n f
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h
      simpa only [he.extend_apply] using hb i f
    · simp [Function.extend_apply' _ _ _ h]
  · intro f k l
    rw [zero_extend_comp₂ he b g (fun u v => SchwartzMap.seminorm ℝ k l (u f • v)) (by simp)]
    exact ⟨_, (hasSum_extend_zero he).mpr (hs f k l).hasSum⟩
  · intro f t
    rw [zero_extend_comp₂ he b g (fun u v => u f * v t) (by simp)]
    exact ((hasSum_extend_zero he).mpr (hr f t)).tsum_eq

private theorem schwartz_atoms (d : ℕ) (I : Finset (ℕ × ℕ)) :
    ∃ (g : ℕ → TestFunctions d) (b : ℕ → TestFunctions d →ₗ[ℝ] ℝ)
      (J : Finset (ℕ × ℕ)) (w : ℕ → ℝ),
      Summable (fun n => (I.sup (schwartzFamily d)) (g n)) ∧
      Summable w ∧ (∀ n, 0 ≤ w n) ∧
      (∀ n x, ‖b n x‖ ≤ w n * (J.sup (schwartzFamily d)) x) ∧
      (∀ x k l, Summable fun n => SchwartzMap.seminorm ℝ k l (b n x • g n)) ∧
      (∀ x t, (∑' n, b n x * g n t) = x t) := by
  let r := I.sup Prod.fst
  let s := I.sup Prod.snd
  let q := d + 1
  let a := r + q
  let c := s + q
  obtain ⟨A, hA, ha⟩ := polynomial_sup (d := d) I
  obtain ⟨J, B, hB, hb⟩ := coefficient_decay (d := d) (a + q) (c + q)
  let g (u : AtomIndex d) := decay a c u • atom u.1 u.2.1 u.2.2
  let b (u : AtomIndex d) := growth a c u • realCoefficient u.1 u.2.1 u.2.2
  let w (u : AtomIndex d) := B * decay q q u
  have hd := decay_summable (d := d) (r := q) (s := q) (by dsimp [q]; omega) (by dsimp [q]; omega)
  have hw : Summable w := hd.mul_left B
  have hw₀ (u : AtomIndex d) : 0 ≤ w u := mul_nonneg hB.le (decay_nonneg q q u)
  have hg : Summable fun u => (I.sup (schwartzFamily d)) (g u) := by
    apply (hd.mul_left A).of_nonneg_of_le (fun _ => apply_nonneg _ _)
    intro u
    change (I.sup (schwartzFamily d)) (decay a c u • atom u.1 u.2.1 u.2.2) ≤ _
    rw [map_smul_eq_mul, Real.norm_of_nonneg (decay_nonneg a c u)]
    calc
      _ ≤ decay a c u * (A * growth r s u) := mul_le_mul_of_nonneg_left (ha u) (decay_nonneg a c u)
      _ = A * (decay a c u * growth r s u) := mul_left_comm _ _ _
      _ = _ := by rw [show decay a c u * growth r s u = decay q q u from decay_scale_growth u r s q q]
  have hbound (u : AtomIndex d) (f : TestFunctions d) : ‖b u f‖ ≤ w u * (J.sup (schwartzFamily d)) f := by
    change ‖growth a c u * realCoefficient u.1 u.2.1 u.2.2 f‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (growth_pos a c u).le]
    calc
      _ ≤ growth a c u * ‖coefficient u.1 u.2.1 f‖ :=
        mul_le_mul_of_nonneg_left (realCoefficient_le _ _ _ _) (growth_pos a c u).le
      _ ≤ decay q q u * (B * (J.sup (schwartzFamily d)) f) :=
        scaled_le_decay u a c q q (hb u.1 u.2.1 f)
      _ = _ := by dsimp [w]; ring
  have hcancel (u : AtomIndex d) (f : TestFunctions d) :
      b u f • g u = realCoefficient u.1 u.2.1 u.2.2 f • atom u.1 u.2.1 u.2.2 := by
    change (growth a c u * realCoefficient u.1 u.2.1 u.2.2 f) •
      (decay a c u • atom u.1 u.2.1 u.2.2) = _
    rw [smul_smul]
    congr 1
    calc
      _ = (decay a c u * growth a c u) * realCoefficient u.1 u.2.1 u.2.2 f := by ring
      _ = _ := by rw [show decay a c u * growth a c u = 1 from decay_mul_size u, one_mul]
  have hsem (f : TestFunctions d) (k l : ℕ) :
      Summable fun u => SchwartzMap.seminorm ℝ k l (b u f • g u) := by
    simpa only [hcancel] using summable_atom_terms f k l
  have hseries (f : TestFunctions d) (x : V d) : HasSum (fun u => b u f * g u x) (f x) := by
    have he (u : AtomIndex d) : b u f * g u x = realCoefficient u.1 u.2.1 u.2.2 f * atom u.1 u.2.1 u.2.2 x := by
      simpa only [SchwartzMap.smul_apply, smul_eq_mul] using
        congrArg (fun z : TestFunctions d => z x) (hcancel u f)
    simpa only [he] using hasSum_atom_terms f x
  obtain ⟨g', b', w', hg', hw', hw₀', hb', hs', hx'⟩ :=
    pad_atoms g b w hg hw hw₀ hbound hsem hseries
  exact ⟨g', b', J, w', hg', hw', hw₀', hb', hs', hx'⟩

end SchwartzDecomposition

private theorem compact_tight (d : ℕ)
    [MeasurableSpace (Distribution d)] [BorelSpace (Distribution d)]
    (μs : ℕ → ProbabilityMeasure (Distribution d)) (μ : ProbabilityMeasure (Distribution d))
    (h : weaklyConverges (weakStarTopology d) μs μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (Distribution d), IsCompact K ∧
      (μ : Measure (Distribution d)).real Kᶜ ≤ ε ∧
      ∀ n, (μs n : Measure (Distribution d)).real Kᶜ ≤ ε := by
  classical
  letI := schwartz_baire d
  let U : Set (TestFunctions d) :=
    { a | truncEval μ a ≤ ε / 2 ∧ ∀ n, truncEval (μs n) a ≤ ε / 2 }
  have hU : U ∈ 𝓝 (0 : TestFunctions d) := by
    have hu := (trunc_continuous μ).continuousAt (x := (0 : TestFunctions d)).tendsto
    have hz : truncEval μ (0 : TestFunctions d) = 0 := by simp [truncEval]
    rw [hz] at hu
    exact ((tendsto_order.mp hu).2 _ (by positivity)).mono (fun a ha => ha.le)
      |>.and (trunc_uniform μs μ h _ (by positivity))
  obtain ⟨⟨I, r⟩, hr, hrU⟩ :=
    (schwartz_withSeminorms ℝ _ ℝ).hasBasis_zero_ball.mem_iff.mp hU
  obtain ⟨g, b, J, w, hg, hw, hw₀, hb, hs, hx⟩ := schwartz_atoms d I
  let p := I.sup (schwartzFamily d)
  let C : ℝ := ∑' n, p (g n)
  have hC : 0 ≤ C := tsum_nonneg fun _ => apply_nonneg _ _
  let c := r / (C + 1)
  have hc : 0 < c := div_pos hr (by positivity)
  let u (n : ℕ) := c • g n
  let a (n : ℕ) : TestFunctions d →ₗ[ℝ] ℝ := c⁻¹ • b n
  have hterm (n : ℕ) (x : TestFunctions d) : a n x • u n = b n x • g n := by
    change (c⁻¹ • b n x) • (c • g n) = _
    simp only [smul_eq_mul, smul_smul]
    rw [mul_comm c⁻¹ (b n x), mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have hrepr (x : TestFunctions d) :
      Tendsto (fun N => ∑ n ∈ Finset.range N, a n x • u n) atTop (𝓝 x) := by
    simp only [hterm]
    have H := tendsto_seminormSum (fun n => b n x • g n) (hs x)
    have he : seminormSum (fun n => b n x • g n) (hs x) = x := by
      ext t
      change (∑' n, (b n x • g n) t) = x t
      simpa only [SchwartzMap.smul_apply, smul_eq_mul] using hx x t
    rwa [he] at H
  have ha (n : ℕ) (x : TestFunctions d) :
      ‖a n x‖ ≤ (c⁻¹ * w n) * (J.sup (schwartzFamily d)) x := by
    change ‖c⁻¹ * b n x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb n x) (by positivity)
  have hsign (N : ℕ) (s : Fin N → Bool) : signedSum u s ∈ U := by
    apply hrU
    apply ((I.sup (schwartzFamily d)).mem_ball_zero).mpr
    change p (signedSum u s) < r
    calc
      _ ≤ ∑ i : Fin N, p ((if s i then (1 : ℝ) else -1) • u i.val) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
      _ = ∑ i : Fin N, c * p (g i.val) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hc.le]
        cases h : s i <;> simp [h]
      _ ≤ c * C := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => p (g i))]
        exact mul_le_mul_of_nonneg_left ((hg.sum_le_tsum (Finset.range N) (fun _ _ =>
          apply_nonneg _ _))) hc.le
      _ < r := by
        dsimp [c]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  obtain ⟨K, hK, hcover⟩ := atomic_compact u a J (fun n => c⁻¹ * w n)
    (hw.mul_left _) (fun n => mul_nonneg (by positivity) (hw₀ n)) ha hrepr
  have hsub : Kᶜ ⊆ {T : Distribution d | ∃ n, 1 < |T (u n)|} := by
    intro T hT
    by_contra! hbad
    exact hT (hcover T (by simpa using hbad))
  have hbound (ν : ProbabilityMeasure (Distribution d))
      (hν : ∀ N (s : Fin N → Bool), truncEval ν (signedSum u s) ≤ ε / 2) :
      (ν : Measure (Distribution d)).real Kᶜ ≤ ε := by
    have H := (measureReal_mono hsub).trans (bad_coordinates_bound ν u (ε / 2) (by positivity) hν)
    linarith
  exact ⟨K, hK, hbound μ (fun N s => (hsign N s).1),
    fun n => hbound (μs n) (fun N s => (hsign N s).2 n)⟩

private theorem weak_approx (d : ℕ) (K : Set (Distribution d)) (hK : IsCompact K)
    (F : Distribution d → ℝ) (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Distribution d → ℝ, @Continuous _ _ (weakStarTopology d) _ G ∧
      Continuous G ∧ (∀ x, |G x| ≤ C) ∧ ∀ x ∈ K, |F x - G x| ≤ δ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : C(K, WeakDual ℝ (TestFunctions d)) :=
    ⟨fun x => StrongDual.toWeakDual x.val,
      WeakDual.continuous_of_continuous_eval fun a =>
        (show Continuous (fun x : Distribution d => x a) from continuous_eval_const a).comp
          continuous_subtype_val⟩
  let r : C(WeakDual ℝ (TestFunctions d), ℝ) →ₐ[ℝ] C(K, ℝ) :=
    ContinuousMap.compStarAlgHom' ℝ ℝ e
  let A : Subalgebra ℝ C(K, ℝ) := r.range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : Distribution d) ≠ y := fun h => hxy (Subtype.ext h)
    have hex : ∃ a : TestFunctions d, (x : Distribution d) a ≠ (y : Distribution d) a := by
      by_contra! hh
      exact hne (ContinuousLinearMap.ext hh)
    obtain ⟨a, ha⟩ := hex
    let ev : C(WeakDual ℝ (TestFunctions d), ℝ) :=
      ⟨fun z => z a, WeakDual.eval_continuous a⟩
    simp only [Set.mem_image, SetLike.mem_coe, exists_exists_and_eq_and]
    exact ⟨r ev, (show r ev ∈ r.range from ⟨ev, rfl⟩), ha⟩
  obtain ⟨⟨g, hg⟩, happ⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
      (fun x : K => F x) (hF.comp continuous_subtype_val) δ hδ
  obtain ⟨G, hG⟩ := hg
  let clip : ℝ → ℝ := fun t => max (-C) (min C t)
  have hc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have h₀ : 0 ≤ C := (abs_nonneg (F 0)).trans (hC 0)
  have hw : @Continuous _ _ (weakStarTopology d) _
      (fun x : Distribution d => StrongDual.toWeakDual x) :=
    continuous_induced_dom
  have hs : Continuous (fun x : Distribution d => StrongDual.toWeakDual x) :=
    WeakDual.continuous_of_continuous_eval fun a => continuous_eval_const a
  refine ⟨fun x => clip (G (StrongDual.toWeakDual x)),
    @Continuous.comp _ _ _ (weakStarTopology d) _ _ _ (fun y => clip (G y))
      (hc.comp G.continuous) hw, hc.comp (G.continuous.comp hs), ?_, ?_⟩
  · intro x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro x hx
    have ha := happ ⟨x, hx⟩
    change ‖g ⟨x, hx⟩ - F x‖ < δ at ha
    rw [← hG] at ha
    change ‖G (StrongDual.toWeakDual x) - F x‖ < δ at ha
    rw [Real.norm_eq_abs, abs_lt] at ha
    have hb := abs_le.mp (hC x)
    apply abs_le.mpr
    constructor <;> dsimp [clip]
    · have hn : max (-C) (min C (G (StrongDual.toWeakDual x))) ≤ F x + δ := by
        exact max_le (by linarith) ((min_le_right _ _).trans (by linarith [ha.2]))
      linarith
    · have hn : F x - δ ≤ max (-C) (min C (G (StrongDual.toWeakDual x))) := by
        exact (le_min (by linarith) (by linarith [ha.1])).trans (le_max_right _ _)
      linarith

private theorem integral_approx {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : ProbabilityMeasure X) {K : Set X} (hK : MeasurableSet K)
    {F G : X → ℝ} (hF : Continuous F) (hG : Continuous G)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hFC : ∀ x, |F x| ≤ C) (hGC : ∀ x, |G x| ≤ C)
    (hFG : ∀ x ∈ K, |F x - G x| ≤ δ)
    (hν : (ν : Measure X).real Kᶜ ≤ δ) :
    |(∫ x, F x ∂(ν : Measure X)) - ∫ x, G x ∂(ν : Measure X)| ≤ δ + 2 * C * δ := by
  let m : Measure X := ν
  change m.real Kᶜ ≤ δ at hν
  have hFi : Integrable F m :=
    (integrable_const C).mono' hF.measurable.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hFC x)
  have hGi : Integrable G m :=
    (integrable_const C).mono' hG.measurable.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hGC x)
  have hin : ‖∫ x in K, F x - G x ∂m‖ ≤ δ * m.real K :=
    norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top m K)
      (ae_of_all _ fun x hx => by simpa [Real.norm_eq_abs] using hFG x hx)
  have hout : ‖∫ x in Kᶜ, F x - G x ∂m‖ ≤ (2 * C) * m.real Kᶜ :=
    norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top m Kᶜ)
      (ae_of_all _ fun x _ => by
        rw [Real.norm_eq_abs]
        calc
          |F x - G x| ≤ |F x| + |G x| := abs_sub _ _
          _ ≤ 2 * C := by linarith [hFC x, hGC x])
  have hmass : m.real K ≤ 1 := by
    simpa using (measureReal_mono (μ := m) (subset_univ K))
  change |(∫ x, F x ∂m) - ∫ x, G x ∂m| ≤ _
  rw [← integral_sub hFi hGi]
  change |∫ x, (F - G) x ∂m| ≤ _
  rw [← integral_add_compl hK (hFi.sub hGi), ← Real.norm_eq_abs]
  calc
    _ ≤ ‖∫ x in K, F x - G x ∂m‖ + ‖∫ x in Kᶜ, F x - G x ∂m‖ := norm_add_le _ _
    _ ≤ δ * m.real K + (2 * C) * m.real Kᶜ := add_le_add hin hout
    _ ≤ δ + 2 * C * δ := by
      have hi : δ * m.real K ≤ δ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass hδ
      exact add_le_add hi (mul_le_mul_of_nonneg_left hν (by positivity))

theorem OMA.solution : type_of% @OMA.S_mo_202088.main := by
  intro d
  letI : MeasurableSpace (Distribution d) := borel (Distribution d)
  letI : BorelSpace (Distribution d) := ⟨rfl⟩
  intro μs μ h F hF
  rintro ⟨C, hC⟩
  have h₀ : 0 ≤ C := (abs_nonneg (F 0)).trans (hC 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (8 * (1 + 2 * C))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, hμ, hμs⟩ := compact_tight d μs μ h δ hδ
  obtain ⟨G, hGw, hGs, hGC, hFG⟩ := weak_approx d K hK F hF hC hδ
  have hG := (Metric.tendsto_nhds.mp (h G hGw ⟨C, hGC⟩)) (ε / 2) (by positivity)
  have hm := integral_approx μ hK.isClosed.measurableSet hF hGs h₀ hδ.le hC hGC hFG hμ
  filter_upwards [hG] with n hn
  have hmn := integral_approx (μs n) hK.isClosed.measurableSet hF hGs h₀ hδ.le hC hGC hFG (hμs n)
  have hδeq : δ + 2 * C * δ = ε / 8 := by
    dsimp [δ]
    have : 1 + 2 * C ≠ 0 := by positivity
    field_simp
    <;> ring
  rw [hδeq] at hm hmn
  have ht := dist_triangle4 (∫ x, F x ∂(μs n : Measure (Distribution d)))
    (∫ x, G x ∂(μs n : Measure (Distribution d)))
    (∫ x, G x ∂(μ : Measure (Distribution d)))
    (∫ x, F x ∂(μ : Measure (Distribution d)))
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm
    (∫ x, G x ∂(μ : Measure (Distribution d)))] at ht
  rw [Real.dist_eq] at hn ⊢
  linarith

