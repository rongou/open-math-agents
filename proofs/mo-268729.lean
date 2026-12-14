import OMAStatements.S_mo_268729
import Mathlib

open MeasureTheory Set

namespace OMA.S_mo_268729_proof

open OMA.S_mo_268729

theorem bary0 : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
    ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → E),
    Integrable f μ → ∫ x, f x ∂μ = 0 → (0 : E) ∈ convexHull ℝ (range f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ hn α _ μ _ f hf h0
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure μ
  by_contra hm
  have key : ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ x, ℓ (f x) ≤ 0 := by
    by_cases hint : (interior (convexHull ℝ (range f))).Nonempty
    · obtain ⟨ℓ, u, hne, h1, h2⟩ := geometric_hahn_banach_of_nonempty_interior
        (convex_convexHull ℝ (range f)) (convex_singleton (0 : E))
        (Set.disjoint_singleton_right.2 (fun h => hm (interior_subset h))) hint
        (singleton_nonempty 0)
      refine ⟨ℓ, hne, fun x => ?_⟩
      have a1 := h1 (f x) (subset_convexHull ℝ _ (mem_range_self x))
      have a2 := h2 0 rfl
      simp only [map_zero] at a2
      linarith
    · have hspan : affineSpan ℝ (range f) ≠ ⊤ := fun h =>
        hint (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 h)
      have hne' : ((affineSpan ℝ (range f) : AffineSubspace ℝ E) : Set E).Nonempty :=
        ⟨f x0, subset_affineSpan ℝ _ (mem_range_self x0)⟩
      have hdir : vectorSpan ℝ (range f) < ⊤ := by
        rw [← direction_affineSpan]
        refine lt_top_iff_ne_top.2 (fun h => hspan ?_)
        exact (AffineSubspace.direction_eq_top_iff_of_nonempty hne').1 h
      obtain ⟨ℓ0, hℓ0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hdir
      let ℓ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ0
      have hconst : ∀ x, ℓ (f x) = ℓ (f x0) := by
        intro x
        have hv := hker (vsub_mem_vectorSpan ℝ (mem_range_self x) (mem_range_self x0))
        rw [LinearMap.mem_ker] at hv
        have : ℓ0 (f x) - ℓ0 (f x0) = 0 := by
          rw [← map_sub]; exact hv
        show ℓ0 (f x) = ℓ0 (f x0)
        linarith
      have hint0 : ℓ (f x0) = 0 := by
        have e1 : ∫ x, ℓ (f x) ∂μ = ℓ (∫ x, f x ∂μ) := ℓ.integral_comp_comm hf
        rw [h0, map_zero] at e1
        simp_rw [hconst] at e1
        simpa using e1
      refine ⟨ℓ, ?_, fun x => by rw [hconst x, hint0]⟩
      intro h
      apply hℓ0
      ext v
      have := congrArg (fun L : E →L[ℝ] ℝ => L v) h
      simpa [ℓ] using this
  obtain ⟨ℓ, hne, hle⟩ := key
  have hint1 : ∫ x, ℓ (f x) ∂μ = 0 := by
    rw [ℓ.integral_comp_comm hf, h0, map_zero]
  have hae : ∀ᵐ x ∂μ, ℓ (f x) = 0 := by
    have hi : Integrable (fun x => -ℓ (f x)) μ := (ℓ.integrable_comp hf).neg
    have := (integral_eq_zero_iff_of_nonneg (f := fun x => -ℓ (f x))
      (fun x => by simp only [Pi.zero_apply]; linarith [hle x]) hi).1
      (by rw [integral_neg, hint1, neg_zero])
    filter_upwards [this] with x hx
    simpa using hx
  obtain ⟨x1, hx1⟩ := hae.exists
  let g : α → E := fun x => if ℓ (f x) = 0 then f x else f x1
  have hfg : g =ᵐ[μ] f := by
    filter_upwards [hae] with x hx
    simp [g, hx]
  have hg : Integrable g μ := hf.congr hfg.symm
  have hg0 : ∫ x, g x ∂μ = 0 := by rw [integral_congr_ae hfg, h0]
  let K := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
  have hgK : ∀ x, g x ∈ K := by
    intro x
    show ℓ (g x) = 0
    by_cases hx : ℓ (f x) = 0
    · simp [g, hx]
    · simp [g, hx, hx1]
  have hrange : range g ⊆ range f := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : ℓ (f x) = 0
    · simp [g, hx]
    · simp only [g, hx, if_false]; exact mem_range_self x1
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl K
  let P : E →L[ℝ] K := LinearMap.toContinuousLinearMap (Submodule.projectionOnto K K' hK')
  have hP : ∀ x, ((P (g x) : K) : E) = g x := by
    intro x
    have := Submodule.projectionOnto_apply_left hK' ⟨g x, hgK x⟩
    simp only [P, LinearMap.coe_toContinuousLinearMap']
    rw [this]
  have hdim : Module.finrank ℝ K < n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (ℓ : E →ₗ[ℝ] ℝ)
    have hne2 : (ℓ : E →ₗ[ℝ] ℝ) ≠ 0 := by
      intro h; apply hne; ext v; exact congrArg (fun L : E →ₗ[ℝ] ℝ => L v) h
    have h2 : LinearMap.range (ℓ : E →ₗ[ℝ] ℝ) = ⊤ := Module.Dual.range_eq_top_of_ne_zero hne2
    rw [h2, finrank_top, Module.finrank_self] at h1
    have h3 : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) := rfl
    omega
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hzero := ih _ hdim K rfl μ (fun x => P (g x)) (P.integrable_comp hg)
    (by rw [P.integral_comp_comm hg, hg0, map_zero])
  apply hm
  have himg := LinearMap.image_convexHull (K.subtype) (range fun x => P (g x))
  have h0mem : (0 : E) ∈ (K.subtype) '' convexHull ℝ (range fun x => P (g x)) :=
    ⟨0, hzero, map_zero _⟩
  rw [himg] at h0mem
  have hr : (K.subtype) '' (range fun x => P (g x)) = range g := by
    rw [← range_comp]
    congr 1
    funext x
    exact hP x
  rw [hr] at h0mem
  exact convexHull_mono hrange h0mem


theorem bary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → E)
    (hf : Integrable f μ) : ∫ x, f x ∂μ ∈ convexHull ℝ (range f) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set c := ∫ x, f x ∂μ
  have h0 := bary0 _ E rfl μ (fun x => f x - c) (hf.sub (integrable_const c))
    (by rw [integral_sub hf (integrable_const c)]; simp [c])
  have himg := AffineMap.image_convexHull ((AffineEquiv.constVAdd ℝ E c).toAffineMap)
    (range fun x => f x - c)
  have hmem : c ∈ ((AffineEquiv.constVAdd ℝ E c).toAffineMap) ''
      convexHull ℝ (range fun x => f x - c) := ⟨0, h0, by simp⟩
  rw [himg] at hmem
  have hr : ((AffineEquiv.constVAdd ℝ E c).toAffineMap) '' (range fun x => f x - c) = range f := by
    rw [← range_comp]
    congr 1
    funext x
    simp
  rwa [hr] at hmem

/-- Product of finitely supported measures. -/
theorem pi_discrete {ι : Fin 3 → Type} [∀ j, Fintype (ι j)] (c : ∀ j, ι j → ℝ) (pos : ∀ j, ι j → ℝ)
    (hc : ∀ j t, 0 ≤ c j t) (hsum : ∀ j, ∑ t, c j t = 1) (S : Set (Fin 3 → ℝ)) :
    Measure.pi (fun j => ∑ t, ENNReal.ofReal (c j t) • Measure.dirac (pos j t)) S =
      ∑ a : (∀ j, ι j), (∏ j, ENNReal.ofReal (c j (a j))) * S.indicator 1 (fun j => pos j (a j)) := by
  have hprob : ∀ j, IsProbabilityMeasure
      (∑ t, ENNReal.ofReal (c j t) • Measure.dirac (pos j t) : Measure ℝ) := by
    intro j
    constructor
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hc j t), hsum j, ENNReal.ofReal_one]
  have key : Measure.pi (fun j => ∑ t, ENNReal.ofReal (c j t) • Measure.dirac (pos j t)) =
      ∑ a : (∀ j, ι j), (∏ j, ENNReal.ofReal (c j (a j))) • Measure.dirac (fun j => pos j (a j)) := by
    refine ((Measure.pi_eq (μ := fun j => ∑ t, ENNReal.ofReal (c j t) • Measure.dirac (pos j t))
      (fun s hs => ?_)).symm).symm
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    simp_rw [Measure.dirac_apply' _ (hs _)]
    by_cases h : ∀ j, pos j (a j) ∈ s j
    · rw [Set.indicator_of_mem (by simpa [Set.mem_univ_pi] using h)]
      simp [Set.indicator_of_mem (h _)]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      rw [Set.indicator_of_notMem (by simp only [Set.mem_univ_pi, not_forall]; exact ⟨j, hj⟩)]
      rw [eq_comm]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj]
  rw [key]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply]

theorem disc_prob {ι : Type} [Fintype ι] (c : ι → ℝ) (pos : ι → ℝ)
    (hc : ∀ t, 0 ≤ c t) (hsum : ∑ t, c t = 1) :
    IsProbabilityMeasure (∑ t, ENNReal.ofReal (c t) • Measure.dirac (pos t) : Measure ℝ) := by
  constructor
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hc t), hsum, ENNReal.ofReal_one]

theorem dir2 (w : Fin 3 → Fin 21 → ℝ) (hw0 : ∀ i j, 0 ≤ w i j)
    (hw1 : ∀ i, Finset.univ.sum (w i) = 1) (p : Ranking → ℝ)
    (hwp : ∀ π : Ranking, orderingPolynomial w π = p π) : realizable p := by
  refine ⟨fun j => ∑ t, ENNReal.ofReal (w j t) • Measure.dirac (((t : ℕ) : ℝ)),
    fun j => disc_prob _ _ (hw0 j) (hw1 j), fun π => ?_⟩
  rw [pi_discrete (ι := fun _ => Fin 21) w (fun _ t => ((t : ℕ) : ℝ)) hw0 hw1, ← hwp π]
  simp only [orderingPolynomial]
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => by
    split_ifs
    · exact Finset.prod_nonneg (fun i _ => hw0 _ _)
    · exact le_refl 0)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : a (π 0) < a (π 1) ∧ a (π 1) < a (π 2)
  · rw [if_pos h, Set.indicator_of_mem, ENNReal.ofReal_prod_of_nonneg (fun i _ => hw0 _ _)]
    · simp
    · simp only [orderEvent, Set.mem_setOf_eq, Nat.cast_lt, Fin.val_fin_lt]
      exact h
  · rw [if_neg h, Set.indicator_of_notMem]
    · simp
    · simp only [orderEvent, Set.mem_setOf_eq, Nat.cast_lt, Fin.val_fin_lt]
      exact h


theorem pi_update_formula (m : Fin 3 → Measure ℝ) (hm : ∀ j, IsProbabilityMeasure (m j))
    (i : Fin 3) (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Set (Fin 3 → ℝ))
    (hS : MeasurableSet S) :
    Measure.pi (Function.update m i ν) S =
      ∫⁻ x, (Measure.pi fun j : Fin 2 => m (i.succAbove j))
        (Prod.mk x ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm ⁻¹' S)) ∂ν := by
  have hsf : ∀ j, SigmaFinite (Function.update m i ν j) := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne hj]; infer_instance
  have mp := measurePreserving_piFinSuccAbove (fun j => Function.update m i ν j) i
  have hS' : S = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i) ⁻¹'
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm ⁻¹' S) := by
    ext x; simp
  conv_lhs => rw [hS']
  rw [mp.measure_preimage_equiv]
  have h2 : (fun j : Fin 2 => Function.update m i ν (i.succAbove j)) = fun j => m (i.succAbove j) :=
    funext fun j => Function.update_of_ne (Fin.succAbove_ne i j) _ _
  simp only [Function.update_self, h2]
  exact Measure.prod_apply ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.measurable hS)

theorem card_ranking : Fintype.card Ranking = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

theorem replace (m : Fin 3 → Measure ℝ) (hm : ∀ j, IsProbabilityMeasure (m j)) (i : Fin 3)
    (S : Ranking → Set (Fin 3 → ℝ)) (hS : ∀ π, MeasurableSet (S π)) :
    ∃ (ι : Type) (_ : Fintype ι) (c z : ι → ℝ), Fintype.card ι ≤ 7 ∧ (∀ t, 0 ≤ c t) ∧
      ∑ t, c t = 1 ∧ ∀ π, Measure.pi (Function.update m i
        (∑ t, ENNReal.ofReal (c t) • Measure.dirac (z t))) (S π) = Measure.pi m (S π) := by
  set rest := Measure.pi fun j : Fin 2 => m (i.succAbove j)
  set T : Ranking → Set (ℝ × (Fin 2 → ℝ)) :=
    fun π => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm ⁻¹' S π with hTdef
  have hT : ∀ π, MeasurableSet (T π) := fun π =>
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.measurable (hS π)
  set G : Ranking → ℝ → ENNReal := fun π x => rest (Prod.mk x ⁻¹' T π) with hGdef
  have hGm : ∀ π, Measurable (G π) := fun π => measurable_measure_prodMk_left (hT π)
  have hG1 : ∀ π x, G π x ≤ 1 := fun π x => prob_le_one
  have hGne : ∀ π x, G π x ≠ ⊤ := fun π x => ne_top_of_le_ne_top ENNReal.one_ne_top (hG1 π x)
  have hform : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (π : Ranking),
      Measure.pi (Function.update m i ν) (S π) = ∫⁻ x, G π x ∂ν :=
    fun ν _ π => pi_update_formula m hm i ν (S π) (hS π)
  let F : ℝ → (Ranking → ℝ) := fun x π => (G π x).toReal
  have hFm : Measurable F := measurable_pi_lambda _ (fun π => (hGm π).ennreal_toReal)
  have hFi : Integrable F (m i) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun π => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hG1 π x)
  have hv := bary (m i) F hFi
  obtain ⟨ι, hι, zz, w, hz, hai, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hv
  have hx : ∀ t, ∃ x, F x = zz t := fun t => hz (mem_range_self t)
  choose x hxt using hx
  have hcard : Fintype.card ι ≤ 7 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (range zz))
    rw [Module.finrank_fintype_fun_eq_card, card_ranking] at h2
    omega
  refine ⟨ι, hι, w, x, hcard, fun t => (hw0 t).le, hw1, fun π => ?_⟩
  have hprob := disc_prob w x (fun t => (hw0 t).le) hw1
  have hmi : m = Function.update m i (m i) := (Function.update_eq_self i m).symm
  rw [hform, hmi, hform]
  -- left side: finite sum
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  -- right side
  have hint : ∫⁻ y, G π y ∂(m i) = ENNReal.ofReal (∫ y, F y π ∂(m i)) := by
    rw [integral_toReal (hGm π).aemeasurable (Filter.Eventually.of_forall fun y =>
      lt_of_le_of_lt (hG1 π y) ENNReal.one_lt_top)]
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (by
      calc ∫⁻ y, G π y ∂(m i) ≤ ∫⁻ _, 1 ∂(m i) := lintegral_mono (hG1 π)
        _ = 1 := by simp))]
  rw [hint]
  have hcomp : ∫ y, F y π ∂(m i) = (∫ y, F y ∂(m i)) π := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ranking => ℝ) π).integral_comp_comm hFi
    simpa using this
  rw [hcomp, ← hsum, Finset.sum_apply]
  rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (hw0 t).le (by rw [← hxt t]; exact ENNReal.toReal_nonneg))]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, ← hxt t, F]
  rw [ENNReal.ofReal_mul (hw0 t).le, ENNReal.ofReal_toReal (hGne π (x t))]

theorem orderEvent_meas (π : Ranking) : MeasurableSet (orderEvent π) :=
  (measurableSet_lt (measurable_pi_apply (π 0)) (measurable_pi_apply (π 1))).inter
    (measurableSet_lt (measurable_pi_apply (π 1)) (measurable_pi_apply (π 2)))

theorem upd_prob (m : Fin 3 → Measure ℝ) (hm : ∀ j, IsProbabilityMeasure (m j)) (i : Fin 3)
    (ν : Measure ℝ) (hν : IsProbabilityMeasure ν) :
    ∀ j, IsProbabilityMeasure (Function.update m i ν j) := by
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact hν
  · rw [Function.update_of_ne hj]; exact hm j

/-- Three discrete measures on a common finite index type. -/
theorem discretize (μ : Fin 3 → Measure ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : Fin 3 → ι → ℝ) (pos : ι → ℝ), Fintype.card ι ≤ 21 ∧
      (∀ j t, 0 ≤ c j t) ∧ (∀ j, ∑ t, c j t = 1) ∧
      ∀ π, Measure.pi (fun j => ∑ t, ENNReal.ofReal (c j t) • Measure.dirac (pos t)) (orderEvent π) =
        Measure.pi μ (orderEvent π) := by
  obtain ⟨ι0, h0, c0, z0, hk0, hc0, hs0, e0⟩ := replace μ hμ 0 orderEvent orderEvent_meas
  set m1 := Function.update μ 0 (∑ t, ENNReal.ofReal (c0 t) • Measure.dirac (z0 t)) with hm1
  have hp1 := upd_prob μ hμ 0 _ (disc_prob c0 z0 hc0 hs0)
  obtain ⟨ι1, h1, c1, z1, hk1, hc1, hs1, e1⟩ := replace m1 hp1 1 orderEvent orderEvent_meas
  set m2 := Function.update m1 1 (∑ t, ENNReal.ofReal (c1 t) • Measure.dirac (z1 t)) with hm2
  have hp2 := upd_prob m1 hp1 1 _ (disc_prob c1 z1 hc1 hs1)
  obtain ⟨ι2, h2, c2, z2, hk2, hc2, hs2, e2⟩ := replace m2 hp2 2 orderEvent orderEvent_meas
  set m3 := Function.update m2 2 (∑ t, ENNReal.ofReal (c2 t) • Measure.dirac (z2 t)) with hm3
  let c : Fin 3 → (ι0 ⊕ (ι1 ⊕ ι2)) → ℝ :=
    ![Sum.elim c0 0, Sum.elim 0 (Sum.elim c1 0), Sum.elim 0 (Sum.elim 0 c2)]
  let pos : (ι0 ⊕ (ι1 ⊕ ι2)) → ℝ := Sum.elim z0 (Sum.elim z1 z2)
  have hc : ∀ j t, 0 ≤ c j t := by
    intro j t
    fin_cases j <;> rcases t with t | t | t <;> simp [c, hc0, hc1, hc2]
  have hs : ∀ j, ∑ t, c j t = 1 := by
    intro j
    fin_cases j <;> simp [c, Fintype.sum_sum_type, hs0, hs1, hs2]
  have hm3eq : (fun j => ∑ t, ENNReal.ofReal (c j t) • Measure.dirac (pos t)) = m3 := by
    funext j
    fin_cases j <;> simp [c, pos, m3, m2, m1, Fintype.sum_sum_type, Function.update]
  refine ⟨ι0 ⊕ (ι1 ⊕ ι2), inferInstance, c, pos, ?_, hc, hs, fun π => ?_⟩
  · simp only [Fintype.card_sum]; omega
  · rw [hm3eq, e2 π, e1 π, e0 π]

theorem dir1 (p : Ranking → ℝ) (hp0 : ∀ π, 0 ≤ p π) (hr : realizable p) :
    ∃ w : Fin 3 → Fin 21 → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i, Finset.univ.sum (w i) = 1) ∧
      ∀ π : Ranking, orderingPolynomial w π = p π := by
  classical
  obtain ⟨μ, hμ, hμp⟩ := hr
  obtain ⟨ι, hι, c, pos, hcard, hc, hs, he⟩ := discretize μ hμ
  let T : Finset ℝ := Finset.univ.image pos
  have hT : T.card ≤ 21 := Finset.card_image_le.trans (by simpa using hcard)
  let r : ℝ → ℕ := fun x => (T.filter (· < x)).card
  have hrT : ∀ x ∈ T, r x < T.card := fun x hx =>
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, lt_irrefl x⟩)
  have hmono : ∀ x ∈ T, ∀ y, x < y → r x < r y := by
    intro x hx y hxy
    have hsub : T.filter (· < x) ⊆ T.filter (· < y) := by
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hxy⟩
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset hsub).2 ⟨x, ?_, ?_⟩
    · simp [hx, hxy]
    · simp
  have hmono' : ∀ x y, y ≤ x → r y ≤ r x := by
    intro x y hyx
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_of_lt_of_le hz.2 hyx⟩
  let rk : ℝ → Fin 21 := fun x => ⟨min (r x) 20, by omega⟩
  have hrk : ∀ x ∈ T, ((rk x : Fin 21) : ℕ) = r x := by
    intro x hx
    have := hrT x hx
    show min (r x) 20 = r x
    omega
  have hlt : ∀ x ∈ T, ∀ y ∈ T, (x < y ↔ rk x < rk y) := by
    intro x hx y hy
    rw [Fin.lt_def, hrk x hx, hrk y hy]
    constructor
    · exact hmono x hx y
    · intro h
      by_contra h'
      have := hmono' x y (not_lt.1 h')
      omega
  have hpos : ∀ t, pos t ∈ T := fun t => Finset.mem_image_of_mem pos (Finset.mem_univ t)
  let w : Fin 3 → Fin 21 → ℝ := fun j k => ∑ t, if rk (pos t) = k then c j t else 0
  refine ⟨w, ?_, ?_, fun π => ?_⟩
  · intro j k
    exact Finset.sum_nonneg (fun t _ => by split_ifs; exacts [hc j t, le_rfl])
  · intro j
    simp only [w]
    rw [Finset.sum_comm]
    simp [hs j]
  · have h1 := hμp π
    rw [← he π, pi_discrete (ι := fun _ => ι) c (fun _ => pos) hc hs] at h1
    have hprod : ∀ b : Fin 3 → Fin 21, ∏ j, (∑ t, if rk (pos t) = b j then c j t else 0) =
        ∑ a : Fin 3 → ι, if (fun j => rk (pos (a j))) = b then ∏ j, c j (a j) else 0 := by
      intro b
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.prod_ite_zero]
      congr 1
      simp [funext_iff]
    have hcond : ∀ a : Fin 3 → ι,
        ((rk (pos (a (π 0))) < rk (pos (a (π 1))) ∧ rk (pos (a (π 1))) < rk (pos (a (π 2)))) ↔
          (fun j => pos (a j)) ∈ orderEvent π) := by
      intro a
      simp only [orderEvent, Set.mem_setOf_eq]
      rw [← hlt _ (hpos _) _ (hpos _), ← hlt _ (hpos _) _ (hpos _)]
    have key : orderingPolynomial w π = ∑ a : Fin 3 → ι,
        if (fun j => pos (a j)) ∈ orderEvent π then ∏ j, c j (a j) else 0 := by
      simp only [orderingPolynomial, w]
      simp_rw [hprod]
      have step : ∀ b : Fin 3 → Fin 21,
          (if b (π 0) < b (π 1) ∧ b (π 1) < b (π 2) then
            ∑ a : Fin 3 → ι, (if (fun j => rk (pos (a j))) = b then ∏ j, c j (a j) else 0) else 0) =
          ∑ a : Fin 3 → ι, (if (fun j => rk (pos (a j))) = b then
            (if b (π 0) < b (π 1) ∧ b (π 1) < b (π 2) then ∏ j, c j (a j) else 0) else 0) := by
        intro b
        split_ifs with hb
        · rfl
        · simp
      simp_rw [step]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      by_cases h : (fun j => pos (a j)) ∈ orderEvent π
      · rw [if_pos h, if_pos ((hcond a).2 h)]
      · rw [if_neg h, if_neg (fun h' => h ((hcond a).1 h'))]
    rw [key]
    have hnn : ∀ a : Fin 3 → ι,
        0 ≤ (if (fun j => pos (a j)) ∈ orderEvent π then ∏ j, c j (a j) else 0) := by
      intro a
      split_ifs
      · exact Finset.prod_nonneg (fun j _ => hc j (a j))
      · exact le_rfl
    have : ENNReal.ofReal (∑ a : Fin 3 → ι,
        if (fun j => pos (a j)) ∈ orderEvent π then ∏ j, c j (a j) else 0) = ENNReal.ofReal (p π) := by
      rw [← h1, ENNReal.ofReal_sum_of_nonneg (fun a _ => hnn a)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases h : (fun j => pos (a j)) ∈ orderEvent π
      · rw [if_pos h, Set.indicator_of_mem h, ENNReal.ofReal_prod_of_nonneg (fun j _ => hc j (a j))]
        simp
      · rw [if_neg h, Set.indicator_of_notMem h]
        simp
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg (fun a _ => hnn a)) (hp0 π)).1 this

end OMA.S_mo_268729_proof

open OMA.S_mo_268729_proof in
theorem OMA.solution : type_of% @OMA.S_mo_268729.main := by
  intro p hp0 _
  exact ⟨dir1 p hp0, fun ⟨w, hw0, hw1, hwp⟩ => dir2 w hw0 hw1 p hwp⟩
