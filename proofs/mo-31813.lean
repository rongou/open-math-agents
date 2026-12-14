import OMAStatements.S_mo_31813
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/- Crux. For all types E and M with instances NormedAddCommGroup E,
   NormedSpace ℝ E, FiniteDimensional ℝ E, TopologicalSpace M, ChartedSpace E M,
   T2Space M, SecondCountableTopology M, and IsManifold 𝓘(ℝ, E) ∞ M,
   write I = 𝓘(ℝ, E). Then
   ∀ x₀ : M,
     ∃ (C : List (SmoothOneForm (M := M) I) → M → ℝ)
       (L : (y : M) → List (ℝ × SmoothPath I y x₀)),
       (∀ w, ContMDiff I 𝓘(ℝ, ℝ) ∞ (C w)) ∧
       (∀ y, C [] y = 1) ∧
       (∀ y, Nonempty (SmoothPath I x₀ y) →
         (List.map Prod.fst (L y)).sum = 1 ∧
         ∀ w, C w y = ((L y).map fun a => a.1 * iteratedIntegral I a.2 w).sum) ∧
       (∀ a ∈ L x₀, a.2.val.Homotopic (Path.refl x₀)).
   Construct local families of closing paths in charts and average their
   iterated integrals with a smooth partition of unity. -/

open Set MeasureTheory Filter
open scoped Manifold ContDiff BigOperators unitInterval Convolution

namespace OMA.S_mo_31813

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Form := SmoothOneForm (M := M) 𝓘(ℝ, E)
private abbrev SP (x y : M) := SmoothPath 𝓘(ℝ, E) x y
private abbrev BP (x : M) := BasedPath 𝓘(ℝ, E) x
private abbrev J : Set ℝ := Icc 0 1

private noncomputable def pullback {x y : M} (p : SP (E := E) x y) (aform : Form (E := E) (M := M))
    (t : ℝ) : ℝ :=
  aform.apply (p.val.extend t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) p.val.extend J t 1)

private noncomputable def wordIntegral {x y : M} (p : SP (E := E) x y)
    (w : List (Form (E := E) (M := M))) : ℝ → ℝ :=
  w.foldl (fun previous aform u => ∫ t in 0..u, previous t * pullback p aform t) (fun _ => 1)

private theorem wordIntegral_snoc {x y : M} (p : SP (E := E) x y)
    (w : List (Form (E := E) (M := M))) (aform : Form (E := E) (M := M)) :
    wordIntegral p (w ++ [aform]) = fun u => ∫ t in 0..u, wordIntegral p w t * pullback p aform t := by
  simp [wordIntegral, List.foldl_append]

private theorem integral_eq_word {x y : M} (p : SP (E := E) x y) (w : List (Form (E := E) (M := M))) :
    iteratedIntegral 𝓘(ℝ, E) p w = wordIntegral p w 1 := rfl

private theorem uniqueMDiffOn_unit : UniqueMDiffOn 𝓘(ℝ, ℝ) J :=
  (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn

private noncomputable def liftOne (t : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨t, 1⟩

private theorem continuous_liftOne : Continuous liftOne := by
  have h : Continuous (fun t : ℝ => (t, (1 : ℝ))) := continuous_id.prodMk continuous_const
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp h

private theorem continuousOn_pullback {x y : M} (p : SP (E := E) x y)
    (aform : Form (E := E) (M := M)) : ContinuousOn (pullback p aform) J := by
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ p.val.extend J := p.property
  have h := hp.continuousOn_tangentMapWithin (by simp) uniqueMDiffOn_unit
  exact aform.smooth.continuous.comp_continuousOn
    (h.comp continuous_liftOne.continuousOn (fun t ht => ht))

private theorem continuousOn_word {x y : M} (p : SP (E := E) x y)
    (w : List (Form (E := E) (M := M))) : ContinuousOn (wordIntegral p w) J := by
  induction w using List.reverseRecOn with
  | nil => exact continuousOn_const
  | append_singleton w aform ih =>
    rw [wordIntegral_snoc]
    have hmul : ContinuousOn (fun t => wordIntegral p w t * pullback p aform t) J :=
      ih.mul (continuousOn_pullback p aform)
    have hint := hmul.integrableOn_Icc (μ := volume)
    have hint' : IntegrableOn (fun t => wordIntegral p w t * pullback p aform t) (uIcc 0 1) volume := by
      simpa only [uIcc_of_le zero_le_one] using hint
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hint'

private theorem intervalIntegrable_from_zero {g : ℝ → ℝ} (hg : ContinuousOn g J)
    {u : ℝ} (hu : u ∈ J) : IntervalIntegrable g volume 0 u := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hu.1]
  exact hg.mono (Icc_subset_Icc le_rfl hu.2)

private theorem primitive_hasDerivAt {g : ℝ → ℝ} (hg : ContinuousOn g J)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v => ∫ t in 0..v, g t) (g u) u := by
  have hn : J ∈ nhds u := Icc_mem_nhds hu.1 hu.2
  apply intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_from_zero hg (Ioo_subset_Icc_self hu))
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) u hu
  · exact hg.continuousAt hn

private noncomputable def exactForm (g : M → ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) : Form (E := E) (M := M) where
  apply := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g
  smooth := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
    (hg.contMDiff_tangentMap (by simp))

private noncomputable def scaleForm (g : M → ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g)
    (aform : Form (E := E) (M := M)) : Form (E := E) (M := M) where
  apply x := g x • aform.apply x
  smooth := (hg.comp (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E) : M → Type _))).mul aform.smooth

private theorem exactForm_deriv {x y : M} (p : SP (E := E) x y) (g : M → ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun u => g (p.val.extend u)) (pullback p (exactForm g hg) t) J t := by
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ p.val.extend J := p.property
  have hd := (hp.mdifferentiableOn (by simp) t ht).hasMFDerivWithinAt
  have hg' := (hg.mdifferentiable (by simp) (p.val.extend t)).hasMFDerivAt
  have hc : HasFDerivWithinAt (fun u : ℝ => g (p.val.extend u))
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (p.val.extend t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) p.val.extend J t)) J t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (hg'.comp_hasMFDerivWithinAt t hd)
  exact HasFDerivWithinAt.hasDerivWithinAt (𝕜 := ℝ) (F := ℝ) hc

private theorem integral_exact_eq {x y : M} (p : SP (E := E) x y) (g : M → ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) :
    iteratedIntegral 𝓘(ℝ, E) p [exactForm g hg] = g y - g x := by
  rw [integral_eq_word, show [exactForm g hg] = [] ++ [exactForm g hg] from rfl,
    wordIntegral_snoc]
  simp only [wordIntegral, List.foldl_nil, one_mul]
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ p.val.extend J := p.property
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hg.continuous.comp_continuousOn hp.continuousOn)
    (fun t ht => (exactForm_deriv p g hg (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
    (intervalIntegrable_from_zero (continuousOn_pullback p (exactForm g hg)) (by simp [J]))]
  simp only [Function.comp_apply, p.val.extend_one, p.val.extend_zero]

private theorem integral_weight_snoc {x y : M} (p : SP (E := E) x y) (g : M → ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g)
    (w : List (Form (E := E) (M := M))) (aform : Form (E := E) (M := M)) :
    iteratedIntegral 𝓘(ℝ, E) p (w ++ [aform]) * g y =
      iteratedIntegral 𝓘(ℝ, E) p (w ++ [scaleForm g hg aform]) +
      iteratedIntegral 𝓘(ℝ, E) p ((w ++ [aform]) ++ [exactForm g hg]) := by
  let A := wordIntegral p (w ++ [aform])
  let B := fun t => g (p.val.extend t)
  let a := fun t => wordIntegral p w t * pullback p aform t
  let b := pullback p (exactForm g hg)
  have hA : ContinuousOn A J := continuousOn_word p _
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ p.val.extend J := p.property
  have hB : ContinuousOn B J := hg.continuous.comp_continuousOn hp.continuousOn
  have ha : ContinuousOn a J := (continuousOn_word p w).mul (continuousOn_pullback p aform)
  have hb : ContinuousOn b J := continuousOn_pullback p _
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun u => A u * B u) (a t * B t + A t * b t) t := by
    have hAt : HasDerivAt A (a t) t := by
      simpa only [A, wordIntegral_snoc] using primitive_hasDerivAt ha ht
    have hBt : HasDerivWithinAt B (b t) J t := exactForm_deriv p g hg (Ioo_subset_Icc_self ht)
    exact hAt.mul (hBt.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have h1 : (1 : ℝ) ∈ J := by simp [J]
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hA.mul hB) hder
    (intervalIntegrable_from_zero ((ha.mul hB).add (hA.mul hb)) h1)
  have haB : IntervalIntegrable (fun t => a t * B t) volume 0 1 :=
    intervalIntegrable_from_zero (ha.mul hB) h1
  have hAb : IntervalIntegrable (fun t => A t * b t) volume 0 1 :=
    intervalIntegrable_from_zero (hA.mul hb) h1
  change (∫ t in 0..1, a t * B t + A t * b t) = A 1 * B 1 - A 0 * B 0 at heq
  rw [intervalIntegral.integral_add haB hAb] at heq
  have hzero : A 0 = 0 := by simp [A, wordIntegral_snoc]
  have hone : B 1 = g y := congrArg g p.val.extend_one
  rw [hzero, zero_mul, sub_zero, hone] at heq
  rw [integral_eq_word, integral_eq_word, integral_eq_word, wordIntegral_snoc p w (scaleForm g hg aform),
    wordIntegral_snoc p (w ++ [aform]) (exactForm g hg)]
  rw [← heq]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change wordIntegral p w t * (pullback p aform t) * g (p.val.extend t) =
    wordIntegral p w t * (g (p.val.extend t) * pullback p aform t)
  ring

private theorem word_mem (x : M) (s : ℕ) (w : List (Form (E := E) (M := M)))
    (hw : w.length ≤ s) :
    (fun p : BP (E := E) x => iteratedIntegral 𝓘(ℝ, E) p.2 w) ∈
      iteratedIntegralSpace 𝓘(ℝ, E) (endpoint := fun p : BP (E := E) x => p.1) (fun p => p.2) s :=
  Submodule.subset_span ⟨w, hw, rfl⟩

private theorem weighted_word_mem (x : M) (s : ℕ)
    (w : List (Form (E := E) (M := M))) (hw : w.length < s)
    (g : M → ℝ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) :
    (fun p : BP (E := E) x => iteratedIntegral 𝓘(ℝ, E) p.2 w * g p.1) ∈
      iteratedIntegralSpace 𝓘(ℝ, E) (endpoint := fun p : BP (E := E) x => p.1) (fun p => p.2) s := by
  cases w using List.reverseRecOn with
  | nil =>
    have hpoint : (fun p : BP (E := E) x => iteratedIntegral 𝓘(ℝ, E) p.2 [] * g p.1) =
        g x • (fun p : BP (E := E) x => iteratedIntegral 𝓘(ℝ, E) p.2 []) +
        (fun p : BP (E := E) x => iteratedIntegral 𝓘(ℝ, E) p.2 [exactForm g hg]) := by
      funext p
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, integral_exact_eq]
      simp only [iteratedIntegral, List.foldl_nil, mul_one, one_mul]
      ring
    rw [hpoint]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (word_mem x s [] (Nat.zero_le _)))
      (word_mem x s [exactForm g hg] (by simpa using Nat.succ_le_of_lt hw))
  | append_singleton w aform =>
    have hpoint :
        (fun p : BP (E := E) x => iteratedIntegral 𝓘(ℝ, E) p.2 (w ++ [aform]) * g p.1) =
        (fun p : BP (E := E) x => iteratedIntegral 𝓘(ℝ, E) p.2 (w ++ [scaleForm g hg aform])) +
        (fun p : BP (E := E) x => iteratedIntegral 𝓘(ℝ, E) p.2 ((w ++ [aform]) ++ [exactForm g hg])) :=
      funext fun p => integral_weight_snoc p.2 g hg w aform
    rw [hpoint]
    exact Submodule.add_mem _
      (word_mem x s (w ++ [scaleForm g hg aform]) (by simpa using hw.le))
      (word_mem x s ((w ++ [aform]) ++ [exactForm g hg]) (by
        simp only [List.length_append, List.length_singleton] at hw ⊢
        omega))

private theorem extension_word_mem (x : M) (s : ℕ)
    (C : List (Form (E := E) (M := M)) → M → ℝ)
    (hC : ∀ w, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (C w))
    (hCnil : ∀ y, C [] y = 1)
    (w : List (Form (E := E) (M := M))) (hw : w.length ≤ s) :
    (fun p : BP (E := E) x => ∑ i ∈ Finset.range (w.length + 1),
      iteratedIntegral 𝓘(ℝ, E) p.2 (w.take i) * C (w.drop i) p.1) ∈
      iteratedIntegralSpace 𝓘(ℝ, E) (endpoint := fun p : BP (E := E) x => p.1) (fun p => p.2) s := by
  let A (i : ℕ) (p : BP (E := E) x) := iteratedIntegral 𝓘(ℝ, E) p.2 (w.take i) * C (w.drop i) p.1
  have hsum : (fun p : BP (E := E) x => ∑ i ∈ Finset.range (w.length + 1), A i p) =
      (∑ i ∈ Finset.range w.length, A i) + (fun p : BP (E := E) x => iteratedIntegral 𝓘(ℝ, E) p.2 w) := by
    funext p
    simp [Finset.sum_range_succ, Finset.sum_apply, A, hCnil]
  change (fun p : BP (E := E) x => ∑ i ∈ Finset.range (w.length + 1), A i p) ∈ _
  rw [hsum]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i hi => ?_) (word_mem x s w hw)
  have hi' := Finset.mem_range.mp hi
  apply weighted_word_mem _ _ _ _ _ (hC (w.drop i))
  simpa only [List.length_take, Nat.min_eq_left hi'.le] using hi'.trans_le hw

private theorem primitive_hasDerivWithin_unit {g : ℝ → ℝ} (hg : ContinuousOn g J)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun u => ∫ v in 0..u, g v) (g t) J t := by
  let c : ℝ → ℝ := fun u => (projIcc 0 1 zero_le_one u : ℝ)
  let g' := g ∘ c
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcJ : ∀ u, c u ∈ J := fun u => (projIcc 0 1 zero_le_one u).property
  have hg' : Continuous g' := hg.comp_continuous hc hcJ
  have hsame : EqOn g' g J := by
    intro u hu
    simp [g', c, projIcc_of_mem zero_le_one hu]
  have hi : HasDerivAt (fun u => ∫ v in 0..u, g' v) (g' t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg'.intervalIntegrable 0 t)
      hg'.stronglyMeasurable.stronglyMeasurableAtFilter hg'.continuousAt
  rw [hsame ht] at hi
  refine hi.hasDerivWithinAt.congr (fun u hu => ?_) ?_
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.1]
    exact fun v hv => (hsame (Icc_subset_Icc le_rfl hu.2 hv)).symm
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun v hv => (hsame (Icc_subset_Icc le_rfl ht.2 hv)).symm

private theorem wordIntegral_deriv {x y : M} (p : SP (E := E) x y)
    (w : List (Form (E := E) (M := M))) (aform : Form (E := E) (M := M))
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (wordIntegral p (w ++ [aform])) (wordIntegral p w t * pullback p aform t) J t := by
  rw [wordIntegral_snoc]
  exact primitive_hasDerivWithin_unit ((continuousOn_word p w).mul (continuousOn_pullback p aform)) ht

private theorem eqOn_of_equal_deriv {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (heq : f a = g a)
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ HasDerivAt g d t) :
    EqOn f g (Icc a b) := by
  intro u hu
  have hder t (ht : t ∈ Ioo a u) : HasDerivAt (fun t => f t - g t) 0 t := by
    obtain ⟨d, h1, h2⟩ := hd t ⟨ht.1, ht.2.trans_le hu.2⟩
    have hh := h1.sub h2
    rw [sub_self] at hh
    exact hh
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
    ((hf.sub hg).mono (Icc_subset_Icc le_rfl hu.2)) hder
    (intervalIntegrable_const (c := (0 : ℝ)))
  change (∫ _ in a..u, (0 : ℝ)) = (f u - g u) - (f a - g a) at h
  simp only [intervalIntegral.integral_zero, heq, sub_self, sub_zero] at h
  linarith

private theorem wordIntegral_reparam_first {x y a b : M} (r : SP (E := E) x y)
    (p : SP (E := E) a b) {u : ℝ} (hu : u ≤ 1)
    (ρ : ℝ → ℝ) (hρ : Differentiable ℝ ρ) (hm : MapsTo ρ (Icc 0 u) J) (h0 : ρ 0 = 0)
    (hpull : ∀ (aform : Form (E := E) (M := M)) (t : ℝ), t ∈ Ioo 0 u →
      pullback r aform t = pullback p aform (ρ t) * deriv ρ t)
    (w : List (Form (E := E) (M := M))) :
    EqOn (wordIntegral r w) (fun t => wordIntegral p w (ρ t)) (Icc 0 u) := by
  have hs : Icc 0 u ⊆ J := Icc_subset_Icc le_rfl hu
  induction w using List.reverseRecOn with
  | nil => intro t _; rfl
  | append_singleton w aform ih =>
    apply eqOn_of_equal_deriv ((continuousOn_word r _).mono hs)
      ((continuousOn_word p _).comp hρ.continuous.continuousOn hm)
    · simp [wordIntegral_snoc, h0]
    intro t ht
    have hJ := Ioo_subset_Icc_self ht
    have hr := (wordIntegral_deriv r w aform (hs hJ)).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hu))
    have hloc : ∀ᶠ v in nhds t, ρ v ∈ J :=
      Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) (fun _ hv => hm hv)
    have hp := (wordIntegral_deriv p w aform (hm hJ)).comp_hasDerivAt t
      ((hρ t).hasDerivAt) hloc
    refine ⟨_, hr, ?_⟩
    rw [hpull aform t ht, ih hJ, ← mul_assoc]
    exact hp

private theorem wordIntegral_concat_right {x y a b : M} (r : SP (E := E) x y)
    (q : SP (E := E) a b) {u : ℝ} (hu : u ∈ J)
    (ρ : ℝ → ℝ) (hρ : Differentiable ℝ ρ) (hm : MapsTo ρ (Icc u 1) J) (h0 : ρ u = 0)
    (hpull : ∀ (aform : Form (E := E) (M := M)) (t : ℝ), t ∈ Ioo u 1 →
      pullback r aform t = pullback q aform (ρ t) * deriv ρ t)
    (w : List (Form (E := E) (M := M))) :
    EqOn (wordIntegral r w) (fun t => ∑ i ∈ Finset.range (w.length + 1),
      wordIntegral r (w.take i) u * wordIntegral q (w.drop i) (ρ t)) (Icc u 1) := by
  have hs : Icc u 1 ⊆ J := Icc_subset_Icc hu.1 le_rfl
  induction w using List.reverseRecOn with
  | nil => intro t _; simp [wordIntegral]
  | append_singleton w aform ih =>
    let v := w ++ [aform]
    have hsplits (i : ℕ) (hi : i ∈ Finset.range (w.length + 1)) :
        v.take i = w.take i ∧ v.drop i = w.drop i ++ [aform] :=
      ⟨List.take_append_of_le_length (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
        List.drop_append_of_le_length (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
    have hlen : v.length + 1 = (w.length + 1) + 1 := by simp [v]
    have hdecomp (t : ℝ) : (∑ i ∈ Finset.range (v.length + 1),
        wordIntegral r (v.take i) u * wordIntegral q (v.drop i) (ρ t)) =
      (∑ i ∈ Finset.range (w.length + 1),
        wordIntegral r (w.take i) u * wordIntegral q (w.drop i ++ [aform]) (ρ t)) +
        wordIntegral r v u := by
      rw [hlen, Finset.sum_range_succ]
      have hlast : w.length + 1 = v.length := by simp [v]
      rw [show wordIntegral r (v.take (w.length + 1)) u *
          wordIntegral q (v.drop (w.length + 1)) (ρ t) = wordIntegral r v u by
            simp [hlast, wordIntegral]]
      congr 1
      exact Finset.sum_congr rfl (fun i hi => by rw [(hsplits i hi).1, (hsplits i hi).2])
    simp only [← show v = w ++ [aform] from rfl, hdecomp]
    apply eqOn_of_equal_deriv ((continuousOn_word r v).mono hs)
    · apply ContinuousOn.add _ continuousOn_const
      exact continuousOn_finset_sum _ (fun i _ => continuousOn_const.mul
        ((continuousOn_word q _).comp hρ.continuous.continuousOn hm))
    · simp [h0, wordIntegral_snoc]
    intro t ht
    have hJ := Ioo_subset_Icc_self ht
    have hr := (wordIntegral_deriv r w aform (hs hJ)).hasDerivAt
      (Icc_mem_nhds (hu.1.trans_lt ht.1) ht.2)
    refine ⟨_, hr, ?_⟩
    have hterm (i : ℕ) (_ : i ∈ Finset.range (w.length + 1)) :
        HasDerivAt (fun t => wordIntegral r (w.take i) u *
            wordIntegral q (w.drop i ++ [aform]) (ρ t))
          (wordIntegral r (w.take i) u * ((wordIntegral q (w.drop i) (ρ t) *
            pullback q aform (ρ t)) * deriv ρ t)) t := by
      have hloc : ∀ᶠ v in nhds t, ρ v ∈ J :=
        Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) (fun _ hv => hm hv)
      have h := (wordIntegral_deriv q (w.drop i) aform (hm hJ)).comp_hasDerivAt t
        ((hρ t).hasDerivAt) hloc
      exact h.const_mul _
    have h := (HasDerivAt.fun_sum hterm).add_const (wordIntegral r v u)
    rw [ih hJ, hpull aform t ht, Finset.sum_mul]
    have he : (∑ i ∈ Finset.range (w.length + 1),
        wordIntegral r (w.take i) u * (wordIntegral q (w.drop i) (ρ t) *
          pullback q aform (ρ t) * deriv ρ t)) =
      ∑ i ∈ Finset.range (w.length + 1),
        (wordIntegral r (w.take i) u * wordIntegral q (w.drop i) (ρ t)) *
          (pullback q aform (ρ t) * deriv ρ t) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [he] at h
    exact h

private noncomputable def sittingClock (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

private theorem sittingClock_mem (t : ℝ) : sittingClock t ∈ J :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem sittingClock_zero {t : ℝ} (h : t ≤ 1 / 3) : sittingClock t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem sittingClock_one {t : ℝ} (h : 2 / 3 ≤ t) : sittingClock t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem sittingClock_smooth : ContDiff ℝ ∞ sittingClock :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private noncomputable def sittingParameter (t : unitInterval) : unitInterval :=
  ⟨sittingClock t, sittingClock_mem t⟩

private theorem sittingParameter_continuous : Continuous sittingParameter :=
  (sittingClock_smooth.continuous.comp continuous_subtype_val).subtype_mk _

private theorem sittingParameter_zero : sittingParameter 0 = 0 :=
  Subtype.ext (sittingClock_zero (by norm_num))

private theorem sittingParameter_one : sittingParameter 1 = 1 :=
  Subtype.ext (sittingClock_one (by norm_num))

private noncomputable def sittingPath {x y : M} (p : Path x y) : Path x y :=
  p.reparam sittingParameter sittingParameter_continuous sittingParameter_zero sittingParameter_one

private theorem sittingPath_extend {x y : M} (p : Path x y) (t : ℝ) :
    (sittingPath p).extend t = p.extend (sittingClock t) := by
  rcases le_or_gt t 0 with h | h
  · rw [Path.extend_of_le_zero _ h, sittingClock_zero (by linarith), p.extend_zero]
  rcases le_or_gt 1 t with h' | h'
  · rw [Path.extend_of_one_le _ h', sittingClock_one (by linarith), p.extend_one]
  rw [Path.extend_apply _ ⟨h.le, h'.le⟩, p.extend_apply (sittingClock_mem t)]
  rfl

private noncomputable def leftClock (t : ℝ) := sittingClock (2 * t)
private noncomputable def rightClock (t : ℝ) := sittingClock (2 * t - 1)

private theorem leftClock_smooth : ContDiff ℝ ∞ leftClock :=
  sittingClock_smooth.comp (contDiff_const.mul contDiff_id)

private theorem rightClock_smooth : ContDiff ℝ ∞ rightClock :=
  sittingClock_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem smooth_concat_path {x y z : M} (p : SP (E := E) x y) (q : SP (E := E) y z) :
    ∃ r : SP (E := E) x z, r.val.Homotopic (p.val.trans q.val) ∧
      EqOn r.val.extend (p.val.extend ∘ leftClock) (Iic (1 / 2)) ∧
      EqOn r.val.extend (q.val.extend ∘ rightClock) (Ici (1 / 2)) := by
  let r := (sittingPath p.val).trans (sittingPath q.val)
  have hl : EqOn r.extend (p.val.extend ∘ leftClock) (Iic (1 / 2)) := by
    intro t ht
    exact (Path.extend_trans_of_le_half _ _ ht).trans (sittingPath_extend p.val (2 * t))
  have hr : EqOn r.extend (q.val.extend ∘ rightClock) (Ici (1 / 2)) := by
    intro t ht
    exact (Path.extend_trans_of_half_le _ _ ht).trans (sittingPath_extend q.val (2 * t - 1))
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ p.val.extend J := p.property
  have hq : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ q.val.extend J := q.property
  have hleft := hp.comp_contMDiff leftClock_smooth.contMDiff (fun t => sittingClock_mem (2 * t))
  have hright := hq.comp_contMDiff rightClock_smooth.contMDiff (fun t => sittingClock_mem (2 * t - 1))
  have hrs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ r.extend := by
    intro t
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · apply hleft.contMDiffAt.congr_of_eventuallyEq
      exact (gt_mem_nhds ht).mono fun u hu => hl (le_of_lt hu)
    · have hn : Ioo (1 / 3 : ℝ) (2 / 3) ∈ nhds (1 / 2) := Ioo_mem_nhds (by norm_num) (by norm_num)
      apply (contMDiffAt_const (c := y)).congr_of_eventuallyEq
      filter_upwards [hn] with u hu
      rcases le_or_gt u (1 / 2) with h | h
      · rw [hl h, Function.comp_apply, leftClock, sittingClock_one (by linarith [hu.1]), p.val.extend_one]
      · rw [hr h.le, Function.comp_apply, rightClock, sittingClock_zero (by linarith [hu.2]), q.val.extend_zero]
    · apply hright.contMDiffAt.congr_of_eventuallyEq
      exact (lt_mem_nhds ht).mono fun u hu => hr (le_of_lt hu)
  refine ⟨⟨r, hrs.contMDiffOn⟩, ?_, hl, hr⟩
  exact (show p.val.Homotopic (sittingPath p.val) from ⟨Path.Homotopy.reparam p.val _ _ _ _⟩).symm.hcomp
    (show q.val.Homotopic (sittingPath q.val) from ⟨Path.Homotopy.reparam q.val _ _ _ _⟩).symm

private theorem pullback_reparam {x y a b : M} (r : SP (E := E) x y)
    (p : SP (E := E) a b) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρJ : ∀ t, ρ t ∈ J) {t : ℝ} (ht : t ∈ J)
    (he : r.val.extend =ᶠ[nhds t] p.val.extend ∘ ρ)
    (aform : Form (E := E) (M := M)) :
    pullback r aform t = pullback p aform (ρ t) * deriv ρ t := by
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ p.val.extend J := p.property
  have hφ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ρ t :=
    hρ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have heq := he.eq_of_nhds
  have hcongr : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) r.val.extend J t =
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (p.val.extend ∘ ρ) J t :=
    (he.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq heq
  have hchain := mfderivWithin_comp t (hp.mdifferentiableOn (by simp) _ (hρJ t))
    hφ.mdifferentiableWithinAt (fun u _ => hρJ u) (uniqueMDiffOn_unit t ht)
  have hder : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ρ J t 1 = deriv ρ t := by
    rw [mfderivWithin_eq_fderivWithin]
    change (fderivWithin ℝ ρ J t) (1 : ℝ) = deriv ρ t
    rw [fderivWithin_derivWithin,
      (hρ.differentiable (by simp) t).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)]
  unfold pullback
  rw [hcongr, hchain, heq, ContinuousLinearMap.comp_apply, hder]
  let D : ℝ →L[ℝ] ℝ := (aform.apply (p.val.extend (ρ t))).comp
    (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) p.val.extend J (ρ t))
  change D (deriv ρ t) = D 1 * deriv ρ t
  calc
    D (deriv ρ t) = D (deriv ρ t • (1 : ℝ)) := congrArg D (by simp [smul_eq_mul])
    _ = _ := by rw [map_smul, smul_eq_mul, mul_comm]

private theorem smooth_concat {x y z : M} (p : SP (E := E) x y) (q : SP (E := E) y z) :
    ∃ r : SP (E := E) x z, r.val.Homotopic (p.val.trans q.val) ∧
      ∀ w : List (Form (E := E) (M := M)),
        iteratedIntegral 𝓘(ℝ, E) r w = ∑ i ∈ Finset.range (w.length + 1),
          iteratedIntegral 𝓘(ℝ, E) p (w.take i) * iteratedIntegral 𝓘(ℝ, E) q (w.drop i) := by
  obtain ⟨r, hr, hl, hright⟩ := smooth_concat_path p q
  refine ⟨r, hr, fun w => ?_⟩
  have hm : (1 / 2 : ℝ) ∈ J := ⟨by norm_num, by norm_num⟩
  have hleftVal (v : List (Form (E := E) (M := M))) :
      wordIntegral r v (1 / 2) = wordIntegral p v 1 := by
    have h := wordIntegral_reparam_first r p hm.2 leftClock
      (leftClock_smooth.differentiable (by simp)) (fun t _ => sittingClock_mem (2 * t))
      (sittingClock_zero (by norm_num)) (fun aform t ht =>
        pullback_reparam r p leftClock leftClock_smooth (fun v => sittingClock_mem (2 * v))
          ⟨ht.1.le, ht.2.le.trans hm.2⟩
          ((gt_mem_nhds ht.2).mono fun u hu => hl hu.le) aform) v
      (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) from ⟨hm.1, le_rfl⟩)
    simpa only [leftClock, sittingClock_one (show (2 / 3 : ℝ) ≤ 2 * (1 / 2) by norm_num)] using h
  have h := wordIntegral_concat_right r q hm rightClock
    (rightClock_smooth.differentiable (by simp)) (fun t _ => sittingClock_mem (2 * t - 1))
    (sittingClock_zero (by norm_num)) (fun aform t ht =>
      pullback_reparam r q rightClock rightClock_smooth (fun v => sittingClock_mem (2 * v - 1))
        ⟨hm.1.trans ht.1.le, ht.2.le⟩
        ((lt_mem_nhds ht.1).mono fun u hu => hright hu.le) aform) w
    (show (1 : ℝ) ∈ Icc (1 / 2) 1 from ⟨hm.2, le_rfl⟩)
  simpa only [integral_eq_word, hleftVal, rightClock,
    sittingClock_one (show (2 / 3 : ℝ) ≤ 2 * 1 - 1 by norm_num)] using h

private noncomputable def reversePath {x y : M} (p : SP (E := E) x y) : SP (E := E) y x := by
  refine ⟨p.val.symm, ?_⟩
  rw [Path.extend_symm]
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 1 - t) :=
    (contDiff_const.sub contDiff_id).contMDiff
  exact (show ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ p.val.extend J from p.property).comp
    hf.contMDiffOn (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)

private theorem contDiffOn_integralFixed {V : Set E} (hV : IsOpen V)
    {g : E × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (V ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in 0..1, g (y, t)) V := by
  let χ (t : ℝ) := sittingClock (t + 1) * sittingClock (2 - t)
  have hχ : ContDiff ℝ ∞ χ :=
    (sittingClock_smooth.comp (contDiff_id.add contDiff_const)).mul
      (sittingClock_smooth.comp (contDiff_const.sub contDiff_id))
  let f : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun _ => 1)
  let G (y : E) (t : ℝ) := χ (-t) * g (y, -t)
  have hG : ContDiffOn ℝ ∞ (Function.uncurry G) (V ×ˢ univ) :=
    (hχ.comp contDiff_snd.neg).contDiffOn.mul
      (hg.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn (fun z hz => ⟨hz.1, mem_univ _⟩))
  have hf : Integrable f volume := by
    rw [show f = (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) from rfl, integrable_indicator_iff measurableSet_Ioc]
    exact (continuousOn_const.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hsupp (y : E) (t : ℝ) (_ : y ∈ V) (ht : t ∉ Icc (-2 : ℝ) 1) : G y t = 0 := by
    rcases not_and_or.mp (show ¬ ((-2 : ℝ) ≤ t ∧ t ≤ 1) from ht) with h | h
    · simp [G, χ, sittingClock_zero (by linarith : 2 + t ≤ 1 / 3)]
    · simp [G, χ, sittingClock_zero (by linarith : -t + 1 ≤ 1 / 3)]
  have h := contDiffOn_convolution_right_with_param_comp
    (n := ⊤) (μ := volume) (ContinuousLinearMap.mul ℝ ℝ)
    (v := fun _ : E => (0 : ℝ)) contDiffOn_const hV isCompact_Icc hsupp hf.locallyIntegrable hG
  refine h.congr (fun y _ => ?_)
  rw [convolution_def, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext t
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · simp [f, G, χ, ht, sittingClock_one (by linarith [ht.1] : (2 : ℝ) / 3 ≤ t + 1),
      sittingClock_one (by linarith [ht.2] : (2 : ℝ) / 3 ≤ 2 + -t)]
  · simp [f, ht]

private theorem contDiffOn_integralVariable {V : Set E} (hV : IsOpen V)
    {g : E × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (V ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => ∫ t in 0..z.2, g (z.1, t)) (V ×ˢ univ) := by
  have h : ContDiffOn ℝ ∞ (fun z : (E × ℝ) × ℝ => g (z.1.1, z.1.2 * z.2))
      ((V ×ˢ univ) ×ˢ univ) :=
    hg.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd)).contDiffOn
      (fun z hz => ⟨hz.1.1, mem_univ _⟩)
  apply (contDiff_snd.contDiffOn.mul (contDiffOn_integralFixed (hV.prod isOpen_univ) h)).congr
  intro z _
  by_cases hz : z.2 = 0
  · simp [hz]
  · rw [intervalIntegral.integral_comp_mul_left (fun t => g (z.1, t)) hz]
    simp [smul_eq_mul, ← mul_assoc, hz]

private noncomputable def familyPullback {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (P : D → M) (d : D) (aform : Form (E := E) (M := M)) (z : D) : ℝ :=
  aform.apply (P z) (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, E) P z d)

private theorem contDiffOn_familyPullback {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {V : Set D} (hV : IsOpen V) {P : D → M}
    (hP : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ P V)
    (d : D) (aform : Form (E := E) (M := M)) :
    ContDiffOn ℝ ∞ (familyPullback P d aform) V := by
  let lift (z : D) : TangentBundle 𝓘(ℝ, D) D := ⟨z, d⟩
  have hsLift : ContMDiff 𝓘(ℝ, D) (𝓘(ℝ, D)).tangent ∞ lift :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hu : UniqueMDiffOn 𝓘(ℝ, D) V := hV.uniqueDiffOn.uniqueMDiffOn
  have hd := hP.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu
  have hmaps : MapsTo lift V (Bundle.TotalSpace.proj ⁻¹' V) := fun _ hz => hz
  apply contMDiffOn_iff_contDiffOn.mp
  apply (aform.smooth.comp_contMDiffOn (hd.comp hsLift.contMDiffOn hmaps)).congr
  intro z hz
  have hPz := (hP.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
  change familyPullback P d aform z = aform.apply (P z)
    (mfderivWithin 𝓘(ℝ, D) 𝓘(ℝ, E) P V z d)
  rw [mfderivWithin_eq_mfderiv (hu _ hz) hPz]
  rfl

private theorem familyPullback_eq {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {P : D → M} {c : ℝ → D} {L : ℝ →L[ℝ] D} {t : ℝ} (ht : t ∈ J)
    {V : Set D} (hP : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ P V) (hV : IsOpen V)
    (hz : c t ∈ V) (hc : HasFDerivAt c L t)
    {x y : M} (p : SP (E := E) x y) (hp : EqOn p.val.extend (P ∘ c) J)
    (aform : Form (E := E) (M := M)) :
    familyPullback P (L 1) aform (c t) = pullback p aform t := by
  have ha : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, D) c t L := hc.hasMFDerivAt
  have hd := (hP.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
  have hchain := hd.hasMFDerivAt.comp t ha
  have he : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P ∘ c) J t =
      (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, E) P (c t)).comp L := by
    rw [mfderivWithin_eq_mfderiv (uniqueMDiffOn_unit _ ht) hchain.mdifferentiableAt]
    exact hchain.mfderiv
  have hcongr : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) p.val.extend J t =
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P ∘ c) J t :=
    mfderivWithin_congr hp (hp ht)
  unfold familyPullback pullback
  rw [hcongr, hp ht, he]
  rfl

private theorem smooth_path_family_integrals
    {V : Set E} (hV : IsOpen V) {P : E × ℝ → M}
    (hP : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ P (V ×ˢ univ)) :
    ∃ K : List (Form (E := E) (M := M)) → E → ℝ,
      (∀ w, ContDiffOn ℝ ∞ (K w) V) ∧
      ∀ v ∈ V, ∀ {x y : M} (p : SP (E := E) x y),
        EqOn p.val.extend (fun t => P (v, t)) J →
        ∀ w, K w v = iteratedIntegral 𝓘(ℝ, E) p w := by
  classical
  have hSelf : (letI : ChartedSpace (E × ℝ) (E × ℝ) := chartedSpaceSelf (E × ℝ)
      ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ P (V ×ˢ univ)) := by
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hP
  have ho : IsOpen (V ×ˢ (univ : Set ℝ)) := hV.prod isOpen_univ
  let B := familyPullback (E := E) P (0, 1)
  have hsB (aform : Form (E := E) (M := M)) : ContDiffOn ℝ ∞ (B aform) (V ×ˢ univ) :=
    contDiffOn_familyPullback ho hSelf (0, 1) aform
  have hB (v : E) (hv : v ∈ V) {x y : M} (p : SP (E := E) x y)
      (hp : EqOn p.val.extend (fun t => P (v, t)) J) (aform : Form (E := E) (M := M)) :
      EqOn (B aform ∘ fun t => (v, t)) (pullback p aform) J := by
    intro t ht
    have hz : (v, t) ∈ V ×ˢ (univ : Set ℝ) := ⟨hv, mem_univ _⟩
    let L := ContinuousLinearMap.inr ℝ E ℝ
    have hsec : HasFDerivAt (fun u : ℝ => (v, u)) L t := by
      simpa [L, add_comm] using L.hasFDerivAt.add_const (v, 0)
    exact familyPullback_eq ht hSelf ho hz hsec p hp aform
  let H (w : List (Form (E := E) (M := M))) : E × ℝ → ℝ :=
    w.foldl (fun g aform z => ∫ t in 0..z.2, g (z.1, t) * B aform (z.1, t)) (fun _ => 1)
  have hH (w : List (Form (E := E) (M := M))) :
      ContDiffOn ℝ ∞ (H w) (V ×ˢ univ) := by
    induction w using List.reverseRecOn with
    | nil => exact contDiffOn_const
    | append_singleton w aform ih =>
      simpa only [H, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        contDiffOn_integralVariable hV (ih.mul (hsB aform))
  refine ⟨fun w v => H w (v, 1), fun w => (hH w).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun v hv => ⟨hv, mem_univ _⟩), ?_⟩
  intro v hv x y p hp w
  rw [integral_eq_word]
  suffices h : EqOn (fun t => H w (v, t)) (wordIntegral p w) J from h ⟨zero_le_one, le_rfl⟩
  induction w using List.reverseRecOn with
  | nil => intro t ht; rfl
  | append_singleton w aform ih =>
    intro t ht
    rw [wordIntegral_snoc]
    simp only [H, List.foldl_append, List.foldl_cons, List.foldl_nil]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have huJ : u ∈ J := ⟨hu.1, hu.2.trans ht.2⟩
    exact congrArg₂ (· * ·) (ih huJ) (hB v hv p hp aform huJ)

private theorem chart_connector [FiniteDimensional ℝ E] (center : M) :
    ∃ (U : Set M) (R : ∀ y, y ∈ U → SP (E := E) y center)
      (K : List (Form (E := E) (M := M)) → M → ℝ),
      IsOpen U ∧ center ∈ U ∧
      (∀ w, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (K w) U) ∧
      (∀ y hy w, K w y = iteratedIntegral 𝓘(ℝ, E) (R y hy) w) ∧
      (∀ h : center ∈ U, (R center h).val = Path.refl center) := by
  let e := extChartAt 𝓘(ℝ, E) center
  have hce : center ∈ e.source := mem_extChartAt_source center
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds («I» := 𝓘(ℝ, E)) center)
  let V := Metric.ball (e center) ε
  let U := e.source ∩ e ⁻¹' V
  have hV : IsOpen V := Metric.isOpen_ball
  have hcV : e center ∈ V := Metric.mem_ball_self hε
  have heopen : IsOpen e.source := by
    rw [show e.source = (chartAt E center).source from extChartAt_source _ _]
    exact (chartAt E center).open_source
  have hU : IsOpen U := (continuousOn_extChartAt («I» := 𝓘(ℝ, E)) center).isOpen_inter_preimage heopen hV
  have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e U :=
    (show ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source by
      rw [show e.source = (chartAt E center).source from extChartAt_source _ _]
      exact contMDiffOn_extChartAt («I» := 𝓘(ℝ, E)) (x := center)).mono inter_subset_left
  let Z (z : E × ℝ) := (1 - sittingClock z.2) • z.1 + sittingClock z.2 • e center
  let P (z : E × ℝ) := e.symm (Z z)
  have hZ : MapsTo Z (V ×ˢ univ) V := by
    intro z hz
    exact (convex_ball (e center) ε) hz.1 hcV (sub_nonneg.mpr (sittingClock_mem z.2).2)
      (sittingClock_mem z.2).1 (sub_add_cancel _ _)
  have hclock : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : E × ℝ => sittingClock z.2) := sittingClock_smooth.contMDiff.comp contMDiff_snd
  have hsZ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ Z :=
    ((contMDiff_const.sub hclock).smul contMDiff_fst).add
      (hclock.smul contMDiff_const)
  have hP : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ P (V ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm («I» := 𝓘(ℝ, E)) center).comp hsZ.contMDiffOn (fun z hz => hball (hZ hz))
  have ht {y : M} (hy : y ∈ U) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => P (e y, t)) :=
    hP.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun _ => ⟨hy.2, mem_univ _⟩)
  let R (y : M) (hy : y ∈ U) : Path y center :=
    { toFun := fun t => P (e y, (t : ℝ))
      continuous_toFun := (ht hy).continuous.comp continuous_subtype_val
      source' := by
        change P (e y, 0) = y
        simpa [P, Z, sittingClock_zero (by norm_num : (0 : ℝ) ≤ 1 / 3)] using e.left_inv hy.1
      target' := by
        change P (e y, 1) = center
        simpa [P, Z, sittingClock_one (by norm_num : (2 : ℝ) / 3 ≤ 1)] using e.left_inv hce }
  have hR (y : M) (hy : y ∈ U) : EqOn (R y hy).extend (fun t => P (e y, t)) J := by
    intro t ht'
    exact (R y hy).extend_apply ht'
  let S (y : M) (hy : y ∈ U) : SP (E := E) y center :=
    ⟨R y hy, (ht hy).contMDiffOn.congr (hR y hy)⟩
  obtain ⟨K, hK, hval⟩ := smooth_path_family_integrals (E := E) hV hP
  refine ⟨U, S, fun w => K w ∘ e, hU, ⟨hce, hcV⟩,
    fun w => (hK w).contMDiffOn.comp he (fun _ hy => hy.2),
    fun y hy w => hval (e y) hy.2 (S y hy) (hR y hy) w, ?_⟩
  intro hc
  ext t
  change P (e center, (t : ℝ)) = center
  unfold P Z
  rw [← add_smul, sub_add_cancel, one_smul, e.left_inv hce]

private theorem local_closing_data [FiniteDimensional ℝ E] [T2Space M] (x center : M) :
    ∃ (U : Set M)
      (Q : ∀ y, y ∈ U → Nonempty (SP (E := E) x y) → SP (E := E) y x)
      (G : List (Form (E := E) (M := M)) → M → ℝ),
      IsOpen U ∧ center ∈ U ∧
      (∀ w, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G w) U) ∧
      (∀ y hy h w, G w y = iteratedIntegral 𝓘(ℝ, E) (Q y hy h) w) ∧
      (∀ hx h, (Q x hx h).val.Homotopic (Path.refl x)) := by
  classical
  obtain ⟨U, R, K, hU, hc, hK, hval, hbase⟩ := chart_connector (E := E) center
  by_cases he : center = x
  · subst center
    refine ⟨U, fun y hy _ => R y hy, K, hU, hc, hK, fun y hy _ w => hval y hy w, ?_⟩
    intro hx _
    rw [hbase hx]
  · let V := U ∩ ({x} : Set M)ᶜ
    have hV : IsOpen V := hU.inter isClosed_singleton.isOpen_compl
    have hcV : center ∈ V := ⟨hc, by simpa using he⟩
    have hxV : x ∉ V := fun h => h.2 (mem_singleton x)
    by_cases hreach : Nonempty (SP (E := E) x center)
    · let tail := reversePath hreach.some
      have hj (y : M) (hy : y ∈ V) := smooth_concat (R y hy.1) tail
      choose Q hQ hQi using hj
      let G (w : List (Form (E := E) (M := M))) (y : M) :=
        ∑ i ∈ Finset.range (w.length + 1), K (w.take i) y * iteratedIntegral 𝓘(ℝ, E) tail (w.drop i)
      refine ⟨V, fun y hy _ => Q y hy, G, hV, hcV, ?_, ?_, fun hx _ => (hxV hx).elim⟩
      · intro w y hy
        exact (ContMDiffAt.sum (t := Finset.range (w.length + 1)) (fun i _ =>
          ((hK (w.take i)).contMDiffAt (hU.mem_nhds hy.1)).mul
            (contMDiffAt_const (c := iteratedIntegral 𝓘(ℝ, E) tail (w.drop i))))).contMDiffWithinAt
      · intro y hy _ w
        simp only [G, hQi y hy w, hval y hy.1]
    · have hfalse (y : M) (hy : y ∈ V) (h : Nonempty (SP (E := E) x y)) : False :=
        hreach ⟨(smooth_concat h.some (R y hy.1)).choose⟩
      exact ⟨V, fun y hy h => (hfalse y hy h).elim, fun _ _ => 0, hV, hcV,
        fun _ => contMDiffOn_const, fun y hy h _ => (hfalse y hy h).elim,
        fun hx _ => (hxV hx).elim⟩

private theorem closing_data [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] (x : M) :
    ∃ (C : List (Form (E := E) (M := M)) → M → ℝ) (L : (y : M) → List (ℝ × SP (E := E) y x)),
      (∀ w, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (C w)) ∧
      (∀ y, C [] y = 1) ∧
      (∀ y, Nonempty (SP (E := E) x y) →
        (List.map Prod.fst (L y)).sum = 1 ∧
        ∀ w, C w y = ((L y).map fun a => a.1 * iteratedIntegral 𝓘(ℝ, E) a.2 w).sum) ∧
      (∀ a ∈ L x, a.2.val.Homotopic (Path.refl x)) := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  choose U Q G ho hi hG hQ hbase using (fun i : M => local_closing_data (E := E) x i)
  have hcover : (univ : Set M) ⊆ ⋃ i, U i := fun y _ => mem_iUnion.mpr ⟨y, hi y⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    («I» := 𝓘(ℝ, E)) isClosed_univ U ho hcover
  have hmem (y : M) (i : ↥(ρ.finsupport y)) : y ∈ U i.val := by
    apply hρ i.val
    exact subset_closure ((ρ.mem_finsupport y).1 i.property)
  let A (y : M) (hy : Nonempty (SP (E := E) x y)) (i : ↥(ρ.finsupport y)) :
      ℝ × SP (E := E) y x := (ρ i.val y, Q i.val y (hmem y i) hy)
  let L (y : M) : List (ℝ × SP (E := E) y x) :=
    if hy : Nonempty (SP (E := E) x y) then (ρ.finsupport y).attach.toList.map (A y hy) else []
  let C : List (Form (E := E) (M := M)) → M → ℝ
    | [] => fun _ => 1
    | a :: w => fun y => ∑ᶠ i, ρ i y * G i (a :: w) y
  have hsmooth (w : List (Form (E := E) (M := M))) (i : M) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => ρ i y * G i w y) := by
    intro y
    by_cases hy : y ∈ U i
    · exact (ρ.toFun i).contMDiff.contMDiffAt.mul ((hG i w).contMDiffAt ((ho i).mem_nhds hy))
    · have hty : y ∈ (tsupport (ρ i))ᶜ := fun hy' => hy (hρ i hy')
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hty] with z hz
      have hzero : ρ i z = 0 := by
        by_contra hn
        exact hz (subset_closure hn)
      simp [hzero]
  have hsupp (w : List (Form (E := E) (M := M))) (y : M) :
      Function.support (fun i => ρ i y * G i w y) ⊆ Function.support (fun i => ρ i y) := by
    intro i hi'
    exact fun h => hi' (by simp [h])
  refine ⟨C, L, ?_, fun _ => rfl, ?_, ?_⟩
  · intro w
    cases w with
    | nil => exact contMDiff_const
    | cons a w =>
      intro y
      obtain ⟨S, hS⟩ := ρ.toPartitionOfUnity.exists_finset_nhds y
      apply (ContMDiffAt.sum (t := S) (fun i _ => (hsmooth (a :: w) i).contMDiffAt)).congr_of_eventuallyEq
      filter_upwards [hS] with z hz
      exact finsum_eq_sum_of_support_subset _ ((hsupp (a :: w) z).trans hz.2)
  · intro y hy
    refine ⟨?_, fun w => ?_⟩
    · simp only [L, dif_pos hy, List.map_map, Finset.sum_map_toList]
      change (∑ i ∈ (ρ.finsupport y).attach, ρ i.val y) = 1
      rw [Finset.sum_attach (ρ.finsupport y) (fun i => ρ i y)]
      exact ρ.sum_finsupport y (mem_univ y)
    · simp only [L, dif_pos hy, List.map_map, Finset.sum_map_toList]
      change C w y = ∑ i ∈ (ρ.finsupport y).attach,
        ρ i.val y * iteratedIntegral 𝓘(ℝ, E) (Q i.val y (hmem y i) hy) w
      have he : (∑ i ∈ (ρ.finsupport y).attach,
          ρ i.val y * iteratedIntegral 𝓘(ℝ, E) (Q i.val y (hmem y i) hy) w) =
        ∑ i ∈ (ρ.finsupport y).attach, ρ i.val y * G i.val w y :=
        Finset.sum_congr rfl (fun i _ => by rw [hQ i.val y (hmem y i) hy])
      rw [he, Finset.sum_attach (ρ.finsupport y) (fun i => ρ i y * G i w y)]
      cases w with
      | nil =>
        symm
        change _ = (1 : ℝ)
        rw [← ρ.sum_finsupport y (mem_univ y)]
        apply Finset.sum_congr rfl
        intro i hii
        rw [hQ i y (hmem y ⟨i, hii⟩) hy]
        simp [iteratedIntegral]
      | cons a w =>
        apply finsum_eq_sum_of_support_subset
        exact (hsupp (a :: w) y).trans (fun i h => (ρ.mem_finsupport y).2 h)
  · intro a ha
    by_cases hx : Nonempty (SP (E := E) x x)
    · simp only [L, dif_pos hx, List.mem_map] at ha
      obtain ⟨i, _, rfl⟩ := ha
      exact hbase i.val (hmem x i) hx
    · simp [L, hx] at ha

private theorem sum_close_word {x y : M} (p : SP (E := E) x y) (L : List (ℝ × SP (E := E) y x))
    (close : SP (E := E) y x → SP (E := E) x x)
    (hclose : ∀ q (w : List (Form (E := E) (M := M))),
      iteratedIntegral 𝓘(ℝ, E) (close q) w =
        ∑ i ∈ Finset.range (w.length + 1),
          iteratedIntegral 𝓘(ℝ, E) p (w.take i) * iteratedIntegral 𝓘(ℝ, E) q (w.drop i))
    (w : List (Form (E := E) (M := M))) :
    (L.map fun aq => aq.1 * iteratedIntegral 𝓘(ℝ, E) (close aq.2) w).sum =
      ∑ i ∈ Finset.range (w.length + 1),
        iteratedIntegral 𝓘(ℝ, E) p (w.take i) *
          (L.map fun aq => aq.1 * iteratedIntegral 𝓘(ℝ, E) aq.2 (w.drop i)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih, hclose a.2 w, Finset.mul_sum, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem weighted_sum_of_const {α : Type*} (L : List (ℝ × α)) (c : ℝ)
    (g : α → ℝ) (hg : ∀ a ∈ L, g a.2 = c) :
    (L.map fun a => a.1 * g a.2).sum = (L.map Prod.fst).sum * c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    rw [hg a (by simp), ih (fun b hb => hg b (by simp [hb]))]

end OMA.S_mo_31813

open OMA.S_mo_31813

theorem OMA.solution : type_of% @OMA.S_mo_31813.main := by
  intro E M _ _ _ _ _ _ _ _ x s f hf hh
  obtain ⟨C, L, hC, hCnil, hL, hLbase⟩ := closing_data (E := E) x
  have hcat (y : M) (p : SP (E := E) x y) (q : SP (E := E) y x) := smooth_concat p q
  choose close hclose hcloseInt using hcat
  let A := iteratedIntegralSpace 𝓘(ℝ, E) (endpoint := fun p : BP (E := E) x => p.1)
    (fun p => p.2) s
  let extend (g : SP (E := E) x x → ℝ) (p : BP (E := E) x) : ℝ :=
    ((L p.1).map fun aq => aq.1 * g (close p.1 p.2 aq.2)).sum
  refine ⟨extend f, ?_, ?_, ?_⟩
  · change extend f ∈ A
    clear hh
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨w, hw, rfl⟩ := hg
      have hformula : extend (fun p => iteratedIntegral 𝓘(ℝ, E) p w) =
          fun p => ∑ i ∈ Finset.range (w.length + 1),
            iteratedIntegral 𝓘(ℝ, E) p.2 (w.take i) * C (w.drop i) p.1 := by
        funext p
        change ((L p.1).map fun aq => aq.1 *
          iteratedIntegral 𝓘(ℝ, E) (close p.1 p.2 aq.2) w).sum = _
        rw [sum_close_word p.2 (L p.1) (close p.1 p.2) (hcloseInt p.1 p.2)]
        simp only [(hL p.1 ⟨p.2⟩).2]
      change extend (fun p => iteratedIntegral 𝓘(ℝ, E) p w) ∈ A
      rw [hformula]
      exact extension_word_mem x s C hC hCnil w hw
    | zero =>
      have hz : extend 0 = 0 := by
        funext p
        simp [extend]
      rw [hz]
      exact A.zero_mem
    | add g k hg hk ig ik =>
      have hadd : extend (g + k) = extend g + extend k := by
        funext p
        simp only [extend, Pi.add_apply, mul_add]
        induction L p.1 with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel
      rw [hadd]
      exact A.add_mem ig ik
    | smul c g hg ig =>
      have hsmul : extend (c • g) = c • extend g := by
        funext p
        simp only [extend, Pi.smul_apply, smul_eq_mul]
        induction L p.1 with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hsmul]
      exact A.smul_mem c ig
  · rintro ⟨y, p⟩ ⟨z, q⟩ hyz hpq
    change z = y at hyz
    subst z
    have hpq' : p.val.Homotopic q.val := by simpa using hpq
    change ((L y).map fun aq => aq.1 * f (close y p aq.2)).sum =
      ((L y).map fun aq => aq.1 * f (close y q aq.2)).sum
    congr 1
    apply List.map_congr_left
    intro a _
    congr 1
    apply hh _ _ rfl
    simpa using (hclose y p a.2).trans ((hpq'.hcomp (Path.Homotopic.refl _)).trans
      (hclose y q a.2).symm)
  · intro p
    change ((L x).map fun aq => aq.1 * f (close x p aq.2)).sum = f p
    rw [weighted_sum_of_const (L x) (f p) (fun q => f (close x p q)) (fun a ha => ?_), (hL x ⟨p⟩).1, one_mul]
    apply hh _ _ rfl
    simpa using (hclose x p a.2).trans
      (((Path.Homotopic.refl p.val).hcomp (hLbase a ha)).trans ⟨Path.Homotopy.transRefl p.val⟩)
