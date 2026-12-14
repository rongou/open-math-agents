import OMAStatements.S_mo_409161
import Mathlib

open OMA.S_mo_409161

namespace OMA.P_mo_409161

private noncomputable def invField (y : Space) : Space :=
  (-Complex.I * y.1 + y.2, -Complex.I * y.2)

private lemma bijective_field : Function.Bijective field := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨invField, ?_, ?_⟩
  · intro x
    ext <;> simp [field, invField] <;> ring_nf <;> simp [Complex.I_sq]
  · intro y
    ext <;> simp [field, invField] <;> ring_nf <;> simp [Complex.I_sq]

private lemma isOpen_punctured : IsOpen punctured :=
  isOpen_compl_singleton

private lemma hasDerivAt_cexp_mul_I (a b : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (((a * t + b : ℝ) : ℂ) * Complex.I))
      ((a : ℂ) * Complex.I * Complex.exp (((a * x + b : ℝ) : ℂ) * Complex.I)) x := by
  have h1 : HasDerivAt (fun t : ℝ => a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have h2 : HasDerivAt (fun t : ℝ => ((a * t + b : ℝ) : ℂ)) (a : ℂ) x :=
    h1.ofReal_comp
  have h3 : HasDerivAt (fun t : ℝ => ((a * t + b : ℝ) : ℂ) * Complex.I)
      ((a : ℂ) * Complex.I) x :=
    h2.mul_const Complex.I
  simpa [mul_comm, mul_left_comm, mul_assoc] using h3.cexp

private lemma cexp_two_pi_I : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 :=
  Complex.exp_two_pi_mul_I

private lemma cexp_neg_two_pi_I :
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_neg, cexp_two_pi_I, inv_one]

private lemma cexp_nat_two_pi_I (m : ℕ) :
    Complex.exp (((2 * Real.pi * ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) = 1 := by
  have h : (((2 * Real.pi * ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) =
      (((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_nat_mul_two_pi_mul_I (m + 1)

private lemma hasDerivAt_alpha_apply
    {α : Space → Space →L[ℝ] ℝ}
    (hα : ∀ x ∈ punctured, HasFDerivAt α (fderiv ℝ α x) x)
    {g w : ℝ → Space} {g' w' : Space} {x : ℝ}
    (hg_mem : g x ∈ punctured)
    (hg : HasDerivAt g g' x) (hw : HasDerivAt w w' x) :
    HasDerivAt (fun s => α (g s) (w s)) (((fderiv ℝ α (g x)) g') (w x) + α (g x) w') x :=
  ((hα (g x) hg_mem).comp_hasDerivAt x hg).clm_apply hw

private lemma homotopy_integral_eq
    {α : Space → Space →L[ℝ] ℝ}
    (hC1 : ContDiffOn ℝ 1 α punctured)
    {a b : ℝ} (hab : a ≤ b)
    {F Ft Fφ Ftφ : ℝ → ℝ → Space}
    (hF_mem : ∀ t ∈ Set.Icc a b, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), F t φ ∈ punctured)
    (hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hFt_cont : Continuous (fun p : ℝ × ℝ => Ft p.1 p.2))
    (hFφ_cont : Continuous (fun p : ℝ × ℝ => Fφ p.1 p.2))
    (hFtφ_cont : Continuous (fun p : ℝ × ℝ => Ftφ p.1 p.2))
    (hdt : ∀ t ∈ Set.Icc a b, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s => F s φ) (Ft t φ) t)
    (hdφ : ∀ t ∈ Set.Icc a b, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun ψ => F t ψ) (Fφ t φ) φ)
    (hdFtφ : ∀ t ∈ Set.Icc a b, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun ψ => Ft t ψ) (Ftφ t φ) φ)
    (hdFφt : ∀ t ∈ Set.Icc a b, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s => Fφ s φ) (Ftφ t φ) t)
    (hsym : ∀ t ∈ Set.Icc a b, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ((fderiv ℝ α (F t φ)) (Ft t φ)) (Fφ t φ) = ((fderiv ℝ α (F t φ)) (Fφ t φ)) (Ft t φ))
    (hperF : ∀ t ∈ Set.Icc a b, F t (2 * Real.pi) = F t 0)
    (hperFt : ∀ t ∈ Set.Icc a b, Ft t (2 * Real.pi) = Ft t 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), α (F b φ) (Fφ b φ) =
    ∫ φ in (0 : ℝ)..(2 * Real.pi), α (F a φ) (Fφ a φ) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hα_cont : ContinuousOn α punctured := hC1.continuousOn
  have hDα_cont : ContinuousOn (fderiv ℝ α) punctured :=
    hC1.continuousOn_fderiv_of_isOpen isOpen_punctured le_rfl
  have hα_fderiv : ∀ x ∈ punctured, HasFDerivAt α (fderiv ℝ α x) x := fun x hx =>
    (((hC1 x hx).differentiableWithinAt one_ne_zero).differentiableAt
      (isOpen_punctured.mem_nhds hx)).hasFDerivAt
  let H : ℝ → ℝ → ℝ := fun t φ =>
    ((fderiv ℝ α (F t φ)) (Ft t φ)) (Fφ t φ) + α (F t φ) (Ftφ t φ)
  let R : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hF_maps : Set.MapsTo (fun p : ℝ × ℝ => F p.1 p.2) R punctured := fun p hp =>
    hF_mem p.1 hp.1 p.2 hp.2
  have hH_cont : ContinuousOn (Function.uncurry H) R := by
    have hDα_comp : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ α (F p.1 p.2)) R :=
      hDα_cont.comp hF_cont.continuousOn hF_maps
    have hα_comp : ContinuousOn (fun p : ℝ × ℝ => α (F p.1 p.2)) R :=
      hα_cont.comp hF_cont.continuousOn hF_maps
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (fderiv ℝ α (F p.1 p.2)) (Ft p.1 p.2)) R :=
      hDα_comp.clm_apply hFt_cont.continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ => ((fderiv ℝ α (F p.1 p.2)) (Ft p.1 p.2)) (Fφ p.1 p.2)) R :=
      h1.clm_apply hFφ_cont.continuousOn
    have h3 : ContinuousOn (fun p : ℝ × ℝ => α (F p.1 p.2) (Ftφ p.1 p.2)) R :=
      hα_comp.clm_apply hFtφ_cont.continuousOn
    exact h2.add h3
  have hH_int_prod : MeasureTheory.Integrable (Function.uncurry H)
      ((MeasureTheory.volume.restrict (Set.Ioc a b)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    have hcomp : IsCompact R := isCompact_Icc.prod isCompact_Icc
    have hintR : MeasureTheory.IntegrableOn (Function.uncurry H) R
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hH_cont.integrableOn_compact hcomp
    have hsub : Set.Ioc a b ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆ R :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    exact hintR.mono_set hsub
  have hφ_zero : ∀ t ∈ Set.Icc a b, ∫ φ in (0 : ℝ)..(2 * Real.pi), H t φ = 0 := by
    intro t ht
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun ψ => α (F t ψ) (Ft t ψ)) (H t φ) φ := by
      intro φ hφ
      rw [Set.uIcc_of_le h2pi] at hφ
      have h1 := hasDerivAt_alpha_apply hα_fderiv (hF_mem t ht φ hφ)
        (hdφ t ht φ hφ) (hdFtφ t ht φ hφ)
      exact h1.congr_deriv (by dsimp [H]; rw [hsym t ht φ hφ])
    have hint : IntervalIntegrable (H t) MeasureTheory.volume 0 (2 * Real.pi) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le h2pi]
      exact hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun φ hφ => ⟨ht, hφ⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      hperF t ht, hperFt t ht, sub_self]
  have hdouble_zero : ∫ t in a..b, ∫ φ in (0 : ℝ)..(2 * Real.pi), H t φ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      exact hφ_zero t ht)]
    simp
  have hswap : ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in a..b, H t φ = 0 := by
    calc
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in a..b, H t φ
        = ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫ t in Set.Ioc a b, H t φ := by
          simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le h2pi]
      _ = ∫ t in Set.Ioc a b, ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), H t φ :=
          (MeasureTheory.integral_integral_swap hH_int_prod).symm
      _ = ∫ t in a..b, ∫ φ in (0 : ℝ)..(2 * Real.pi), H t φ := by
          simp_rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le h2pi]
      _ = 0 := hdouble_zero
  have ht_eval : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∫ t in a..b, H t φ = α (F b φ) (Fφ b φ) - α (F a φ) (Fφ a φ) := by
    intro φ hφ
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s => α (F s φ) (Fφ s φ)) (H t φ) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact hasDerivAt_alpha_apply hα_fderiv (hF_mem t ht φ hφ)
        (hdt t ht φ hφ) (hdFφt t ht φ hφ)
    have hint : IntervalIntegrable (fun t => H t φ) MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, hφ⟩)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsub_zero : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (α (F b φ) (Fφ b φ) - α (F a φ) (Fφ a φ)) = 0 := by
    calc
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (α (F b φ) (Fφ b φ) - α (F a φ) (Fφ a φ))
        = ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in a..b, H t φ := by
          refine intervalIntegral.integral_congr (fun φ hφ => ?_)
          rw [Set.uIcc_of_le h2pi] at hφ
          exact (ht_eval φ hφ).symm
      _ = 0 := hswap
  have hint_slice : ∀ t ∈ Set.Icc a b,
      IntervalIntegrable (fun φ => α (F t φ) (Fφ t φ)) MeasureTheory.volume 0 (2 * Real.pi) := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h2pi]
    have h1 : ContinuousOn (fun φ => α (F t φ)) (Set.Icc 0 (2 * Real.pi)) :=
      hα_cont.comp (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun φ hφ => hF_mem t ht φ hφ)
    have h2 : ContinuousOn (fun φ => Fφ t φ) (Set.Icc 0 (2 * Real.pi)) :=
      (hFφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact h1.clm_apply h2
  rw [intervalIntegral.integral_sub (hint_slice b (Set.right_mem_Icc.mpr hab))
    (hint_slice a (Set.left_mem_Icc.mpr hab))] at hsub_zero
  linarith

private lemma tendsto_integral_param
    {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))
    {ε : ℕ → ℝ}
    (hε_mem : ∀ m, ε m ∈ Set.Icc (0 : ℝ) 1)
    (hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => ∫ φ in (0 : ℝ)..(2 * Real.pi), G (ε m) φ)
      Filter.atTop (nhds (∫ φ in (0 : ℝ)..(2 * Real.pi), G 0 φ)) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall (fun m => ?_)
    have hcont : ContinuousOn (G (ε m)) (Set.uIcc 0 (2 * Real.pi)) := by
      rw [Set.uIcc_of_le h2pi]
      exact hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun φ hφ => ⟨hε_mem m, hφ⟩)
    exact (hcont.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc
  · refine Filter.Eventually.of_forall (fun m => ?_)
    refine Filter.Eventually.of_forall (fun φ hφ => ?_)
    rw [Set.uIoc_of_le h2pi] at hφ
    exact hC (ε m, φ) ⟨hε_mem m, Set.Ioc_subset_Icc_self hφ⟩
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun φ hφ => ?_)
    rw [Set.uIoc_of_le h2pi] at hφ
    have hφ' : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := Set.Ioc_subset_Icc_self hφ
    have hcont0 : ContinuousWithinAt (fun e => G e φ) (Set.Icc (0 : ℝ) 1) 0 :=
      (hG.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun e he => ⟨he, hφ'⟩)) 0 (Set.left_mem_Icc.mpr zero_le_one)
    exact hcont0.tendsto.comp (Filter.tendsto_inf.mpr ⟨hε_tend,
      Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hε_mem)⟩)

private noncomputable def flowS (ε t φ : ℝ) : Space :=
  ((Complex.exp (-((φ : ℂ) * Complex.I)) + ((t * ε : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
      Complex.exp ((t : ℂ) * Complex.I),
    (ε : ℂ) * Complex.exp (((φ + t : ℝ) : ℂ) * Complex.I))

private noncomputable def flowV (ε t φ : ℝ) : Space :=
  ((-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I)) +
      ((t * ε : ℝ) : ℂ) * Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) *
      Complex.exp ((t : ℂ) * Complex.I),
    Complex.I * (ε : ℂ) * Complex.exp (((φ + t : ℝ) : ℂ) * Complex.I))

private noncomputable def loopP (ε φ : ℝ) : Space :=
  (Complex.exp (-((φ : ℂ) * Complex.I)) + 2 * Complex.exp ((φ : ℂ) * Complex.I),
    (ε : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))

private noncomputable def loopPV (ε φ : ℝ) : Space :=
  (-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I)) + 2 * Complex.I * Complex.exp ((φ : ℂ) * Complex.I),
    Complex.I * (ε : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))

private noncomputable def loopQ (ε φ : ℝ) : Space :=
  (Complex.exp (-((φ : ℂ) * Complex.I)), (ε : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))

private noncomputable def loopQV (ε φ : ℝ) : Space :=
  (-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I)),
    Complex.I * (ε : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))

private noncomputable def planarΓ (s φ : ℝ) : Space :=
  ((s : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I)) + 2 * Complex.exp ((φ : ℂ) * Complex.I), 0)

private noncomputable def planarΓs (_ φ : ℝ) : Space :=
  (Complex.exp (-((φ : ℂ) * Complex.I)), 0)

private noncomputable def planarΓφ (s φ : ℝ) : Space :=
  (-(s : ℂ) * Complex.I * Complex.exp (-((φ : ℂ) * Complex.I)) +
    2 * Complex.I * Complex.exp ((φ : ℂ) * Complex.I), 0)

private noncomputable def planarΓsφ (_ φ : ℝ) : Space :=
  (-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I)), 0)

private lemma flowS_mem {ε : ℝ} (hε : ε ≠ 0) (t φ : ℝ) : flowS ε t φ ∈ punctured := by
  intro h0
  have h2 : (flowS ε t φ).2 = 0 := by rw [h0]; rfl
  simp only [flowS] at h2
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε) (Complex.exp_ne_zero _) h2

private lemma hasDerivAt_flowS_t (ε t φ : ℝ) :
    HasDerivAt (fun s => flowS ε s φ) (field (flowS ε t φ)) t := by
  have h1 : HasDerivAt (fun s : ℝ =>
      Complex.exp (-((φ : ℂ) * Complex.I)) + ((s * ε : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      ((ε : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) t := by
    have ha : HasDerivAt (fun s : ℝ => s * ε) ε t := by
      simpa using (hasDerivAt_id t).mul_const ε
    simpa using (ha.ofReal_comp.mul_const (Complex.exp ((φ : ℂ) * Complex.I))).const_add
      (Complex.exp (-((φ : ℂ) * Complex.I)))
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
    simpa using hasDerivAt_cexp_mul_I 1 0 t
  have hfst := h1.mul h2
  have hsnd : HasDerivAt (fun s : ℝ => (ε : ℂ) * Complex.exp (((φ + s : ℝ) : ℂ) * Complex.I))
      ((ε : ℂ) * (Complex.I * Complex.exp (((φ + t : ℝ) : ℂ) * Complex.I))) t := by
    have he := hasDerivAt_cexp_mul_I 1 φ t
    simpa [add_comm] using he.const_mul (ε : ℂ)
  refine (hfst.prodMk hsnd).congr_deriv ?_
  ext
  · simp only [flowS, field]
    have hexp : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) =
        Complex.exp (((φ + t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (ε : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) +
          (Complex.exp (-((φ : ℂ) * Complex.I)) + ((t * ε : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
            (Complex.I * Complex.exp ((t : ℂ) * Complex.I))
        = Complex.I * ((Complex.exp (-((φ : ℂ) * Complex.I)) +
              ((t * ε : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * Complex.exp ((t : ℂ) * Complex.I)) +
            (ε : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hexp]
  · simp only [flowS, field]
    ring

private lemma hasDerivAt_flowS_φ (ε t φ : ℝ) :
    HasDerivAt (fun ψ => flowS ε t ψ) (flowV ε t φ) φ := by
  have he1 : HasDerivAt (fun ψ : ℝ => Complex.exp (-((ψ : ℂ) * Complex.I)))
      (-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I))) φ := by
    simpa [neg_mul] using hasDerivAt_cexp_mul_I (-1) 0 φ
  have he2 : HasDerivAt (fun ψ : ℝ => Complex.exp ((ψ : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) φ := by
    simpa using hasDerivAt_cexp_mul_I 1 0 φ
  have hfst := (he1.add (he2.const_mul ((t * ε : ℝ) : ℂ))).mul_const
    (Complex.exp ((t : ℂ) * Complex.I))
  have hsnd : HasDerivAt (fun ψ : ℝ => (ε : ℂ) * Complex.exp (((ψ + t : ℝ) : ℂ) * Complex.I))
      ((ε : ℂ) * (Complex.I * Complex.exp (((φ + t : ℝ) : ℂ) * Complex.I))) φ := by
    have he := hasDerivAt_cexp_mul_I 1 t φ
    simpa using he.const_mul (ε : ℂ)
  refine (hfst.prodMk hsnd).congr_deriv ?_
  ext <;> simp only [flowV] <;> ring

private lemma hasDerivAt_field_flowS_φ (ε t φ : ℝ) :
    HasDerivAt (fun ψ => field (flowS ε t ψ)) (field (flowV ε t φ)) φ := by
  have h := hasDerivAt_flowS_φ ε t φ
  have h1 : HasDerivAt (fun ψ => (flowS ε t ψ).1) (flowV ε t φ).1 φ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt φ h
  have h2 : HasDerivAt (fun ψ => (flowS ε t ψ).2) (flowV ε t φ).2 φ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt φ h
  exact ((h1.const_mul Complex.I).add h2).prodMk (h2.const_mul Complex.I)

private lemma hasDerivAt_flowV_t (ε t φ : ℝ) :
    HasDerivAt (fun s => flowV ε s φ) (field (flowV ε t φ)) t := by
  have h1 : HasDerivAt (fun s : ℝ =>
      -Complex.I * Complex.exp (-((φ : ℂ) * Complex.I)) +
        ((s * ε : ℝ) : ℂ) * Complex.I * Complex.exp ((φ : ℂ) * Complex.I))
      ((ε : ℂ) * Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) t := by
    have ha : HasDerivAt (fun s : ℝ => s * ε) ε t := by
      simpa using (hasDerivAt_id t).mul_const ε
    simpa [mul_assoc] using
      ((ha.ofReal_comp.mul_const (Complex.I * Complex.exp ((φ : ℂ) * Complex.I))).const_add
        (-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I))))
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
    simpa using hasDerivAt_cexp_mul_I 1 0 t
  have hfst := h1.mul h2
  have hsnd : HasDerivAt (fun s : ℝ => Complex.I * (ε : ℂ) * Complex.exp (((φ + s : ℝ) : ℂ) * Complex.I))
      (Complex.I * (ε : ℂ) * (Complex.I * Complex.exp (((φ + t : ℝ) : ℂ) * Complex.I))) t := by
    have he := hasDerivAt_cexp_mul_I 1 φ t
    simpa [add_comm] using he.const_mul (Complex.I * (ε : ℂ))
  refine (hfst.prodMk hsnd).congr_deriv ?_
  ext
  · simp only [flowV, field]
    have hexp : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) =
        Complex.exp (((φ + t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (ε : ℂ) * Complex.I * Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) +
          (-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I)) +
              ((t * ε : ℝ) : ℂ) * Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) *
            (Complex.I * Complex.exp ((t : ℂ) * Complex.I))
        = Complex.I * ((-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I)) +
              ((t * ε : ℝ) : ℂ) * Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) *
              Complex.exp ((t : ℂ) * Complex.I)) +
            Complex.I * (ε : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hexp]
  · simp only [flowV, field]
    ring

private lemma loopP_mem (ε φ : ℝ) : loopP ε φ ∈ punctured := by
  intro h0
  have h1 : (loopP ε φ).1 = 0 := by rw [h0]; rfl
  simp only [loopP] at h1
  have hnorm : ‖Complex.exp (-((φ : ℂ) * Complex.I)) + 2 * Complex.exp ((φ : ℂ) * Complex.I)‖ = 0 := by
    rw [h1, norm_zero]
  have hge : (1 : ℝ) ≤ ‖Complex.exp (-((φ : ℂ) * Complex.I)) + 2 * Complex.exp ((φ : ℂ) * Complex.I)‖ := by
    have htri := norm_sub_norm_le (2 * Complex.exp ((φ : ℂ) * Complex.I))
      (-Complex.exp (-((φ : ℂ) * Complex.I)))
    have hn1 : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    have hn2 : ‖Complex.exp (-((φ : ℂ) * Complex.I))‖ = 1 := by
      simpa [neg_mul] using Complex.norm_exp_ofReal_mul_I (-φ)
    have h2 : ‖(2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = 2 := by
      rw [norm_mul, Complex.norm_ofNat, hn1, mul_one]
    rw [sub_neg_eq_add, add_comm, norm_neg, h2, hn2] at htri
    linarith
  linarith

private lemma loopQ_mem (ε φ : ℝ) : loopQ ε φ ∈ punctured := by
  intro h0
  have h1 : (loopQ ε φ).1 = 0 := by rw [h0]; rfl
  simp only [loopQ] at h1
  exact Complex.exp_ne_zero _ h1

private lemma planarΓ_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) :
    planarΓ s φ ∈ punctured := by
  intro h0
  have h1 : (planarΓ s φ).1 = 0 := by rw [h0]; rfl
  simp only [planarΓ] at h1
  have hnorm : ‖(s : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I)) + 2 * Complex.exp ((φ : ℂ) * Complex.I)‖ = 0 := by
    rw [h1, norm_zero]
  have hge : (1 : ℝ) ≤ ‖(s : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I)) + 2 * Complex.exp ((φ : ℂ) * Complex.I)‖ := by
    have htri := norm_sub_norm_le (2 * Complex.exp ((φ : ℂ) * Complex.I))
      (-((s : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))))
    have hn1 : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    have hn2 : ‖Complex.exp (-((φ : ℂ) * Complex.I))‖ = 1 := by
      simpa [neg_mul] using Complex.norm_exp_ofReal_mul_I (-φ)
    have h2 : ‖(2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = 2 := by
      rw [norm_mul, Complex.norm_ofNat, hn1, mul_one]
    have hs_norm : ‖(s : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))‖ = s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, hn2, mul_one]
    rw [sub_neg_eq_add, add_comm, norm_neg, h2, hs_norm] at htri
    linarith [hs.2]
  linarith

private lemma fderiv_sym_planar
    {α : Space → Space →L[ℝ] ℝ}
    (hdα : ∀ x ∈ punctured, ∀ v : Space,
      (fderiv ℝ α x (field x)) v = (fderiv ℝ α x v) (field x))
    {z : ℂ} (hz : z ≠ 0) (u v : ℂ) :
    ((fderiv ℝ α (z, 0)) (u, 0)) (v, 0) = ((fderiv ℝ α (z, 0)) (v, 0)) (u, 0) := by
  let x : Space := (z, 0)
  have hx : x ∈ punctured := by
    intro h0
    have : z = 0 := congrArg Prod.fst h0
    exact hz this
  have hdecomp : ∀ w : ℂ, (w, (0 : ℂ)) = (w / z).im • field x + (w / z).re • x := by
    intro w
    ext
    · simp only [x, field, Prod.smul_fst, Prod.fst_add, Complex.real_smul, add_zero]
      have hreim : ((w / z).re : ℂ) + ((w / z).im : ℂ) * Complex.I = w / z :=
        Complex.re_add_im (w / z)
      calc
        w = (w / z) * z := (div_mul_cancel₀ w hz).symm
        _ = (((w / z).re : ℂ) + ((w / z).im : ℂ) * Complex.I) * z := by rw [hreim]
        _ = ((w / z).im : ℂ) * (Complex.I * z) + ((w / z).re : ℂ) * z := by ring
    · simp [x, field]
  have hfx : ((fderiv ℝ α x) (field x)) x = ((fderiv ℝ α x) x) (field x) := hdα x hx x
  change ((fderiv ℝ α x) (u, 0)) (v, 0) = ((fderiv ℝ α x) (v, 0)) (u, 0)
  rw [hdecomp u, hdecomp v]
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfx]
  ring

private lemma no_adapted_one_form :
    ¬ ∃ α : Space → Space →L[ℝ] ℝ,
      ContDiffOn ℝ 1 α punctured ∧
      (∀ x ∈ punctured, 0 < α x (field x)) ∧
      (∀ x ∈ punctured, ∀ v : Space,
        (fderiv ℝ α x (field x)) v = (fderiv ℝ α x v) (field x)) := by
  rintro ⟨α, hC1, hpos, hdα⟩
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := h2pi_pos.le
  let T : ℕ → ℝ := fun m => 2 * Real.pi * ((m : ℝ) + 1)
  let ε : ℕ → ℝ := fun m => 2 / T m
  have hT_pos : ∀ m, 0 < T m := fun m => by dsimp [T]; positivity
  have hε_pos : ∀ m, 0 < ε m := fun m => div_pos zero_lt_two (hT_pos m)
  have hTε : ∀ m, T m * ε m = 2 := fun m => mul_div_cancel₀ 2 (hT_pos m).ne'
  have hε_mem : ∀ m, ε m ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    refine ⟨(hε_pos m).le, ?_⟩
    dsimp [ε, T]
    rw [div_le_one (by positivity)]
    have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_three.le
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have hT_tend : Filter.Tendsto T Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact Filter.Tendsto.const_mul_atTop h2pi_pos h1
    exact tendsto_const_nhds.div_atTop hT_tend
  have hflow_eq : ∀ m : ℕ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), α (loopP (ε m) φ) (loopPV (ε m) φ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), α (loopQ (ε m) φ) (loopQV (ε m) φ) := by
    intro m
    have hcontS : Continuous (fun p : ℝ × ℝ => flowS (ε m) p.1 p.2) := by
      unfold flowS; fun_prop
    have hcontF : Continuous (fun p : ℝ × ℝ => field (flowS (ε m) p.1 p.2)) := by
      unfold field; fun_prop
    have hcontV : Continuous (fun p : ℝ × ℝ => flowV (ε m) p.1 p.2) := by
      unfold flowV; fun_prop
    have hcontW : Continuous (fun p : ℝ × ℝ => field (flowV (ε m) p.1 p.2)) := by
      unfold field; fun_prop
    have hper : ∀ t ∈ Set.Icc (0 : ℝ) (T m), flowS (ε m) t (2 * Real.pi) = flowS (ε m) t 0 := by
      intro t _
      ext
      · simp only [flowS, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
          Complex.ofReal_mul, Complex.ofReal_ofNat, cexp_two_pi_I, cexp_neg_two_pi_I]
      · simp only [flowS, zero_add]
        have hexp : Complex.exp (((2 * Real.pi + t : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((t : ℂ) * Complex.I) := by
          have : (((2 * Real.pi + t : ℝ) : ℂ) * Complex.I) =
              (2 * (Real.pi : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.exp_add, cexp_two_pi_I, one_mul]
        rw [hexp]
    have hhom := homotopy_integral_eq hC1 (hT_pos m).le
      (F := flowS (ε m)) (Ft := fun t φ => field (flowS (ε m) t φ))
      (Fφ := flowV (ε m)) (Ftφ := fun t φ => field (flowV (ε m) t φ))
      (fun t _ φ _ => flowS_mem (hε_pos m).ne' t φ)
      hcontS hcontF hcontV hcontW
      (fun t _ φ _ => hasDerivAt_flowS_t (ε m) t φ)
      (fun t _ φ _ => hasDerivAt_flowS_φ (ε m) t φ)
      (fun t _ φ _ => hasDerivAt_field_flowS_φ (ε m) t φ)
      (fun t _ φ _ => hasDerivAt_flowV_t (ε m) t φ)
      (fun t _ φ _ => hdα _ (flowS_mem (hε_pos m).ne' t φ) _)
      hper
      (fun t ht => by rw [hper t ht])
    have hT_exp : Complex.exp ((T m : ℂ) * Complex.I) = 1 := cexp_nat_two_pi_I m
    have hST : ∀ φ, flowS (ε m) (T m) φ = loopP (ε m) φ := by
      intro φ
      ext
      · simp only [flowS, loopP, hTε m, hT_exp, mul_one, Complex.ofReal_ofNat]
      · simp only [flowS, loopP]
        have : (((φ + T m : ℝ) : ℂ) * Complex.I) =
            ((φ : ℂ) * Complex.I) + ((T m : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_add, hT_exp, mul_one]
    have hVT : ∀ φ, flowV (ε m) (T m) φ = loopPV (ε m) φ := by
      intro φ
      ext
      · simp only [flowV, loopPV, hTε m, hT_exp, mul_one, Complex.ofReal_ofNat]
      · simp only [flowV, loopPV]
        have : (((φ + T m : ℝ) : ℂ) * Complex.I) =
            ((φ : ℂ) * Complex.I) + ((T m : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_add, hT_exp, mul_one]
    have hS0 : ∀ φ, flowS (ε m) 0 φ = loopQ (ε m) φ := by
      intro φ
      ext <;> simp [flowS, loopQ]
    have hV0 : ∀ φ, flowV (ε m) 0 φ = loopQV (ε m) φ := by
      intro φ
      ext <;> simp [flowV, loopQV]
    simpa only [hST, hVT, hS0, hV0] using hhom
  have hP_cont : ContinuousOn (Function.uncurry fun e φ => α (loopP e φ) (loopPV e φ))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => loopP p.1 p.2) := by unfold loopP; fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ => loopPV p.1 p.2) := by unfold loopPV; fun_prop
    exact (hC1.continuousOn.comp h1.continuousOn (fun p _ => loopP_mem p.1 p.2)).clm_apply
      h2.continuousOn
  have hQ_cont : ContinuousOn (Function.uncurry fun e φ => α (loopQ e φ) (loopQV e φ))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => loopQ p.1 p.2) := by unfold loopQ; fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ => loopQV p.1 p.2) := by unfold loopQV; fun_prop
    exact (hC1.continuousOn.comp h1.continuousOn (fun p _ => loopQ_mem p.1 p.2)).clm_apply
      h2.continuousOn
  have htendP := tendsto_integral_param hP_cont hε_mem hε_tend
  have htendQ := tendsto_integral_param hQ_cont hε_mem hε_tend
  have hlim_eq :
      ∫ φ in (0 : ℝ)..(2 * Real.pi), α (loopP 0 φ) (loopPV 0 φ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), α (loopQ 0 φ) (loopQV 0 φ) := by
    have htendP' : Filter.Tendsto (fun m => ∫ φ in (0 : ℝ)..(2 * Real.pi), α (loopQ (ε m) φ) (loopQV (ε m) φ))
        Filter.atTop (nhds (∫ φ in (0 : ℝ)..(2 * Real.pi), α (loopP 0 φ) (loopPV 0 φ))) := by
      simpa only [hflow_eq] using htendP
    exact tendsto_nhds_unique htendP' htendQ
  have hplanar_eq :
      ∫ φ in (0 : ℝ)..(2 * Real.pi), α (planarΓ 1 φ) (planarΓφ 1 φ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), α (planarΓ 0 φ) (planarΓφ 0 φ) := by
    have hcontΓ : Continuous (fun p : ℝ × ℝ => planarΓ p.1 p.2) := by unfold planarΓ; fun_prop
    have hcontΓs : Continuous (fun p : ℝ × ℝ => planarΓs p.1 p.2) := by unfold planarΓs; fun_prop
    have hcontΓφ : Continuous (fun p : ℝ × ℝ => planarΓφ p.1 p.2) := by unfold planarΓφ; fun_prop
    have hcontΓsφ : Continuous (fun p : ℝ × ℝ => planarΓsφ p.1 p.2) := by unfold planarΓsφ; fun_prop
    refine homotopy_integral_eq hC1 zero_le_one
      (F := planarΓ) (Ft := planarΓs) (Fφ := planarΓφ) (Ftφ := planarΓsφ)
      (fun s hs φ _ => planarΓ_mem hs φ)
      hcontΓ hcontΓs hcontΓφ hcontΓsφ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s _ φ _
      have h1 : HasDerivAt (fun r : ℝ =>
          (r : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I)) + 2 * Complex.exp ((φ : ℂ) * Complex.I))
          (Complex.exp (-((φ : ℂ) * Complex.I))) s := by
        simpa using (((hasDerivAt_id s).ofReal_comp.mul_const
          (Complex.exp (-((φ : ℂ) * Complex.I)))).add_const (2 * Complex.exp ((φ : ℂ) * Complex.I)))
      exact h1.prodMk (hasDerivAt_const s (0 : ℂ))
    · intro s _ φ _
      have he1 : HasDerivAt (fun ψ : ℝ => Complex.exp (-((ψ : ℂ) * Complex.I)))
          (-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I))) φ := by
        simpa [neg_mul] using hasDerivAt_cexp_mul_I (-1) 0 φ
      have he2 : HasDerivAt (fun ψ : ℝ => Complex.exp ((ψ : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) φ := by
        simpa using hasDerivAt_cexp_mul_I 1 0 φ
      have h1 := ((he1.const_mul (s : ℂ)).add (he2.const_mul (2 : ℂ))).prodMk
        (hasDerivAt_const φ (0 : ℂ))
      refine h1.congr_deriv ?_
      ext
      · simp [planarΓφ]; ring
      · simp [planarΓφ]
    · intro s _ φ _
      have he1 : HasDerivAt (fun ψ : ℝ => Complex.exp (-((ψ : ℂ) * Complex.I)))
          (-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I))) φ := by
        simpa [neg_mul] using hasDerivAt_cexp_mul_I (-1) 0 φ
      exact he1.prodMk (hasDerivAt_const φ (0 : ℂ))
    · intro s _ φ _
      have h1 : HasDerivAt (fun r : ℝ =>
          -(r : ℂ) * Complex.I * Complex.exp (-((φ : ℂ) * Complex.I)) +
            2 * Complex.I * Complex.exp ((φ : ℂ) * Complex.I))
          (-Complex.I * Complex.exp (-((φ : ℂ) * Complex.I))) s := by
        have ha : HasDerivAt (fun r : ℝ => -(r : ℂ)) (-1 : ℂ) s :=
          (hasDerivAt_id s).ofReal_comp.neg
        simpa [mul_assoc] using
          ((ha.mul_const (Complex.I * Complex.exp (-((φ : ℂ) * Complex.I)))).add_const
            (2 * Complex.I * Complex.exp ((φ : ℂ) * Complex.I)))
      exact h1.prodMk (hasDerivAt_const s (0 : ℂ))
    · intro s hs φ _
      have hmem := planarΓ_mem hs φ
      have hz : (planarΓ s φ).1 ≠ 0 := by
        intro h0
        apply hmem
        ext
        · exact h0
        · rfl
      exact fderiv_sym_planar hdα hz _ _
    · intro s _
      ext <;> simp [planarΓ, cexp_neg_two_pi_I]
    · intro s _
      ext <;> simp [planarΓs, cexp_neg_two_pi_I]
  have hΓ1 : ∀ φ, planarΓ 1 φ = loopP 0 φ := by
    intro φ; ext <;> simp [planarΓ, loopP]
  have hΓφ1 : ∀ φ, planarΓφ 1 φ = loopPV 0 φ := by
    intro φ; ext <;> simp [planarΓφ, loopPV]
  have hΓφ0 : ∀ φ, planarΓφ 0 φ = field (planarΓ 0 φ) := by
    intro φ
    ext
    · simp [planarΓφ, planarΓ, field]; ring
    · simp [planarΓφ, planarΓ, field]
  have hQV0 : ∀ φ, loopQV 0 φ = -field (loopQ 0 φ) := by
    intro φ; ext <;> simp [loopQV, loopQ, field]
  have hpos_int : 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), α (planarΓ 0 φ) (field (planarΓ 0 φ)) := by
    refine intervalIntegral.integral_pos h2pi_pos ?_ (fun φ _ => (hpos _ (planarΓ_mem (Set.left_mem_Icc.mpr zero_le_one) φ)).le)
      ⟨0, Set.left_mem_Icc.mpr h2pi, hpos _ (planarΓ_mem (Set.left_mem_Icc.mpr zero_le_one) 0)⟩
    have h1 : Continuous (fun φ => planarΓ 0 φ) := by unfold planarΓ; fun_prop
    have h2 : Continuous (fun φ => field (planarΓ 0 φ)) := by unfold field; fun_prop
    exact (hC1.continuousOn.comp h1.continuousOn
      (fun φ _ => planarΓ_mem (Set.left_mem_Icc.mpr zero_le_one) φ)).clm_apply h2.continuousOn
  have hneg_int : 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), α (loopQ 0 φ) (field (loopQ 0 φ)) := by
    refine intervalIntegral.integral_pos h2pi_pos ?_ (fun φ _ => (hpos _ (loopQ_mem 0 φ)).le)
      ⟨0, Set.left_mem_Icc.mpr h2pi, hpos _ (loopQ_mem 0 0)⟩
    have h1 : Continuous (fun φ => loopQ 0 φ) := by unfold loopQ; fun_prop
    have h2 : Continuous (fun φ => field (loopQ 0 φ)) := by unfold field; fun_prop
    exact (hC1.continuousOn.comp h1.continuousOn (fun φ _ => loopQ_mem 0 φ)).clm_apply h2.continuousOn
  have hQ_neg : ∫ φ in (0 : ℝ)..(2 * Real.pi), α (loopQ 0 φ) (loopQV 0 φ) =
      -∫ φ in (0 : ℝ)..(2 * Real.pi), α (loopQ 0 φ) (field (loopQ 0 φ)) := by
    simp_rw [hQV0, map_neg, intervalIntegral.integral_neg]
  simp_rw [hΓ1, hΓφ1, hΓφ0] at hplanar_eq
  linarith

end OMA.P_mo_409161

theorem OMA.solution : type_of% @OMA.S_mo_409161.main :=
  ⟨OMA.P_mo_409161.bijective_field, OMA.P_mo_409161.no_adapted_one_form⟩
