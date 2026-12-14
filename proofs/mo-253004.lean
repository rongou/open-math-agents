import OMAStatements.S_mo_253004
import Mathlib

open MeasureTheory

namespace OMA.X253004

open OMA.S_mo_253004

noncomputable def chi : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

theorem chi0 : chi 0 = 1 := chi.one_of_mem_closedBall (by simp [chi])

theorem chi_int (p : Measure ℝ) [IsLocallyFiniteMeasure p] : Integrable chi p :=
  chi.continuous.integrable_of_hasCompactSupport chi.hasCompactSupport

noncomputable def phi (m : ℕ) (x : ℝ) : ℝ := Real.sin (((m : ℝ) + 1) * x) / ((m : ℝ) + 1) * chi x

theorem test_phi (m : ℕ) : IsTest (phi m) := by
  refine ⟨?_, ?_⟩
  · unfold phi
    exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _).mul chi.contDiff
  · exact chi.hasCompactSupport.mul_left

theorem deriv_phi (m : ℕ) : iteratedDeriv 1 (phi m) 0 = 1 := by
  have hc : HasDerivAt chi (deriv chi 0) 0 :=
    ((chi.contDiff (n := 1)).differentiable (by norm_num) 0).hasDerivAt
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul ((m : ℝ) + 1)).sin).div_const
    ((m : ℝ) + 1)).mul hc
  rw [iteratedDeriv_one]
  have e : phi m = (fun x => Real.sin (((m : ℝ) + 1) * id x) / ((m : ℝ) + 1)) * ⇑chi := rfl
  rw [e, h.deriv, chi0]
  have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp
  field_simp
  exact hm0

theorem bound_phi (m : ℕ) (x : ℝ) : ‖phi m x‖ ≤ chi x / ((m : ℝ) + 1) := by
  unfold phi
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
    abs_of_nonneg (chi.nonneg' x)]
  have h1 := Real.abs_sin_le_one (((m : ℝ) + 1) * x)
  have h2 := chi.nonneg' x
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hm.le
  nlinarith

theorem int_bound (p : Measure ℝ) [IsLocallyFiniteMeasure p] (m : ℕ) :
    |∫ x, phi m x ∂p| ≤ (∫ x, chi x ∂p) / ((m : ℝ) + 1) := by
  rw [← Real.norm_eq_abs, ← integral_div]
  exact norm_integral_le_of_norm_le ((chi_int p).div_const _)
    (Filter.Eventually.of_forall (bound_phi m))

theorem notMeasure (p q : Measure ℝ) [IsLocallyFiniteMeasure p] [IsLocallyFiniteMeasure q]
    (c : ℝ) (hc : c ≠ 0) :
    ¬ ∀ φ, IsTest φ → pair p q φ = c * iteratedDeriv 1 φ 0 := by
  intro h
  set K := (∫ x, chi x ∂p) + (∫ x, chi x ∂q) with hK
  have hcpos : 0 < |c| := abs_pos.2 hc
  obtain ⟨m, hm⟩ := exists_nat_gt (K / |c|)
  have e := h (phi m) (test_phi m)
  rw [deriv_phi, mul_one] at e
  have b1 := int_bound p m
  have b2 := int_bound q m
  have hpair : |pair p q (phi m)| ≤ K / ((m : ℝ) + 1) := by
    unfold pair
    rw [hK, add_div]
    exact (abs_sub _ _).trans (add_le_add b1 b2)
  rw [e] at hpair
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hm1] at hpair
  rw [div_lt_iff₀ hcpos] at hm
  nlinarith

noncomputable def R : Rep where
  n := 1
  pos := fun k => if k = 1 then Measure.dirac 0 else 0
  neg := fun _ => 0
  pos_lf := by
    intro k
    show IsLocallyFiniteMeasure (if k = 1 then Measure.dirac (0 : ℝ) else 0)
    split <;> infer_instance
  neg_lf := by intro k; infer_instance

noncomputable def R' : Rep where
  n := 1
  pos := fun k => if k = 1 then Measure.dirac 0 + volume else 0
  neg := fun _ => 0
  pos_lf := by
    intro k
    show IsLocallyFiniteMeasure (if k = 1 then Measure.dirac (0 : ℝ) + volume else 0)
    split
    · exact ⟨fun x => ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
        rw [Measure.add_apply]
        exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, by simp⟩⟩⟩
    · infer_instance
  neg_lf := by intro k; infer_instance

theorem int_deriv_zero (φ : ℝ → ℝ) (hφ : IsTest φ) : ∫ x, deriv φ x = 0 := by
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hc : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  exact integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (hd x).hasDerivAt)
    (hc.integrable_of_hasCompactSupport hφ.2.deriv)
    (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2)

theorem summand_R (φ : ℝ → ℝ) :
    (-1 : ℝ) ^ 1 * pair (R.pos 1) (R.neg 1) (iteratedDeriv 1 φ) = -1 * iteratedDeriv 1 φ 0 := by
  simp [R, pair, integral_dirac]

theorem summand_R' (φ : ℝ → ℝ) (hφ : IsTest φ) :
    (-1 : ℝ) ^ 1 * pair (R'.pos 1) (R'.neg 1) (iteratedDeriv 1 φ) =
      -1 * iteratedDeriv 1 φ 0 := by
  have hc : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  have hi : Integrable (deriv φ) volume := hc.integrable_of_hasCompactSupport hφ.2.deriv
  have hi2 : Integrable (deriv φ) (Measure.dirac 0) := hc.integrable_of_hasCompactSupport hφ.2.deriv
  show (-1 : ℝ) ^ 1 * ((∫ x, iteratedDeriv 1 φ x ∂(Measure.dirac 0 + volume)) -
    ∫ x, iteratedDeriv 1 φ x ∂(0 : Measure ℝ)) = _
  simp only [iteratedDeriv_one]
  rw [integral_add_measure hi2 hi, integral_dirac, int_deriv_zero φ hφ]
  simp

theorem act_R (φ : ℝ → ℝ) : R.act φ = -1 * iteratedDeriv 1 φ 0 := by
  unfold Rep.act
  rw [show R.n = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one, summand_R]
  simp [R, pair]

theorem act_R' (φ : ℝ → ℝ) (hφ : IsTest φ) : R'.act φ = -1 * iteratedDeriv 1 φ 0 := by
  unfold Rep.act
  rw [show R'.n = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one, summand_R' φ hφ]
  simp [R', pair]

theorem minimal_of (T : Rep) (hT : T.n = 1) (hact : ∀ φ, IsTest φ → T.act φ = -1 * iteratedDeriv 1 φ 0) :
    MinimalOrder T := by
  intro S hS
  rw [hT]
  by_contra hlt
  have hn : S.n = 0 := by omega
  haveI := S.pos_lf 0
  haveI := S.neg_lf 0
  apply notMeasure (S.pos 0) (S.neg 0) (-1) (by norm_num)
  intro φ hφ
  rw [← hact φ hφ, ← hS φ hφ]
  unfold Rep.act
  rw [hn]
  simp

theorem summands_of (T : Rep) (hT : T.n = 1)
    (hs : ∀ φ, IsTest φ → (-1 : ℝ) ^ 1 * pair (T.pos 1) (T.neg 1) (iteratedDeriv 1 φ) =
      -1 * iteratedDeriv 1 φ 0) : SummandsMinimal T := by
  intro k hk1 hkn ⟨j, p, q, hj, hp, hq, h⟩
  have hk : k = 1 := by omega
  subst hk
  have hj0 : j = 0 := by omega
  subst hj0
  apply notMeasure p q (-1) (by norm_num)
  intro φ hφ
  have := h φ hφ
  rw [hs φ hφ] at this
  simpa using this.symm

end OMA.X253004

open MeasureTheory OMA.S_mo_253004 OMA.X253004 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro h
  have hS : SameDist R R' := fun φ hφ => by rw [act_R, act_R' φ hφ]
  have := h R R' (minimal_of R rfl (fun φ _ => act_R φ)) (summands_of R rfl (fun φ _ => summand_R φ))
    (minimal_of R' rfl act_R') (summands_of R' rfl summand_R') hS 1 le_rfl chi
    ⟨chi.contDiff, chi.hasCompactSupport⟩
  have hi : Integrable chi volume := chi_int volume
  have hi2 : Integrable chi (Measure.dirac 0) := chi_int _
  change (∫ x, chi x ∂(Measure.dirac 0)) - (∫ x, chi x ∂(0 : Measure ℝ)) =
    (∫ x, chi x ∂(Measure.dirac 0 + volume)) - (∫ x, chi x ∂(0 : Measure ℝ)) at this
  rw [integral_add_measure hi2 hi] at this
  have hpos : 0 < ∫ x, chi x := chi.integral_pos
  simp at this
  linarith
