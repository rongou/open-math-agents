import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2
import Mathlib

/-!
# Eliminate massless Wick profiles from the Yang--Mills construction step

Credit: @ordinarybob. The finite-volume definitions and kernel conventions are
those of the published problem. The only free-field profiles left to analyze
are those containing a positive mass. No existence or mass-gap claim is made.
-/

noncomputable section
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R2
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set Polynomial
open scoped Topology Polynomial InnerProductSpace BigOperators



theorem eventually_suitable {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ}
    (t : WilsonFamily.SeparatedTest n) {order : ℕ → ℕ} (ho : StrictMono order) :
    ∀ᶠ k : ℕ in atTop, C.suitable (order k) t := by
  obtain ⟨R,hR⟩ := t.hasCompactSupport.isBounded.subset_closedBall (0 : Points n)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*R)
  filter_upwards [eventually_ge_atTop M] with k hk
  intro x hx i a
  have bound : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall,dist_zero_right] using hR hx
  have c1 := PiLp.norm_apply_le x i
  have c2 := PiLp.norm_apply_le (x i) a
  have h1 := C.periodStrict.id_le (order k)
  have h2 := ho.id_le k
  have ck : (M:ℝ) ≤ (C.period (order k)).val := by exact_mod_cast hk.trans (h2.trans h1)
  rw [Real.norm_eq_abs] at c2
  exact ⟨by linarith [neg_abs_le (x i a)],by linarith [le_abs_self (x i a)]⟩

theorem massless_kernel_scale (m : Hierarchy.Mode) (hm : m.mass = 0) {r : ℝ}
    (hr : 0 < r) (p : Space) :
    r * m.kernel 1 (r • p) =
      r^(m.timeOrder + m.spatialOrder) * m.kernel r p := by
  have root : Real.sqrt (r^2*‖p‖^2) = r*‖p‖ := by rw [← mul_pow,Real.sqrt_sq (mul_nonneg hr.le (norm_nonneg p))]
  simp only [Hierarchy.Mode.kernel,hm,NNReal.coe_zero,zero_pow (by decide : 2 ≠ 0),
    zero_add,Real.sqrt_sq (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    m.homogeneous p r hr,pow_add,mul_pow,root,one_mul,neg_mul]
  by_cases hp : ‖p‖=0
  · simp [hp]
  · field_simp

theorem massless_mode_power (m : Hierarchy.Mode) (hm : m.mass = 0) {r : ℝ} (hr : 0 < r) :
    (∫ p : Space, m.kernel r p) =
       (∫ p : Space, m.kernel 1 p) * (r⁻¹)^(2+m.timeOrder+m.spatialOrder) := by
  have integrated := congrArg (fun f : Space → ℝ => ∫ p, f p)
      (funext (massless_kernel_scale m hm hr))
  change (∫ p : Space, r*m.kernel 1 (r • p)) = ∫ p : Space, r^(m.timeOrder+m.spatialOrder)*m.kernel r p at integrated
  simp only [integral_const_mul] at integrated
  rw [Measure.integral_comp_smul_of_nonneg volume (m.kernel 1) r (hR:=hr.le)] at integrated
  have dim : Module.finrank ℝ Space = 3 := by simp [Space,SpaceAxis]
  simp only [dim,smul_eq_mul] at integrated
  rw [pow_add,pow_add,inv_pow,inv_pow,inv_pow]
  field_simp at integrated ⊢
  rw [pow_add] at integrated
  linear_combination -integrated




/-- No real polynomial in the inverse distance has a finite nonzero logarithmically
normalized eighth-order limit. Polynomials of any degree and any cancellations are allowed. -/
theorem log_weighted_poly {P : ℝ[X]} {a : ℝ}
    (h : Tendsto (fun x : ℝ => (Real.log x)^2 * (P.eval x / x^8)) atTop (𝓝 a)) :
    a = 0 := by
  have small : Tendsto (fun x : ℝ => ((Real.log x)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop)
  have ratio : Tendsto (fun x : ℝ => P.eval x / x^8) atTop (𝓝 0) := by
    have H := h.mul small
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have ne := (Real.log_pos hx).ne'
    field_simp
  have E : P.degree < ((X:ℝ[X])^8).degree := by
    apply (div_tendsto_atTop_zero_iff_degree_lt _ _ (pow_ne_zero _ X_ne_zero)).mp
    simpa using ratio
  by_cases P0 : P=0
  · subst P
    simp at h
    exact h.symm
  have d : P.natDegree < 8 := by
    rw [← natDegree_lt_natDegree_iff P0] at E
    simpa using E
  have bound : P.degree ≤ ((X:ℝ[X])^7).degree := by
    rw [degree_eq_natDegree P0]
    simp; omega
  obtain ⟨b,hb⟩ : ∃ b : ℝ, Tendsto (fun x : ℝ => P.eval x / x^7) atTop (𝓝 b) := by
    rcases lt_or_eq_of_le bound with e|e
    · exact ⟨0,by simpa using (div_tendsto_atTop_zero_of_degree_lt P ((X:ℝ[X])^7) e)⟩
    · exact ⟨_,by simpa using (div_tendsto_atTop_leadingCoeff_div_of_degree_eq P ((X:ℝ[X])^7) e)⟩
  have slow : Tendsto (fun x : ℝ => (Real.log x)^2 / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
  have vanish := slow.mul hb
  rw [zero_mul] at vanish
  apply tendsto_nhds_unique h (vanish.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp
  <;> ring




theorem massless_profile_poly (terms : List (ℂ × Hierarchy.Track))
    (hm : ∀ w ∈ terms, ∀ i, (w.2.modes i).mass = 0) :
    ∃ P : ℝ[X], ∀ r : ℝ, 0 < r → (Hierarchy.wickProfile terms r).re = P.eval r⁻¹ := by
  induction terms with
  | nil => exact ⟨0,by simp [Hierarchy.wickProfile]⟩
  | cons w ws ih =>
    obtain ⟨Q,hQ⟩ := ih (fun v hv i => hm v (List.mem_cons_of_mem _ hv) i)
    let track : ℝ[X] := ∏ i : Fin w.2.n,
      Polynomial.C (∫ p : Space, (w.2.modes i).kernel 1 p) *
      Polynomial.X^(2+(w.2.modes i).timeOrder+(w.2.modes i).spatialOrder)
    refine ⟨Polynomial.C w.1.re*track+Q,?_⟩
    intro r hr
    have evalT : track.eval r⁻¹ = ∏ i : Fin w.2.n, ∫ p : Space, (w.2.modes i).kernel r p := by
      simp only [track,Polynomial.eval_prod,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
      apply Finset.prod_congr rfl
      intro i _
      exact (massless_mode_power _ (hm w List.mem_cons_self i) hr).symm
    simp [Hierarchy.wickProfile,Complex.mul_re,evalT,← hQ r hr]
    rw [← Complex.ofReal_prod]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- A nonzero logarithmically normalized trace cannot agree near zero with
any finite Wick profile made entirely of massless modes. -/
theorem excludes_massless {f : ℝ → ℂ} {a : ℝ} (ha : a ≠ 0)
    (asymp : Tendsto (fun r : ℝ => (r^8*(Real.log r⁻¹)^2) • f r) (𝓝[>] 0) (𝓝 (a:ℂ)))
    (terms : List (ℂ × Hierarchy.Track)) (hm : ∀ w ∈ terms, ∀ i, (w.2.modes i).mass = 0) :
    ¬ f =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms := by
  intro h
  obtain ⟨P,hP⟩ := massless_profile_poly terms hm
  have re := Complex.continuous_re.continuousAt.tendsto.comp (asymp.comp tendsto_inv_atTop_nhdsGT_zero)
  simp only [Complex.ofReal_re] at re
  apply ha
  apply log_weighted_poly (P:=P)
  apply re.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_inv_atTop_nhdsGT_zero.eventually h] with x hx heq
  change ((x⁻¹^8*(Real.log (x⁻¹)⁻¹)^2) • f x⁻¹).re = _
  rw [heq,Complex.smul_re,hP x⁻¹ (inv_pos.mpr hx)]
  simp only [smul_eq_mul,inv_inv,inv_pow,div_eq_mul_inv]
  ring


private lemma amplitude_positive {g : GaugeGroup} (hg : g.IsSimple) :
    0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 := by
  obtain ⟨x,hx,y,_,hne⟩ := hg.1
  have nz : x ≠ 0 := by intro e; simp [e] at hne
  letI : Nontrivial g.lieAlgebra :=
    ⟨⟨⟨x,hx⟩,0,fun eq => nz (congrArg Subtype.val eq)⟩⟩
  have pos : 0 < Module.finrank ℝ g.lieAlgebra := Module.finrank_pos
  positivity

/-- Construct the continuum hierarchy with its centered trace and short-distance
law. Compact test boxes, positivity of the amplitude and the free-profile
exclusions are no longer required as part of the construction. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧ ∃ T : Hierarchy C,
      (∀ n (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n), ∃ row : ℕ → ℂ,
        (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p))) ∧
        Tendsto (fun k => row (order k))
          atTop (𝓝 (∫ x, t x * T.correlation none (T.project ∘ v) x))) ∧
      T.Reconstructed ∧ T.OperatorProductExpansion ∧
      (∀ f : YangMills.TestFunction, inner ℂ T.theory.fields.vacuum.1
        (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
      Tendsto (fun r : ℝ => (r^8*(Real.log r⁻¹)^2) • T.traceTwo r) (𝓝[>] 0)
        (𝓝 ((3*(Module.finrank ℝ g.lieAlgebra : ℝ)/Real.pi^4 : ℝ) : ℂ)) ∧
      HasCurvatureFieldContent T ∧ HasTranslationStressTensor T

/-- The remaining analytic question involves only explicit free kernels with at
least one positive-mass mode. No gauge group or continuum construction occurs. -/
def H2 : Prop :=
  ∀ terms : List (ℂ × Hierarchy.Track),
    (∃ w ∈ terms, ∃ i, 0 < (w.2.modes i).mass) →
    ∀ a : ℝ, 0 < a →
      ¬ Tendsto (fun r : ℝ => (r^8*(Real.log r⁻¹)^2) • Hierarchy.wickProfile terms r)
        (𝓝[>] 0) (𝓝 (a:ℂ))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H1 := by
  intro build mixed g hg
  obtain ⟨C,reg,ord,strict,T,rows,rec,ope,center,uv,curv,stress⟩ := build g hg
  have pos := amplitude_positive hg
  refine ⟨C,reg,ord,strict,T,⟨?_,rec,ope,⟨center,pos,uv,?_⟩⟩,curv,stress⟩
  · intro n v t
    exact ⟨eventually_suitable C t strict,rows n v t⟩
  · intro terms
    by_cases mm : ∃ w ∈ terms, ∃ i, 0 < (w.2.modes i).mass
    · intro e
      exact mixed terms mm _ pos (uv.congr' (e.mono fun r hr => by rw [hr]))
    · apply excludes_massless pos.ne' uv terms
      intro w hw i
      exact le_antisymm (le_of_not_gt (fun h => mm ⟨w,hw,i,h⟩)) (by positivity)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R2

end
