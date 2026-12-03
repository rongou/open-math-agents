import OMAStatements.S_mo_458292
import Mathlib
open Set Filter Topology OMA.S_mo_458292
open scoped ContDiff
noncomputable section
private def e (x : ℝ) : ℂ := Circle.exp x
private lemma es : ContDiff ℝ ∞ e := by
  change ContDiff ℝ ∞ fun x : ℝ => Complex.exp (Complex.ofRealCLM x * Complex.I)
  fun_prop
private def r (j : ℕ) (u : Circle) (i : ℕ) : Circle := if i = j then u else 1
private def rot (j : ℕ) (u : Circle) : G where
  toFun p := (p.1, r j u p.1 * p.2)
  invFun p := (p.1, (r j u p.1)⁻¹ * p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  cont := continuous_fst.prodMk (((continuous_of_discreteTopology : Continuous (r j u)).comp continuous_fst).mul continuous_snd)
  icont := continuous_fst.prodMk ((((continuous_of_discreteTopology : Continuous (r j u)).comp continuous_fst).inv).mul continuous_snd)
  sm := fun i => (contDiff_const.mul es : ContDiff ℝ ∞ (fun x => (r j u i : ℂ) * e x))
  ism := fun i => (contDiff_const.mul es : ContDiff ℝ ∞ (fun x => ((r j u i)⁻¹ : Circle) * e x))
  supp := ⟨j+1, by intro p h; simp [r, show p.1 ≠ j by omega]⟩
private def ident : G := rot 0 1
private lemma kn (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
private lemma form (j i k : ℕ) (u : Circle) (x : ℝ) : iteratedDeriv k (coord (rot j u).toFun i) x = (r j u i : ℂ) * iteratedDeriv k e x := by
  change iteratedDeriv k (fun y => (r j u i : ℂ) * e y) x = _
  exact iteratedDeriv_const_mul (r j u i : ℂ) ((es.of_le (kn k)).contDiffAt)
private lemma cv (j : ℕ) (u : ℕ → Circle) (hu : Tendsto u atTop (𝓝 1)) : Conv (fun n => rot j (u n)) ident := by
  refine ⟨j+1, ?_, ?_, .of_forall (by intros; rfl), ?_⟩
  · intro p _; simp [ident,rot,r]
  · intro n p h; simp [rot,r, show p.1 ≠ j by omega]
  intro i k
  have hh : Tendsto (fun n => (r j (u n) i : ℂ)) atTop (𝓝 1) := by
    by_cases h : i = j
    · have hc : Continuous (fun z : Circle => (z : ℂ)) := by fun_prop
      have hc' : Tendsto (fun n => (u n : ℂ)) atTop (𝓝 ((1 : Circle) : ℂ)) := (hc.tendsto 1).comp hu
      simpa [r,h] using hc'
    · simp [r,h]
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp (es.continuous_iteratedDeriv k (kn k))).continuousOn (K := Icc 0 (2 * Real.pi))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hh (ε / (|B|+1)) (by positivity)] with n hn
  intro x hx
  rw [dist_comm, dist_eq_norm, ident, form, form]
  have h1 : (r 0 1 i : ℂ) = 1 := by simp [r]
  rw [h1, ← sub_mul, norm_mul]
  have hb := hB (mem_image_of_mem _ hx)
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show ‖iteratedDeriv k e x‖ ≤ |B|+1 by dsimp at hb; linarith [le_abs_self B]) (norm_nonneg _)) hn

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458292.main) := by
  rintro ⟨t,hp,ht⟩
  letI := t
  letI : PolishSpace G := hp
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  obtain ⟨a,ha,hpos,ha0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let u := fun n => Circle.exp (a n)
  have hu : Tendsto u atTop (𝓝 1) := by
    change Tendsto (fun n => Circle.exp (a n)) atTop (𝓝 1)
    rw [← show Circle.exp 0 = 1 by norm_num]
    exact (Circle.exp.continuous.tendsto 0).comp ha0
  have hne : ∀ᶠ n in atTop, u n ≠ 1 := by
    filter_upwards [ha0.eventually (gt_mem_nhds (show (0:ℝ) < 2 * Real.pi by positivity))] with n hn
    intro he
    obtain ⟨m,hm⟩ := Circle.exp_eq_one.mp he
    have hm0 : (0:ℝ) < m := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ 2 * Real.pi by positivity), hpos n]
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m by exact_mod_cast (Int.add_one_le_iff.mpr (show 0 < m by exact_mod_cast hm0)))
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) Real.pi_pos.le]
  have pick (j : ℕ) : ∃ n, u n ≠ 1 ∧ dist (rot j (u n)) ident < a j :=
    (hne.and (Metric.tendsto_nhds.mp ((ht _ _).2 (cv j u hu)) _ (hpos j))).exists
  choose v hv hd using pick
  have lim : Tendsto (fun j => rot j (u (v j))) atTop (𝓝 ident) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [ha0.eventually (gt_mem_nhds hε)] with j hj using (hd j).trans hj
  obtain ⟨N,_,hN,_⟩ := (ht _ _).1 lim
  have hh := congrArg Prod.snd (hN N (N,1) le_rfl)
  exact hv N (by simpa [rot,r] using hh)
end
