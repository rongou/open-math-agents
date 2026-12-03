import OMAStatements.S_mo_436715
import Mathlib
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Counter
noncomputable section
abbrev X := lp (fun _ : ℕ => ℝ) 1
def e (n : ℕ) : X := lp.single 1 n 1
def c (n : ℕ) : X →L[ℝ] ℝ := lp.evalCLM ℝ _ 1 n
def a (n : ℕ) : ℝ := (1/2 : ℝ)^n
def I (n : ℕ) := Ioc (a (n+1)) (a n)
def d (n : ℕ) := a n - a (n+1)
lemma pos n : 0 < d n := by unfold d a; rw [pow_succ]; have := pow_pos (by norm_num : (0:ℝ)<1/2) n; linarith
lemma uniq {s n m} (h : s ∈ I n) (g : s ∈ I m) : n = m := by
  have mono : Antitone a := pow_right_anti₀ (by norm_num) (by norm_num)
  rcases lt_trichotomy n m with H|H|H
  · have := mono (Nat.succ_le_of_lt H); exact False.elim ((not_lt_of_ge (le_trans g.2 this)) h.1)
  · exact H
  · have := mono (Nat.succ_le_of_lt H); exact False.elim ((not_lt_of_ge (le_trans h.2 this)) g.1)
def P (n : ℕ) := (c n).smulRight ((d n)⁻¹ • e n)
def B (s : ℝ) : X →L[ℝ] X := by classical exact if h : ∃ n, s ∈ I n then P h.choose else 0
lemma onI {s n} (h : s ∈ I n) : B s = P n := by classical unfold B; split <;> rename_i H; exact congrArg P (uniq H.choose_spec h); exact (H ⟨n,h⟩).elim
lemma comp s : IsCompactOperator (B s) := by
  classical unfold B; split
  · rename_i h
    let v := (d h.choose)⁻¹ • e h.choose
    refine ⟨(fun r : ℝ => r • v) '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image (by fun_prop), ?_⟩
    filter_upwards [(c h.choose).continuous.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one)] with x hx
    exact ⟨_,hx,rfl⟩
  · exact isCompactOperator_zero
lemma en n : ‖e n‖ = 1 := by simp [e,lp.norm_single]
lemma vol n : volume.real (I n) = d n := by unfold I; rw [Real.volume_real_Ioc]; exact max_eq_left (pos n).le
lemma normint x n : (∫ s in I n, ‖B s x‖) = ‖c n x‖ := by
  calc _ = ∫ _s in I n, ‖P n x‖ := setIntegral_congr_fun measurableSet_Ioc (fun s hs => congrArg (fun f : X →L[ℝ] X => ‖f x‖) (onI hs))
       _ = _ := by rw [setIntegral_const,vol]; simp [P,norm_smul,en,Real.norm_eq_abs,abs_of_pos (pos n)]; field_simp [(pos n).ne']
lemma sn (x : X) : Summable (fun n => ‖c n x‖) := by change Summable (fun n => ‖x n‖); simpa using x.property.summable (by norm_num : 0 < (1:ℝ≥0∞).toReal)
lemma integ x : Integrable (fun s => B s x) := by
  classical
  have hu : IntegrableOn (fun s => B s x) (⋃ n, I n) := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · intro n; apply (integrableOn_const (C := P n x) (hs := measure_Ioc_lt_top.ne)).congr_fun _ measurableSet_Ioc
      intro s hs; exact congrArg (fun f : X →L[ℝ] X => f x) (onI hs).symm
    · simp only [normint]; exact sn x
  apply integrableOn_univ.mp; rw [← union_compl_self (⋃ n, I n),integrableOn_union]; refine ⟨hu,?_⟩
  apply (integrableOn_zero.congr_fun _ ((MeasurableSet.iUnion fun n => (measurableSet_Ioc : MeasurableSet (I n))).compl))
  intro s hs; have hn : ¬ ∃ n, s ∈ I n := fun ⟨n,h⟩ => hs (mem_iUnion.mpr ⟨n,h⟩); simp [B,hn]
lemma ce (k n : ℕ) : c k (e n) = if n=k then 1 else 0 := by classical change (Pi.single (M := fun _ : ℕ => ℝ) n 1) k = _; by_cases h : n=k <;> simp_all [eq_comm]
lemma fixE n : (∫ s in Ioc 0 1, B s (e n)) = e n := by
  classical
  have hh : (fun s => B s (e n)) = (I n).indicator (fun _ => (d n)⁻¹ • e n) := by
    funext s; by_cases h : s ∈ I n
    · simp [onI h,P,ce,h]
    · rw [indicator_of_notMem h]; change B s (e n) = 0; unfold B; split <;> rename_i H
      · have hn : n ≠ H.choose := fun eq => h (eq ▸ H.choose_spec); simp [P,ce,hn]
      · simp
  have sub : I n ⊆ Ioc 0 1 := fun s hs => ⟨lt_trans (by positivity : 0 < (1/2:ℝ)^(n+1)) hs.1,hs.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hm : MeasurableSet (I n) := measurableSet_Ioc
  rw [hh,integral_indicator hm,Measure.restrict_restrict hm,inter_eq_left.mpr sub,setIntegral_const,vol,smul_smul,mul_inv_cancel₀ (pos n).ne',one_smul]
def total : X →L[ℝ] ℝ := LinearMap.mkContinuous ({toFun := fun x => ∑' n, c n x, map_add' := fun x y => by simp [map_add,(sn x).of_norm.tsum_add (sn y).of_norm], map_smul' := fun r x => by simp [map_smul,tsum_mul_left]} : X →ₗ[ℝ] ℝ) 1 (by intro x; simp only [LinearMap.coe_mk,AddHom.coe_mk,one_mul]; apply (norm_tsum_le_tsum_norm (sn x)).trans; change (∑' n, ‖x n‖) ≤ ‖x‖; exact le_of_eq (by simpa using (lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ℝ≥0∞).toReal) x).symm))
end
end Counter
open Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436715.main) := by
  intro H
  obtain ⟨K,hK,h⟩ := H X 1 zero_lt_one B (fun s _ => comp s) (fun x => (integ x).integrableOn)
  let w : ℕ → WeakSpace ℝ X := fun n => e n
  have hw n : w n ∈ K := by change (e n : WeakSpace ℝ X) ∈ K; rw [← fixE n]; exact h (e n) (en n).le
  have hm : map w atTop ≤ 𝓟 K := by rw [le_principal_iff,mem_map]; exact Eventually.of_forall hw
  obtain ⟨z,_,hz⟩ := hK.exists_clusterPt (f := map w atTop) hm
  have test (f : X →L[ℝ] ℝ) {r : ℝ} (hr : Tendsto (fun n => f (e n)) atTop (𝓝 r)) : f z = r := by
    have hc : Continuous (fun x : WeakSpace ℝ X => f x) := by exact WeakBilin.eval_continuous _ f
    exact eq_of_nhds_neBot (hz.map hc.continuousAt (tendsto_map'_iff.mpr hr))
  have z0 : z = (0 : X) := by
    apply Subtype.ext; funext k
    apply test (c k); apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop k] with n hn; simp [ce,hn.ne']
  have one := test total (r := 1) (by apply tendsto_const_nhds.congr; intro n; change 1 = ∑' k, c k (e n); simp [ce])
  rw [z0] at one
  exact zero_ne_one ((map_zero total).symm.trans one)
