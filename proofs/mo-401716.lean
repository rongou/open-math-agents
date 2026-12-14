import OMAStatements.S_mo_401716
import Mathlib

open OMA.S_mo_401716 Filter
open scoped Topology

private noncomputable def basisVec (n : ℕ) : ell1 := lp.single 1 n 1

private lemma basisNorm (n : ℕ) : ‖basisVec n‖ = 1 := by
  simp [basisVec, lp.norm_single]

private lemma esum (x : ell1) : Summable (fun n => ‖x n‖) := by
  simpa using (lp.memℓp x).summable (by simp)

private lemma enorm (x : ell1) : ‖x‖ = ∑' n, ‖x n‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) x

private abbrev ops := ell1 →L[ℝ] ell1

private noncomputable def U : Ultrafilter ℕ := Ultrafilter.of atTop

private def obs (b : Bool) (n : ℕ) (x : ell1) : ℝ := x 0 + (if b then x (n+1) else 0)

private lemma coordSmall (x : ell1) : Tendsto (fun n => x n) atTop (𝓝 0) :=
  (esum x).of_norm.tendsto_atTop_zero

private lemma Ule : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

private lemma obs_le (b : Bool) (n : ℕ) (x : ell1) : ‖obs b n x‖ ≤ ‖x‖ := by
  cases b with
  | false => simpa [obs] using lp.norm_apply_le_norm (p := 1) one_ne_zero x 0
  | true =>
    have h := (esum x).sum_le_tsum ({0,n+1} : Finset ℕ) (fun i _ => norm_nonneg _)
    rw [enorm]
    exact (norm_add_le _ _).trans (by simpa using h)

private noncomputable def series (b : Bool) (T : ops) (n : ℕ) := obs b n (T (basisVec (n+1)))

private lemma series_le (b : Bool) (T : ops) (n : ℕ) : ‖series b T n‖ ≤ ‖T‖ :=
  (obs_le ..).trans (by simpa [basisNorm] using T.le_opNorm (basisVec (n+1)))

private noncomputable def valF (b : Bool) (T : ops) := (U : Filter ℕ).limUnder (series b T)

private noncomputable def rOp : ops := (lp.tsumCLM ℝ ℕ ℝ).smulRight (basisVec 0)

private lemma tsumBound (x : ell1) : ‖lp.tsumCLM ℝ ℕ ℝ x‖ ≤ ‖x‖ := by
  rw [enorm]
  exact norm_tsum_le_tsum_norm (esum x)

private lemma ulim {E : Type*} [TopologicalSpace E] {s : Set E} (hs : IsCompact s) (f : ℕ → E) (hf : ∀ n, f n ∈ s) : ∃ a, Tendsto f (U : Filter ℕ) (𝓝 a) := by
  obtain ⟨a, -, ha⟩ := hs.ultrafilter_le_nhds (U.map f) (by
    apply Filter.le_principal_iff.mpr
    change ∀ᶠ n in (U : Filter ℕ), f n ∈ s
    exact Filter.Eventually.of_forall hf)
  exact ⟨a, ha⟩

private lemma rNorm : ‖rOp‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa [rOp, norm_smul, basisNorm] using tsumBound x

private lemma rCompact : IsCompactOperator rOp := by
  refine ⟨(fun t : ℝ => t • basisVec 0) '' Metric.closedBall 0 1, (isCompact_closedBall (0 : ℝ) 1).image (continuous_id.smul continuous_const), ?_⟩
  apply Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ell1) zero_lt_one)
  intro x hx
  refine ⟨lp.tsumCLM ℝ ℕ ℝ x, ?_, rfl⟩
  simpa [Metric.mem_closedBall] using (tsumBound x).trans (by simpa [Metric.mem_closedBall] using hx)

private lemma rBasis (n : ℕ) : rOp (basisVec n) = basisVec 0 := by
  simp [rOp, basisVec, lp.tsumCLM, lp.single_apply]

private lemma tendF (b : Bool) (T : ops) : Tendsto (series b T) (U : Filter ℕ) (𝓝 (valF b T)) := by
  obtain ⟨a, ha⟩ := ulim (isCompact_closedBall (0 : ℝ) ‖T‖) (series b T) (fun n => by simpa [Metric.mem_closedBall, dist_zero_right] using series_le b T n)
  rwa [valF, ha.limUnder_eq]

private lemma diagSmall (T : compactOpsEll1) : Tendsto (fun n => (T.val (basisVec (n+1))) (n+1)) (U : Filter ℕ) (𝓝 0) := by
  have hc : IsCompactOperator T.val := T.property
  obtain ⟨s, hs, hsub⟩ := hc.image_closedBall_subset_compact (f := T.val.toLinearMap) 1
  obtain ⟨x,hx⟩ := ulim hs (fun n => T.val (basisVec (n+1))) (fun n => hsub ⟨_, by simp [Metric.mem_closedBall, basisNorm], rfl⟩)
  have hx' := tendsto_iff_norm_sub_tendsto_zero.mp hx
  have hdiff : Tendsto (fun n => (T.val (basisVec (n+1)) - x) (n+1)) (U : Filter ℕ) (𝓝 0) := by
    apply squeeze_zero_norm (fun n => lp.norm_apply_le_norm (p := 1) one_ne_zero _ _) hx'
  have hcoord := ((coordSmall x).comp (tendsto_add_atTop_nat 1)).mono_left Ule
  convert hdiff.add hcoord using 1 <;> simp [Function.comp_def]

private lemma valBound (b : Bool) (T : ops) : ‖valF b T‖ ≤ ‖T‖ := le_of_tendsto (tendF b T).norm (Eventually.of_forall (series_le b T))

private noncomputable def functional (b : Bool) : StrongDual ℝ ops :=
  LinearMap.mkContinuous ({toFun := valF b
                           map_add' := by
                             intro T S
                             apply (tendF b (T+S)).limUnder_eq.symm.trans
                             apply Tendsto.limUnder_eq
                             convert (tendF b T).add (tendF b S) using 1
                             funext n
                             cases b <;> simp [series, obs, add_add_add_comm]
                           map_smul' := by
                             intro c T
                             apply (tendF b (c • T)).limUnder_eq.symm.trans
                             apply Tendsto.limUnder_eq
                             convert (tendF b T).const_smul c using 1 <;> try rfl
                             funext n
                             cases b <;> simp [series, obs, smul_add, mul_add] } : ops →ₗ[ℝ] ℝ) 1 (by intro T; simpa using valBound b T)

private lemma agreeF (T : compactOpsEll1) : functional true T.val = functional false T.val := by
  change valF true T.val = valF false T.val
  apply (tendF true T.val).limUnder_eq.symm.trans
  apply Tendsto.limUnder_eq
  convert (tendF false T.val).add (diagSmall T) using 1
  · funext n; simp [series, obs]
  · simp

private lemma fId (b : Bool) : functional b (ContinuousLinearMap.id ℝ ell1) = (if b then 1 else 0) := by
  change valF b _ = _
  apply (tendF b _).limUnder_eq.symm.trans
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr
  intro n
  cases b <;> simp [series, obs, basisVec, lp.single_apply]

private lemma fRank (b : Bool) : functional b rOp = 1 := by
  change valF b rOp = 1
  apply (tendF b rOp).limUnder_eq.symm.trans
  apply Tendsto.limUnder_eq
  have heq : (series b rOp) = (fun _ => (1 : ℝ)) := by
    funext n
    change obs b n (rOp (basisVec (n + 1))) = 1
    rw [rBasis]
    cases b <;> simp [obs, basisVec, lp.single_apply]
  rw [heq]
  exact tendsto_const_nhds

private lemma obstruction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (R : Y) (hR : ‖R‖ ≤ 1) (f g : StrongDual ℝ X)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) (ha : ∀ x : Y, g x = f x)
    (hr : f R = 1) (hne : f ≠ g) : ¬ IsWeakHahnBanachSmooth Y := by
  intro h
  let y := f.comp Y.subtypeL
  have hyR : y R = 1 := hr
  have hy : ‖y‖ ≤ 1 := by
    apply y.opNorm_le_bound zero_le_one
    intro x
    exact (f.le_opNorm x.val).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  have aux := y.le_opNorm R
  rw [hyR, norm_one] at aux
  have h1 : ‖y‖ = 1 := le_antisymm hy (by nlinarith [mul_le_mul_of_nonneg_left hR (norm_nonneg y)])
  have h2 : ‖R‖ = 1 := by rw [h1, one_mul] at aux; exact le_antisymm hR aux
  have heq (F : StrongDual ℝ X) (hF : ‖F‖ ≤ 1) (hFR : F R = 1) : ‖F‖ = ‖y‖ := by
    rw [h1]; apply le_antisymm hF
    have hh := F.le_opNorm (R : X)
    rw [hFR, norm_one] at hh
    change 1 ≤ ‖F‖ * ‖R‖ at hh
    simpa [h2] using hh
  obtain ⟨z, -, hz⟩ := h y ⟨R, h2, by rw [hyR, norm_one, h1]⟩
  exact hne ((hz f ⟨fun _ => rfl, heq f hf hr⟩).trans (hz g ⟨ha, heq g hg ((ha R).trans hr)⟩).symm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401716.main) := by
  apply obstruction compactOpsEll1 ⟨rOp, rCompact⟩ rNorm (functional false) (functional true) _ _ agreeF (fRank false)
  · intro he
    have hh := congrArg (fun f : StrongDual ℝ ops => f (ContinuousLinearMap.id ℝ ell1)) he
    change functional false _ = functional true _ at hh
    rw [fId, fId] at hh
    norm_num at hh
  all_goals
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    rw [one_mul]
    exact valBound _ T
