import OMAStatements.S_mo_63842
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/- Crux. For every r : ℕ, if 0 < bestBall r, there exists w : SobolevPair 3
such that w ∈ symmetricGraph 3 r, q w = 1, and quartic w = bestBall r.
The compactness input is that for every r : ℕ the set
Prod.fst '' {v ∈ smoothPairs 3 (Metric.ball 0 (r : ℝ)) | q v ≤ 2}
is totally bounded in L².
-/

open OMA.S_mo_63842
open MeasureTheory Filter Set
open scoped ContDiff ENNReal NNReal Topology

namespace MO63842

private noncomputable def smoothPairs (N : ℕ) (Ω : Set (Point N)) : Submodule ℝ (SobolevPair N) where
  carrier := {u | ∃ f : Point N → ℝ,
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
      u.1 =ᵐ[volume] f ∧ u.2 =ᵐ[volume] gradient f}
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, by simp [HasCompactSupport, tsupport], by simp [tsupport],
      Lp.coeFn_zero .., ?_⟩
    simp only [gradient_fun_const']
    exact Lp.coeFn_zero (Point N) 2 volume
  add_mem' := by
    rintro u v ⟨f, hf, hfc, hfs, huf, hug⟩ ⟨g, hg, hgc, hgs, hvg, hvd⟩
    refine ⟨f + g, hf.add hg, hfc.add hgc, (tsupport_add f g).trans (union_subset hfs hgs), ?_, ?_⟩
    · exact (Lp.coeFn_add u.1 v.1).trans (huf.add hvg)
    · refine (Lp.coeFn_add u.2 v.2).trans ?_
      filter_upwards [hug, hvd] with x hx hy
      change u.2 x + v.2 x = gradient (f + g) x
      simp only [hx, hy, gradient]
      rw [fderiv_add (hf.differentiable (by simp) x)
        (hg.differentiable (by simp) x), map_add]
  smul_mem' := by
    rintro c u ⟨f, hf, hfc, hfs, huf, hug⟩
    refine ⟨c • f, hf.const_smul c, hfc.smul_left,
      (tsupport_smul_subset_right (fun _ : Point N => c) f).trans hfs, ?_, ?_⟩
    · exact (Lp.coeFn_smul c u.1).trans (huf.const_smul c)
    · refine (Lp.coeFn_smul c u.2).trans ?_
      filter_upwards [hug] with x hx
      change c • u.2 x = gradient (c • f) x
      simp only [hx, gradient]
      rw [fderiv_const_smul (hf.differentiable (by simp) x) c, map_smul]

private noncomputable def graph (N : ℕ) (Ω : Set (Point N)) : Submodule ℝ (SobolevPair N) :=
  (smoothPairs N Ω).topologicalClosure

private theorem mem_graph {N : ℕ} {Ω : Set (Point N)} {u : SobolevPair N} :
    u ∈ graph N Ω ↔ u ∈ sobolevClosure N Ω := Iff.rfl

private theorem graph_mono {N : ℕ} {Ω Ω' : Set (Point N)} (h : Ω ⊆ Ω') :
    graph N Ω ≤ graph N Ω' := by
  apply closure_mono
  rintro u ⟨f, hf, hc, hs, h1, h2⟩
  exact ⟨f, hf, hc, hs.trans h, h1, h2⟩

private noncomputable def sobolevConstant : ℝ≥0 :=
  SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Point 3)) 2

private theorem sobolev6_smooth {Ω : Set (Point 3)} {u : SobolevPair 3}
    (hu : u ∈ smoothPairs 3 Ω) :
    eLpNorm u.1 6 volume ≤ (sobolevConstant : ℝ≥0∞) * ‖u.2‖ₑ := by
  obtain ⟨f, hf, hc, -, h1, h2⟩ := hu
  have hdim : Module.finrank ℝ (Point 3) = 3 := by simp
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure (Point 3))
    (hf.of_le (by simp) : ContDiff ℝ 1 f) hc (p := 2) (p' := 6)
    (by norm_num) (by omega) (by rw [hdim]; norm_num)
  have hn : eLpNorm (fderiv ℝ f) 2 volume = eLpNorm (gradient f) 2 volume := by
    apply eLpNorm_congr_norm_ae
    exact Eventually.of_forall fun x => by
      rw [← toDual_gradient]
      exact (InnerProductSpace.toDual ℝ (Point 3)).norm_map _
  rw [eLpNorm_congr_ae h1, Lp.enorm_def, eLpNorm_congr_ae h2, ← hn]
  simpa [sobolevConstant] using h

private theorem sobolev6 {Ω : Set (Point 3)} {u : SobolevPair 3} (hu : u ∈ graph 3 Ω) :
    eLpNorm u.1 6 volume ≤ (sobolevConstant : ℝ≥0∞) * ‖u.2‖ₑ := by
  obtain ⟨v, hv, hvu⟩ := mem_closure_iff_seq_limit.mp hu
  have hfst : Tendsto (fun n => (v n).1) atTop (𝓝 u.1) := (continuous_fst.tendsto u).comp hvu
  obtain ⟨σ, hσ, hσae⟩ := (tendstoInMeasure_of_tendsto_Lp hfst).exists_seq_tendsto_ae
  have hnorm : Tendsto (fun n => (sobolevConstant : ℝ≥0∞) * ‖(v (σ n)).2‖ₑ) atTop
      (𝓝 ((sobolevConstant : ℝ≥0∞) * ‖u.2‖ₑ)) := by
    have h₂ : Tendsto (fun n => (v (σ n)).2) atTop (𝓝 u.2) := ((continuous_snd.tendsto u).comp hvu).comp hσ.tendsto_atTop
    exact ENNReal.Tendsto.const_mul h₂.enorm (Or.inr ENNReal.coe_ne_top)
  apply le_of_forall_gt
  intro b hb
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  have hbound : ∀ᶠ n in atTop, eLpNorm (v (σ n)).1 6 volume ≤ c :=
    ((tendsto_order.mp hnorm).2 c hc).mono fun n hn =>
      (sobolev6_smooth (hv (σ n))).trans hn.le
  exact (Lp.eLpNorm_le_of_ae_tendsto hbound
    (fun n => Lp.aestronglyMeasurable (v (σ n)).1) hσae).trans_lt hcb

private theorem interpolation4 {f : Point 3 → ℝ} (hf : AEStronglyMeasurable f volume) :
    (eLpNorm f 4 volume) ^ (4 : ℝ) ≤
      eLpNorm f 2 volume * (eLpNorm f 6 volume) ^ (3 : ℝ) := by
  letI : ENNReal.HolderTriple 2 2 1 := ⟨by
    rw [← ENNReal.coe_inv_two, ← ENNReal.coe_add]
    norm_num⟩
  have h3 : AEStronglyMeasurable (fun x => ‖f x‖ ^ (3 : ℝ)) volume :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 : ℝ))).comp_aestronglyMeasurable hf.norm
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    h3 hf.norm
  have h1 : (fun x => ‖f x‖ * ‖f x‖ ^ (3 : ℝ)) = fun x => ‖f x‖ ^ (4 : ℝ) := by
    funext x
    simp only [Real.rpow_ofNat]
    ring
  change eLpNorm (fun x => ‖f x‖ * ‖f x‖ ^ (3 : ℝ)) 1 volume ≤ _ at h
  rw [h1, eLpNorm_norm_rpow f (by norm_num : 0 < (4 : ℝ)),
    eLpNorm_norm_rpow f (by norm_num : 0 < (3 : ℝ)), eLpNorm_norm] at h
  norm_num at h
  simpa only [ENNReal.rpow_ofNat] using h

private theorem graph_memLp_four {Ω : Set (Point 3)} {u : SobolevPair 3}
    (hu : u ∈ graph 3 Ω) : MemLp (fun x => u.1 x) 4 volume := by
  refine ⟨Lp.aestronglyMeasurable u.1, ?_⟩
  have h6 : eLpNorm u.1 6 volume < (⊤ : ℝ≥0∞) :=
    (sobolev6 hu).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (enorm_lt_top))
  have h := (interpolation4 (Lp.aestronglyMeasurable u.1)).trans_lt
    (ENNReal.mul_lt_top (Lp.memLp u.1).eLpNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h6.ne))
  by_contra! htop
  rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact (lt_irrefl _) h

private theorem graphLp_four_bound {Ω : Set (Point 3)} {u : SobolevPair 3}
    (hu : u ∈ graph 3 Ω) :
    eLpNorm u.1 4 volume ≤ (↑(max 1 sobolevConstant) : ℝ≥0∞) * ‖u‖ₑ := by
  let K : ℝ≥0∞ := ↑(max 1 sobolevConstant)
  have hK₁ : 1 ≤ K := by
    change ((1 : ℝ≥0) : ℝ≥0∞) ≤ ↑(max 1 sobolevConstant)
    exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have hK₆ : (sobolevConstant : ℝ≥0∞) ≤ K := by
    exact ENNReal.coe_le_coe.mpr (le_max_right _ _)
  have h₁ : ‖u.1‖ₑ ≤ ‖u‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_fst_le u)
  have h₂ : ‖u.2‖ₑ ≤ ‖u‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_snd_le u)
  have h2 : eLpNorm u.1 2 volume ≤ K * ‖u‖ₑ := by
    rw [← Lp.enorm_def]
    exact h₁.trans (by simpa using mul_le_mul' hK₁ (le_refl ‖u‖ₑ))
  have h6 : eLpNorm u.1 6 volume ≤ K * ‖u‖ₑ :=
    (sobolev6 hu).trans (mul_le_mul' hK₆ h₂)
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 4)).mp
  calc
    (eLpNorm u.1 4 volume) ^ (4 : ℝ) ≤
        eLpNorm u.1 2 volume * (eLpNorm u.1 6 volume) ^ (3 : ℝ) :=
      interpolation4 (Lp.aestronglyMeasurable u.1)
    _ ≤ (K * ‖u‖ₑ) * (K * ‖u‖ₑ) ^ (3 : ℝ) :=
      mul_le_mul' h2 (ENNReal.rpow_le_rpow h6 (by norm_num))
    _ = (K * ‖u‖ₑ) ^ (4 : ℝ) := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, show (4 : ℝ) = (4 : ℕ) by norm_num,
        ENNReal.rpow_natCast, ENNReal.rpow_natCast, pow_succ' _ 3]

private instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 1200000 in
private noncomputable def toL4 (Ω : Set (Point 3)) :
    graph 3 Ω →L[ℝ] Lp ℝ 4 (volume : Measure (Point 3)) :=
  LinearMap.mkContinuous
    { toFun := fun u => (graph_memLp_four u.property).toLp (fun x => u.1.1 x)
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (graph_memLp_four u.property),
          MemLp.coeFn_toLp (graph_memLp_four v.property),
          MemLp.coeFn_toLp (graph_memLp_four (u + v).property),
          Lp.coeFn_add u.1.1 v.1.1,
          Lp.coeFn_add ((graph_memLp_four u.property).toLp _) ((graph_memLp_four v.property).toLp _)]
          with x hu hv huv h₂ h₄
        exact huv.trans (h₂.trans (h₄.trans (congrArg₂ (· + ·) hu hv)).symm)
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (graph_memLp_four u.property),
          MemLp.coeFn_toLp (graph_memLp_four (c • u).property),
          Lp.coeFn_smul c u.1.1,
          Lp.coeFn_smul c ((graph_memLp_four u.property).toLp _)]
          with x hu hcu h₂ h₄
        exact hcu.trans (h₂.trans (h₄.trans (congrArg (c • ·) hu)).symm) }
    (max 1 sobolevConstant : ℝ≥0) (fun u => by
      change ‖(graph_memLp_four u.property).toLp (fun x => u.1.1 x)‖ ≤ _
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (graph_memLp_four u.property))]
      have h := (ENNReal.toReal_le_toReal
        (graph_memLp_four u.property).eLpNorm_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top)).mpr
          (graphLp_four_bound u.property)
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
      exact h)


private noncomputable def symmetryOperator (N : ℕ) (σ : Point N ≃ₗᵢ[ℝ] Point N) (s : ℝ) :
    SobolevPair N →L[ℝ] Lp ℝ 2 (volume : Measure (Point N)) :=
  (s • (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ σ σ.measurePreserving).toContinuousLinearMap -
    ContinuousLinearMap.id ℝ _).comp (ContinuousLinearMap.fst ℝ _ _)

private theorem mem_symmetryOperator {N : ℕ} {σ : Point N ≃ₗᵢ[ℝ] Point N} {s : ℝ}
    {u : SobolevPair N} :
    u ∈ LinearMap.ker (symmetryOperator N σ s).toLinearMap ↔
      (fun x => s * u.1 (σ x)) =ᵐ[volume] u.1 := by
  change (s • Lp.compMeasurePreserving σ σ.measurePreserving u.1 - u.1 = 0) ↔ _
  rw [sub_eq_zero, Lp.ext_iff]
  have hh : ⇑(s • Lp.compMeasurePreserving σ σ.measurePreserving u.1) =ᵐ[volume]
      (fun x => s * u.1 (σ x)) :=
    (Lp.coeFn_smul s _).trans ((Lp.coeFn_compMeasurePreserving u.1
      σ.measurePreserving).const_smul s)
  exact ⟨hh.symm.trans, hh.trans⟩

private noncomputable def symmetricGraph (N : ℕ) (r : ℕ) : Submodule ℝ (SobolevPair N) :=
  graph N (Metric.ball 0 (r : ℝ)) ⊓
    ⨅ (σ : Point N ≃ₗᵢ[ℝ] Point N) (s : ℝ)
      (_ : s = 1 ∨ s = -1) (_ : σ (axis N) = s • axis N),
      LinearMap.ker (symmetryOperator N σ s).toLinearMap

private theorem mem_symmetricGraph {N r : ℕ} {u : SobolevPair N} :
    u ∈ symmetricGraph N r ↔ u ∈ symmetricBallSpace N r := by
  rw [symmetricGraph, Submodule.mem_inf]
  simp only [Submodule.mem_iInf, mem_symmetryOperator, mem_graph]
  rfl

private theorem isClosed_symmetricGraph (N r : ℕ) :
    IsClosed ((symmetricGraph N r : Submodule ℝ (SobolevPair N)) : Set (SobolevPair N)) := by
  rw [symmetricGraph, Submodule.coe_inf]
  apply IsClosed.inter isClosed_closure
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun σ => isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => (symmetryOperator N σ s).isClosed_ker

private theorem symmetricGraph_mono {N r r' : ℕ} (h : r ≤ r') :
    symmetricGraph N r ≤ symmetricGraph N r' :=
  inf_le_inf_right _ (graph_mono (Metric.ball_subset_ball (by exact_mod_cast h)))

private theorem symmetricGraph_whole {N r : ℕ} (u : SobolevPair N)
    (hu : u ∈ symmetricGraph N r) : u ∈ graph N Set.univ :=
  graph_mono (Set.subset_univ _) hu.1

private noncomputable def quartic (u : SobolevPair 3) : ℝ :=
  ∫ x, (u.1 x) ^ (4 : ℕ) ∂volume

private theorem quartic_eq_lpNorm {Ω : Set (Point 3)} {u : SobolevPair 3}
    (hu : u ∈ graph 3 Ω) :
    quartic u = ‖(graph_memLp_four hu).toLp (fun x => u.1 x)‖ ^ (4 : ℕ) := by
  have h := lpNorm_eq_integral_norm_rpow_toReal (p := 4) (by norm_num) (by simp)
    (Lp.aestronglyMeasurable u.1)
  rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (graph_memLp_four hu))]
  change quartic u = (eLpNorm (⇑u.1) 4 volume).toReal ^ (4 : ℕ)
  rw [toReal_eLpNorm (p := 4) (Lp.aestronglyMeasurable u.1), h]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, Even.pow_abs
    (by decide : Even (4 : ℕ))]
  rw [← Real.rpow_natCast, ← Real.rpow_mul]
  · norm_num [quartic]
  · exact integral_nonneg fun x => by positivity

private theorem energy_four (u : SobolevPair 3) :
    energy 4 u = sobolevInner u u / 2 - quartic u / 4 := by
  simp only [energy, quartic, Real.rpow_ofNat, Even.pow_abs (by decide : Even (4 : ℕ))]

private theorem quartic_nonneg (u : SobolevPair 3) : 0 ≤ quartic u :=
  integral_nonneg fun _ => by positivity

private theorem quartic_smul (a : ℝ) (u : SobolevPair 3) :
    quartic (a • u) = a ^ (4 : ℕ) * quartic u := by
  rw [quartic, quartic, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a u.1] with x hx
  change ((a • u.1) x) ^ (4 : ℕ) = a ^ (4 : ℕ) * (u.1 x) ^ (4 : ℕ)
  rw [hx]
  exact mul_pow _ _ _


private theorem continuous_quartic (Ω : Set (Point 3)) :
    Continuous (fun u : graph 3 Ω => quartic u.1) := by
  convert (toL4 Ω).continuous.norm.pow 4 using 1
  funext u
  exact quartic_eq_lpNorm u.property

private theorem quartic_eq_zero {Ω : Set (Point 3)} {u : SobolevPair 3}
    (hu : u ∈ graph 3 Ω) : quartic u = 0 ↔ u.1 = 0 := by
  rw [quartic_eq_lpNorm hu, pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0), norm_eq_zero]
  constructor <;> intro h <;> apply Lp.ext
  · exact (MemLp.coeFn_toLp (graph_memLp_four hu)).symm.trans
      (h ▸ Lp.coeFn_zero ℝ 4 volume)
    |>.trans (Lp.coeFn_zero ℝ 2 volume).symm
  · exact (MemLp.coeFn_toLp (graph_memLp_four hu)).trans
      ((h ▸ Lp.coeFn_zero ℝ 2 volume).trans (Lp.coeFn_zero ℝ 4 volume).symm)

private noncomputable def q (u : SobolevPair 3) := sobolevInner u u

private theorem q_apply (u : SobolevPair 3) : q u = sobolevInner u u := rfl

private theorem q_eq (u : SobolevPair 3) : q u = ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
  simp [q, sobolevInner, real_inner_self_eq_norm_sq]

private theorem q_nonneg (u : SobolevPair 3) : 0 ≤ q u := by
  rw [q_eq]; positivity

private theorem q_smul (a : ℝ) (u : SobolevPair 3) : q (a • u) = a ^ 2 * q u := by
  simp [q_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_add]

private theorem q_continuous : Continuous q := by
  change Continuous (fun u : SobolevPair 3 => q u)
  simp_rw [q_eq]
  fun_prop

private theorem mp_lower (r : ℕ) (endpoint : SobolevPair 3) (M : ℝ)
    (hM : 0 < M) (hneg : energy 4 endpoint < 0)
    (hE : ∀ u ∈ symmetricBallSpace 3 r, energy 4 u ≥ q u / 2 - M * (q u) ^ 2 / 4)
    (hend : endpoint ∈ symmetricBallSpace 3 r)
    (hne : {c : ℝ | ∃ γ : Set.Icc (0 : ℝ) 1 → SobolevPair 3,
      Continuous γ ∧ (∀ t, γ t ∈ symmetricBallSpace 3 r) ∧
        γ ⟨0, by simp⟩ = 0 ∧ γ ⟨1, by simp⟩ = endpoint ∧
        c = sSup (Set.range fun t => energy 4 (γ t))}.Nonempty)
    (hcont : ∀ (γ : Set.Icc (0 : ℝ) 1 → SobolevPair 3), Continuous γ →
      (∀ t, γ t ∈ symmetricBallSpace 3 r) → Continuous (fun t => energy 4 (γ t))) :
    1 / (4 * M) ≤ mountainPassLevel 4 r endpoint := by
  apply le_csInf hne
  rintro c ⟨γ, hγ, hmem, h0, h1, rfl⟩
  have he0 : 0 < q endpoint := by
    by_contra! h
    have hz : q endpoint = 0 := le_antisymm h (q_nonneg _)
    have hh := hE endpoint hend
    rw [hz] at hh
    norm_num at hh
    linarith
  have he : 1 / M ≤ q endpoint := by
    by_contra! h
    have hc : M * q endpoint < 1 := by
      have hh := (lt_div_iff₀ hM).mp h
      linarith
    have hh := hE endpoint hend
    have hh' : M * q endpoint * q endpoint < 1 * q endpoint :=
      mul_lt_mul_of_pos_right hc he0
    nlinarith
  have hγq : Continuous fun t => q (γ t) := q_continuous.comp hγ
  have hconn : IsPreconnected (range fun t => q (γ t)) := isPreconnected_range hγq
  have hz : 0 ∈ range (fun t => q (γ t)) := ⟨⟨0, by simp⟩, by dsimp only; rw [h0]; simp [q_eq]⟩
  have he' : q endpoint ∈ range (fun t => q (γ t)) :=
    ⟨⟨1, by simp⟩, by dsimp only; rw [h1]⟩
  obtain ⟨t, ht⟩ := hconn.ordConnected.out hz he' ⟨by positivity, he⟩
  calc
    1 / (4 * M) = q (γ t) / 2 - M * q (γ t) ^ 2 / 4 := by dsimp only at ht; rw [ht]; field_simp [hM.ne'] <;> ring
    _ ≤ energy 4 (γ t) := hE _ (hmem t)
    _ ≤ sSup (range fun t => energy 4 (γ t)) :=
      le_csSup (isCompact_range (hcont γ hγ hmem)).bddAbove (mem_range_self t)

private theorem path_energy_trans {a b c : SobolevPair 3} {p₁ : Path a b} {p₂ : Path b c}
    {S : Set (SobolevPair 3)} (hp₁ : ∀ t, p₁ t ∈ S) (hp₂ : ∀ t, p₂ t ∈ S)
    {E : ℝ} (he₁ : ∀ t, energy 4 (p₁ t) ≤ E) (he₂ : ∀ t, energy 4 (p₂ t) ≤ E) :
    (∀ t, (p₁.trans p₂) t ∈ S) ∧ (∀ t, energy 4 ((p₁.trans p₂) t) ≤ E) := by
  constructor
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hp₁ _
    · exact hp₂ _
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact he₁ _
    · exact he₂ _

private theorem ray_energy_eq {M a : ℝ} {u : SobolevPair 3}
    (hM : 0 < M) {P : SobolevPair 3 → ℝ}
    (he : ∀ w, energy 4 w = q w / 2 - P w / 4)
    (hP : ∀ (c : ℝ) w, P (c • w) = c ^ 4 * P w)
    (hu : P u = M * (q u)^2) :
    energy 4 (a • u) = 1 / (4 * M) -
      M / 4 * (a^2 * q u - 1 / M)^2 := by
  rw [he, q_smul, hP, hu]
  field_simp
  <;> ring


private noncomputable def ballValues (r : ℕ) : Set ℝ :=
  {a | ∃ u ∈ symmetricGraph 3 r, q u ≤ 1 ∧ a = quartic u}

private noncomputable def bestBall (r : ℕ) : ℝ := sSup (ballValues r)

private theorem norm_le_sqrt_q (u : SobolevPair 3) : ‖u‖ ≤ Real.sqrt (q u) := by
  rw [Prod.norm_def, max_le_iff, q_eq]
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ‖u.2‖]
  · apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ‖u.1‖]

private theorem q_eq_zero (u : SobolevPair 3) : q u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hh := norm_le_sqrt_q u
    rw [h, Real.sqrt_zero] at hh
    exact norm_le_zero_iff.mp hh
  · rintro rfl
    simp [q_eq]

private noncomputable def universalBound : ℝ := ‖toL4 univ‖ ^ (4 : ℕ)

private theorem quartic_le_bound {u : SobolevPair 3} (hu : u ∈ graph 3 univ) (hq : q u ≤ 1) :
    quartic u ≤ universalBound := by
  have hn : ‖u‖ ≤ 1 := (norm_le_sqrt_q u).trans (by simpa using Real.sqrt_le_sqrt hq)
  have hb : ‖toL4 univ ⟨u, hu⟩‖ ≤ ‖toL4 univ‖ := by
    exact ((toL4 univ).le_opNorm ⟨u, hu⟩).trans
      (mul_le_of_le_one_right (norm_nonneg _) hn)
  rw [quartic_eq_lpNorm hu]
  exact pow_le_pow_left₀ (norm_nonneg _) hb _

private theorem ballValues_nonempty (r : ℕ) : (ballValues r).Nonempty :=
  ⟨quartic 0, 0, (symmetricGraph 3 r).zero_mem, by simp [q_eq], rfl⟩

private theorem ballValues_bddAbove (r : ℕ) : BddAbove (ballValues r) := by
  refine ⟨universalBound, ?_⟩
  rintro _ ⟨u, hu, hq, rfl⟩
  exact quartic_le_bound (symmetricGraph_whole u hu) hq

private theorem bestBall_mono : Monotone bestBall := by
  intro r R hr
  exact csSup_le_csSup (ballValues_bddAbove R) (ballValues_nonempty r) (by
    rintro t ⟨u, hu, hq, rfl⟩
    exact ⟨u, symmetricGraph_mono hr hu, hq, rfl⟩)

private theorem bestBall_nonneg (r : ℕ) : 0 ≤ bestBall r :=
  (quartic_nonneg 0).trans (le_csSup (ballValues_bddAbove r)
    ⟨0, (symmetricGraph 3 r).zero_mem, by simp [q_eq], rfl⟩)

private theorem quartic_le_bestBall {r : ℕ} {u : SobolevPair 3}
    (hu : u ∈ symmetricGraph 3 r) : quartic u ≤ bestBall r * q u ^ 2 := by
  by_cases hz : q u = 0
  · obtain rfl := (q_eq_zero u).mp hz
    simp [quartic, q_eq]
  · have hq : 0 < q u := lt_of_le_of_ne (q_nonneg _) (Ne.symm hz)
    let c := (Real.sqrt (q u))⁻¹
    have hc : c ^ 2 * q u = 1 := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
    have hp : quartic (c • u) ≤ bestBall r := le_csSup (ballValues_bddAbove r)
      ⟨c • u, (symmetricGraph 3 r).smul_mem c hu, by rw [q_smul, hc], rfl⟩
    calc
      quartic u = quartic (c • u) * q u ^ 2 := by
        rw [quartic_smul]
        calc
          quartic u = (c ^ 2 * q u)^2 * quartic u := by rw [hc, one_pow, one_mul]
          _ = _ := by ring
      _ ≤ bestBall r * q u ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)

private theorem bestBall_pos {r : ℕ} {endpoint : SobolevPair 3}
    (he : endpoint ∈ symmetricGraph 3 r) (hn : energy 4 endpoint < 0) : 0 < bestBall r := by
  by_contra! h
  have hh := quartic_le_bestBall he
  rw [energy_four] at hn
  have hq := q_nonneg endpoint
  have hm := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (q endpoint))
  change 0 ≤ sobolevInner endpoint endpoint at hq
  linarith

private noncomputable def bestLimit : ℝ := ⨆ n : ℕ, bestBall (n + 1)

private theorem bestBall_bddAbove : BddAbove (range fun n : ℕ => bestBall (n + 1)) := by
  refine ⟨universalBound, ?_⟩
  rintro _ ⟨n, rfl⟩
  apply csSup_le (ballValues_nonempty _)
  ·
    rintro _ ⟨u, hu, hq, rfl⟩
    exact quartic_le_bound (symmetricGraph_whole u hu) hq

private theorem bestBall_le_bestLimit (r : ℕ) : bestBall r ≤ bestLimit :=
  (bestBall_mono (Nat.le_succ r)).trans (le_ciSup bestBall_bddAbove r)

private theorem bestBall_tendsto : Tendsto (fun n : ℕ => bestBall (n + 1)) atTop (𝓝 bestLimit) :=
  tendsto_atTop_ciSup (bestBall_mono.comp (fun _ _ h => Nat.succ_le_succ h)) bestBall_bddAbove

private def Axial (u : SobolevPair 3) : Prop :=
  ∀ τ : Point 3 ≃ₗᵢ[ℝ] Point 3, τ (axis 3) = axis 3 →
    (fun x => u.1 (τ x)) =ᵐ[volume] u.1

private theorem norm_axis : ‖axis 3‖ = 1 := by
  have h : axis 3 = PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> norm_num [axis, PiLp.single_apply, EuclideanSpace] <;> decide
  rw [h, PiLp.norm_single, norm_one]

private noncomputable def height (x : Point 3) : ℝ := inner ℝ (axis 3) x

private theorem height_axis : height (axis 3) = 1 := by
  rw [height, real_inner_self_eq_norm_sq, norm_axis, one_pow]

private theorem abs_height_le (x : Point 3) : |height x| ≤ ‖x‖ := by
  simpa [height, norm_axis] using abs_real_inner_le_norm (axis 3) x

private theorem height_map (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hτ : τ (axis 3) = s • axis 3) (x : Point 3) :
    height (τ x) = s * height x := by
  have h := τ.inner_map_map (axis 3) x
  rcases hs with rfl | rfl
  · simpa [height, hτ] using h
  · simp [hτ] at h
    change inner ℝ (axis 3) (τ x) = -1 * inner ℝ (axis 3) x
    linarith

private noncomputable def flip : Point 3 ≃ₗᵢ[ℝ] Point 3 :=
  ((ℝ ∙ axis 3)ᗮ).reflection

private theorem flip_apply (x : Point 3) : flip x = x - (2 * height x) • axis 3 := by
  rw [flip, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    norm_axis, neg_sub]
  change x - (2 : ℕ) • (inner ℝ (axis 3) x / ((1 : ℝ)^2)) • axis 3 = _
  rw [one_pow, div_one, two_nsmul, ← add_smul]
  congr 2
  unfold height
  ring

private theorem flip_axis : flip (axis 3) = (-1 : ℝ) • axis 3 := by
  rw [flip_apply, height_axis, mul_one]
  module

private theorem flip_comm (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hτ : τ (axis 3) = s • axis 3) (x : Point 3) :
    flip (τ x) = τ (flip x) := by
  rw [flip_apply, flip_apply, map_sub, map_smul, height_map τ hs hτ, hτ, smul_smul]
  congr 2
  ring

private theorem mp_affine (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) (a : Point 3) :
    MeasurePreserving (fun x => τ x + a) volume volume :=
  (measurePreserving_add_right volume a).comp τ.measurePreserving

private noncomputable def pull (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) (a : Point 3)
    (u : SobolevPair 3) : SobolevPair 3 :=
  (Lp.compMeasurePreserving _ (mp_affine τ a) u.1,
    τ.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp
      (Lp.compMeasurePreserving _ (mp_affine τ a) u.2))

private theorem pull_first (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) (a : Point 3) (u : SobolevPair 3) :
    (pull τ a u).1 =ᵐ[volume] (fun x => u.1 (τ x + a)) :=
  Lp.coeFn_compMeasurePreserving _ (mp_affine τ a)

private theorem pull_second (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) (a : Point 3) (u : SobolevPair 3) :
    (pull τ a u).2 =ᵐ[volume] (fun x => τ.symm (u.2 (τ x + a))) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp τ.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (Lp.compMeasurePreserving _ (mp_affine τ a) u.2),
    Lp.coeFn_compMeasurePreserving u.2 (mp_affine τ a)] with x hx hy
  exact hx.trans (congrArg τ.symm hy)

private theorem continuous_pull (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) (a : Point 3) :
    Continuous (pull τ a) := by
  have hf := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ (mp_affine τ a)).continuous
  have hg := (Lp.compMeasurePreservingₗᵢ (E := Point 3) (p := 2) ℝ _ (mp_affine τ a)).continuous
  have hh := (τ.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (volume : Measure (Point 3))).continuous
  exact (hf.comp continuous_fst).prodMk (hh.comp (hg.comp continuous_snd))

private theorem gradient_affine (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) (a : Point 3)
    {f : Point 3 → ℝ} (hf : Differentiable ℝ f) (x : Point 3) :
    gradient (fun y => f (τ y + a)) x = τ.symm (gradient f (τ x + a)) := by
  apply ext_inner_right (𝕜 := ℝ)
  intro y
  rw [inner_gradient_left]
  have h := τ.inner_map_map (τ.symm (gradient f (τ x + a))) y
  rw [τ.apply_symm_apply, inner_gradient_left] at h
  rw [← h]
  have h₁ : HasFDerivAt (fun z : Point 3 => τ z + a)
      τ.toContinuousLinearEquiv.toContinuousLinearMap x :=
    τ.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const a
  exact congrArg (fun L : Point 3 →L[ℝ] ℝ => L y)
    ((hf (τ x + a)).hasFDerivAt.comp x h₁).fderiv

private theorem pull_graph_ball (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) (a : Point 3)
    {R S : ℝ} (hRS : R + ‖a‖ ≤ S) {u : SobolevPair 3}
    (hu : u ∈ graph 3 (Metric.ball 0 R)) : pull τ a u ∈ graph 3 (Metric.ball 0 S) := by
  apply map_mem_closure (continuous_pull τ a) hu
  rintro v ⟨f, hf, hc, hfs, h₁, h₂⟩
  let g : Point 3 → ℝ := fun x => f (τ x + a)
  have hcτ : Continuous (fun x => τ x + a) := τ.continuous.add continuous_const
  have hg : ContDiff ℝ ∞ g := hf.comp
    (τ.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const)
  have hts : tsupport g ⊆ (fun x => τ x + a) ⁻¹' tsupport f := by
    apply closure_minimal _ (isClosed_closure.preimage hcτ)
    intro x hx
    exact subset_closure hx
  have hrs : tsupport g ⊆ Metric.ball 0 S := by
    intro x hx
    have hh : ‖τ x + a‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hfs (hts hx)
    rw [Metric.mem_ball, dist_zero_right, ← τ.norm_map x]
    calc
      ‖τ x‖ = ‖τ x + a - a‖ := by simp
      _ ≤ ‖τ x + a‖ + ‖a‖ := norm_sub_le _ _
      _ < S := (add_lt_add_left hh ‖a‖).trans_le hRS
  have hgc : HasCompactSupport g :=
    (isCompact_closedBall 0 S).of_isClosed_subset isClosed_closure
      (hrs.trans Metric.ball_subset_closedBall)
  refine ⟨g, hg, hgc, hrs, (pull_first τ a v).trans ?_, (pull_second τ a v).trans ?_⟩
  · exact (mp_affine τ a).quasiMeasurePreserving.ae h₁
  · filter_upwards [(mp_affine τ a).quasiMeasurePreserving.ae h₂] with x h
    change τ.symm (v.2 (τ x + a)) = gradient g x
    rw [gradient_affine τ a (hf.differentiable (by simp)) x, h]

private theorem q_pull (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) (a : Point 3) (u : SobolevPair 3) :
    q (pull τ a u) = q u := by
  rw [q_eq, q_eq]
  have h₁ : ‖(pull τ a u).1‖ = ‖u.1‖ := Lp.norm_compMeasurePreserving _ (mp_affine τ a)
  have h₂ : ‖(pull τ a u).2‖ = ‖u.2‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    calc
      _ = eLpNorm (fun x => u.2 (τ x + a)) 2 volume := by
        apply eLpNorm_congr_norm_ae
        filter_upwards [pull_second τ a u] with x hx
        rw [hx, τ.symm.norm_map]
      _ = _ := eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u.2) (mp_affine τ a)
  rw [h₁, h₂]

private theorem quartic_pull (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) (a : Point 3) (u : SobolevPair 3) :
    quartic (pull τ a u) = quartic u := by
  have he : Isometry (fun x : Point 3 => τ x + a) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_add_right, τ.isometry.dist_eq]
  rw [quartic, quartic]
  calc
    _ = ∫ x, (u.1 (τ x + a)) ^ 4 ∂volume :=
      integral_congr_ae ((pull_first τ a u).fun_comp (fun y : ℝ => y ^ (4 : ℕ)))
    _ = _ := (mp_affine τ a).integral_comp he.isClosedEmbedding.measurableEmbedding (fun x : Point 3 => (u.1 x)^4)

private theorem smoothPair_exists {Ω : Set (Point 3)} (f : Point 3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hΩ : tsupport f ⊆ Ω) :
    ∃ u ∈ smoothPairs 3 Ω, u.1 =ᵐ[volume] f ∧ u.2 =ᵐ[volume] gradient f := by
  have hgc : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (Point 3)).symm.continuous.comp
      (hf.continuous_fderiv (by simp))
  have hgs : HasCompactSupport (gradient f) := by
    apply (hc.of_isClosed_subset isClosed_closure)
    apply Subset.trans _ (tsupport_fderiv_subset (𝕜 := ℝ))
    apply closure_mono
    intro x hx
    contrapose! hx
    simpa [Function.mem_support, gradient] using congrArg
      (InnerProductSpace.toDual ℝ (Point 3)).symm (Function.notMem_support.mp hx)
  have h₁ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have h₂ : MemLp (gradient f) 2 volume := hgc.memLp_of_hasCompactSupport hgs
  refine ⟨(h₁.toLp f, h₂.toLp (gradient f)), ?_, h₁.coeFn_toLp, h₂.coeFn_toLp⟩
  exact ⟨f, hf, hc, hΩ, h₁.coeFn_toLp, h₂.coeFn_toLp⟩

private theorem smooth_odd_bump :
    ∃ u ∈ symmetricGraph 3 1, u.1 ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : Point 3 → ℝ := fun x => b (‖x‖ ^ 2) * height x
  have hheight : ContDiff ℝ ∞ height :=
    (innerSL ℝ (axis 3)).contDiff
  have hf : ContDiff ℝ ∞ f := (b.contDiff.comp (contDiff_norm_sq ℝ)).mul hheight
  have hs : tsupport f ⊆ Metric.closedBall 0 ((3 : ℝ) / 4) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra! hn
    have hn' : (3 : ℝ) / 4 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hn
    have hb : b (‖x‖ ^ 2) = 0 := by
      apply Function.notMem_support.mp
      rw [b.support_eq]
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]
      change ¬ ‖x‖ ^ 2 < 1 / 2
      nlinarith
    exact hx (by simp [f, hb])
  have hc : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hs
  obtain ⟨u, hu, huf, -⟩ := smoothPair_exists f hf hc
    (hs.trans (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) / 4 < 1)))
  refine ⟨u, mem_symmetricGraph.mpr ⟨?_, ?_⟩, ?_⟩
  · apply mem_graph.mp
    norm_num
    exact (show u ∈ graph 3 (Metric.ball 0 (1 : ℝ)) from subset_closure hu)
  · intro τ s hsign hτ
    filter_upwards [huf, τ.measurePreserving.quasiMeasurePreserving.ae huf] with x hx hy
    have hfy : u.1 (τ x) = f (τ x) := hy
    rcases hsign with rfl | rfl <;>
      simp [hx, hfy, f, τ.norm_map, height_map τ (by simp) hτ]
  · intro hz
    have hf0 : f =ᵐ[volume] (fun _ => (0 : ℝ)) := huf.symm.trans (by rw [hz]; exact Lp.coeFn_zero ..)
    have he := (Continuous.ae_eq_iff_eq volume hf.continuous continuous_const).mp hf0
    have h := congrFun he ((1 / 4 : ℝ) • axis 3)
    have hb : b (‖(1 / 4 : ℝ) • axis 3‖ ^ 2) = 1 := by
      apply b.one_of_mem_closedBall
      norm_num [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_axis]
    change b (‖(1 / 4 : ℝ) • axis 3‖ ^ 2) * height ((1 / 4 : ℝ) • axis 3) = 0 at h
    rw [hb] at h
    norm_num [height, inner_smul_right, real_inner_self_eq_norm_sq, norm_axis] at h

private theorem exists_endpoint :
    ∃ endpoint ∈ symmetricGraph 3 1, energy 4 endpoint < 0 := by
  obtain ⟨u, hu, hne⟩ := smooth_odd_bump
  have hp : 0 < quartic u := lt_of_le_of_ne (quartic_nonneg u)
    (Ne.symm (fun h => hne ((quartic_eq_zero (symmetricGraph_whole _ hu)).mp h)))
  let c := Real.sqrt ((2 * q u + 1) / quartic u)
  have hc : c ^ 2 = (2 * q u + 1) / quartic u :=
    Real.sq_sqrt (div_nonneg (by linarith [q_nonneg u]) hp.le)
  have hc' : 0 < c ^ 2 := by
    rw [hc]
    positivity [q_nonneg u]
  have hcp : c ^ 2 * quartic u = 2 * q u + 1 := by
    rw [hc, div_mul_cancel₀ _ hp.ne']
  refine ⟨c • u, (symmetricGraph 3 1).smul_mem c hu, ?_⟩
  rw [energy_four, ← q, q_smul, quartic_smul]
  have h₄ : c ^ 4 * quartic u = c ^ 2 * (2 * q u + 1) := by
    rw [← hcp]; ring
  rw [h₄]
  nlinarith

private theorem closed_image_of_hilbert {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : H →L[ℝ] Y) {C : Set H} (hc : IsClosed C)
    (hb : Bornology.IsBounded C) (hv : Convex ℝ C) : IsClosed (T '' C) := by
  let S := toWeakSpace ℝ H '' C
  have hw : closure S = S := by
    rw [← hv.toWeakSpace_closure ℝ, hc.closure_eq]
  have hsur : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ H) := by
    intro l
    let l' : StrongDual ℝ (StrongDual ℝ H) := l
    let J := (InnerProductSpace.toDual ℝ H : H ≃ₗᵢ[ℝ] StrongDual ℝ H).toContinuousLinearEquiv
    let x := (InnerProductSpace.toDual ℝ H).symm (l'.comp J.toContinuousLinearMap)
    refine ⟨toWeakSpace ℝ H x, ?_⟩
    apply (WeakDual.toStrongDual_inj _ _).mp
    apply ContinuousLinearMap.ext
    intro k
    obtain ⟨y, rfl⟩ := J.surjective k
    change inner ℝ y x = l' (J y)
    rw [real_inner_comm]
    exact congrArg (fun f : StrongDual ℝ H => f y)
      ((InnerProductSpace.toDual ℝ H).apply_symm_apply (l'.comp J.toContinuousLinearMap))
  have hK : IsCompact S := by
    rw [← hw]
    apply NormedSpace.isCompact_closure_of_isBounded
    · simpa [S, Set.preimage_image_eq _ (toWeakSpace ℝ H).injective] using hb
    · rw [hsur.range_eq]
      exact subset_univ _
  have him : IsCompact (toWeakSpace ℝ Y '' (T '' C)) := by
    rw [Set.image_image]
    convert hK.image ((WeakSpace.map T).continuous) using 1
    dsimp only [S]
    rw [Set.image_image]
    rfl
  have hp : (toWeakSpaceCLM ℝ Y) ⁻¹' (toWeakSpace ℝ Y '' (T '' C)) = T '' C :=
    Set.preimage_image_eq _ (toWeakSpace ℝ Y).injective
  rw [← hp]
  exact him.isClosed.preimage (toWeakSpaceCLM ℝ Y).continuous

private theorem first_sublevel_closed {K : Submodule ℝ (SobolevPair 3)}
    (hK : IsClosed (K : Set (SobolevPair 3))) (A : ℝ) (hA : 0 ≤ A) :
    IsClosed (Prod.fst '' {v ∈ K | q v ≤ A}) := by
  let H := WithLp 2 (SobolevPair 3)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp ℝ 2 (volume : Measure (Point 3))) (Lp (Point 3) 2 (volume : Measure (Point 3)))
  let C : Set H := e ⁻¹' (K : Set (SobolevPair 3)) ∩ Metric.closedBall 0 (Real.sqrt A)
  have hC : WithLp.fstL 2 ℝ _ _ '' C = Prod.fst '' {v ∈ K | q v ≤ A} := by
    have he (x : H) : ‖x‖ ≤ Real.sqrt A ↔ q (e x) ≤ A := by
      rw [← Real.sqrt_le_sqrt_iff hA, q_eq]
      change ‖x‖ ≤ Real.sqrt A ↔ Real.sqrt (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) ≤ Real.sqrt A
      rw [WithLp.prod_norm_eq_of_L2]
    ext f
    constructor
    · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
      exact ⟨e v, ⟨hv₁, (he v).mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hv₂)⟩, rfl⟩
    · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
      refine ⟨e.symm v, ⟨?_, ?_⟩, ?_⟩
      · simpa using hv₁
      · rw [Metric.mem_closedBall, dist_zero_right, he, e.apply_symm_apply]
        exact hv₂
      · rfl
  rw [← hC]
  apply closed_image_of_hilbert
  · exact (hK.preimage e.continuous).inter Metric.isClosed_closedBall
  · exact Metric.isBounded_closedBall.subset inter_subset_right
  · exact (K.convex.linear_preimage e.toLinearEquiv.toLinearMap).inter (convex_closedBall _ _)

private theorem first_sublevel_limit {K : Submodule ℝ (SobolevPair 3)}
    (hK : IsClosed (K : Set (SobolevPair 3))) (v : ℕ → SobolevPair 3)
    (hv : ∀ n, v n ∈ K) {A : ℝ} (hA : 0 < A) {B : ℕ → ℝ}
    (hB : Tendsto B atTop (𝓝 A)) (hb : ∀ n, q (v n) ≤ B n)
    {f : Lp ℝ 2 (volume : Measure (Point 3))}
    (hf : Tendsto (fun n => (v n).1) atTop (𝓝 f)) :
    ∃ w ∈ K, q w ≤ A ∧ w.1 = f := by
  let t (n : ℕ) : ℝ := Real.sqrt (A / max A (B n))
  have ht : Tendsto t atTop (𝓝 1) := by
    have he : A / max A A = 1 := by simp [hA.ne']
    have h := (tendsto_const_nhds (x := A)).div
      ((tendsto_const_nhds (x := A)).max hB) (by simpa using hA.ne')
    have H := h.sqrt
    rw [he, Real.sqrt_one] at H
    exact H
  have hq' (n : ℕ) : q (t n • v n) ≤ A := by
    have hD : 0 < max A (B n) := hA.trans_le (le_max_left _ _)
    rw [q_smul, show t n = Real.sqrt (A / max A (B n)) by rfl,
      Real.sq_sqrt (div_nonneg hA.le hD.le)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left ((hb n).trans (le_max_right _ _)) hA.le
  have hlim : Tendsto (fun n => (t n • v n).1) atTop (𝓝 f) := by
    change Tendsto (fun n => t n • (v n).1) atTop (𝓝 f)
    simpa only [one_smul] using ht.smul hf
  obtain ⟨w, ⟨hw, hq''⟩, heq⟩ := (first_sublevel_closed hK A hA.le).mem_of_tendsto hlim
    (Eventually.of_forall fun n => ⟨t n • v n, ⟨K.smul_mem _ (hv n), hq' n⟩, rfl⟩)
  exact ⟨w, hw, hq'', heq⟩

private theorem ball_quartic_attains_of_compact (r : ℕ) (hpos : 0 < bestBall r)
    (hcompact : IsCompact (Prod.fst '' {v ∈ symmetricGraph 3 r | q v ≤ 1})) :
    ∃ w ∈ symmetricGraph 3 r, q w = 1 ∧ quartic w = bestBall r := by
  obtain ⟨a, -, ha, haseq⟩ :=
    exists_seq_tendsto_sSup (ballValues_nonempty r) (ballValues_bddAbove r)
  choose v hv hq hP using haseq
  obtain ⟨f, hf, σ, hσ, hlim⟩ := hcompact.isSeqCompact
    (x := fun n => (v n).1) (fun n => ⟨v n, ⟨hv n, hq n⟩, rfl⟩)
  obtain ⟨w, ⟨hw, hwq⟩, hwf⟩ := hf
  have hstrong : Tendsto (fun n => (v (σ n)).1) atTop (𝓝 w.1) := hwf ▸ hlim
  let U := fun n => v (σ n) - w
  have hU (n : ℕ) : U n ∈ graph 3 univ :=
    (graph 3 univ).sub_mem (symmetricGraph_whole _ (hv (σ n))) (symmetricGraph_whole _ hw)
  have htwo : Tendsto (fun n => eLpNorm (U n).1 2 volume) atTop (𝓝 0) := by
    have hh := (hstrong.sub_const w.1).enorm
    rw [sub_self, enorm_zero] at hh
    change Tendsto (fun n => eLpNorm ((v (σ n)).1 - w.1) 2 volume) atTop (𝓝 0)
    simpa only [Lp.enorm_def] using hh
  have hsix (n : ℕ) : eLpNorm (U n).1 6 volume ≤ (sobolevConstant : ℝ≥0∞) * 2 := by
    apply (sobolev6 (hU n)).trans
    gcongr
    rw [← ofReal_norm]
    have hvn : ‖v (σ n)‖ ≤ 1 :=
      (norm_le_sqrt_q _).trans (by simpa using Real.sqrt_le_sqrt (hq (σ n)))
    have hwn : ‖w‖ ≤ 1 :=
      (norm_le_sqrt_q _).trans (by simpa using Real.sqrt_le_sqrt hwq)
    have h := (norm_snd_le (U n)).trans
      ((norm_sub_le _ _).trans (add_le_add hvn hwn))
    exact_mod_cast ENNReal.ofReal_le_ofReal (show ‖(U n).2‖ ≤ 2 by simpa [one_add_one_eq_two] using h)
  have hfour : Tendsto (fun n => eLpNorm (U n).1 4 volume) atTop (𝓝 0) := by
    let C : ℝ≥0∞ := ((sobolevConstant : ℝ≥0∞) * 2) ^ (3 : ℝ)
    have hC : C ≠ (∞ : ℝ≥0∞) := by unfold C; finiteness
    have hconv : Tendsto (fun n => eLpNorm (U n).1 2 volume * C) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const htwo (Or.inr hC)
    have hb (n : ℕ) : eLpNorm (U n).1 4 volume ≤
        (eLpNorm (U n).1 2 volume * C) ^ (1 / 4 : ℝ) := by
      have h := (interpolation4 (Lp.aestronglyMeasurable (U n).1)).trans
        (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hsix n) (by norm_num)))
      have h' := ENNReal.rpow_le_rpow h (by norm_num : 0 ≤ (1 / 4 : ℝ))
      rwa [← ENNReal.rpow_mul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, ENNReal.rpow_one] at h'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hconv.ennrpow_const (1 / 4 : ℝ)) (fun _ => zero_le) hb
  let V := fun n => toL4 univ ⟨v (σ n), symmetricGraph_whole _ (hv (σ n))⟩
  let W := toL4 univ ⟨w, symmetricGraph_whole _ hw⟩
  have hdiff (n : ℕ) : ‖V n - W‖ₑ = eLpNorm (U n).1 4 volume := by
    rw [← (toL4 univ).map_sub]
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp (graph_memLp_four (hU n)))
  have hVW : Tendsto V atTop (𝓝 W) := by
    rw [tendsto_iff_edist_tendsto_0]
    convert hfour using 1
    funext n
    exact (edist_eq_enorm_sub _ _).trans (hdiff n)
  have hPlim : Tendsto (fun n => quartic (v (σ n))) atTop (𝓝 (quartic w)) := by
    have hV (n : ℕ) : quartic (v (σ n)) = ‖V n‖ ^ (4 : ℕ) :=
      quartic_eq_lpNorm (symmetricGraph_whole _ (hv (σ n)))
    have hW : quartic w = ‖W‖ ^ (4 : ℕ) :=
      quartic_eq_lpNorm (symmetricGraph_whole _ hw)
    simpa only [hV, hW] using hVW.norm.pow 4
  have hP' : Tendsto (fun n => quartic (v (σ n))) atTop (𝓝 (bestBall r)) := by
    simpa only [Function.comp_def, hP, bestBall] using ha.comp hσ.tendsto_atTop
  have hpw := tendsto_nhds_unique hPlim hP'
  refine ⟨w, hw, le_antisymm hwq ?_, hpw⟩
  have hh := quartic_le_bestBall hw
  rw [hpw, ← div_le_iff₀' hpos, div_self hpos.ne'] at hh
  nlinarith [q_nonneg w]

section

open scoped FourierTransform SchwartzMap BoundedContinuousFunction

private theorem L2_integral_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Lp E 2 (volume : Measure (Point 3))) :
    (∫ x, ‖u x‖ ^ 2 ∂volume) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private noncomputable def complexSchwartz (f : Point 3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : 𝓢(Point 3, ℂ) :=
  (hc.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf)

private theorem complexSchwartz_apply (f : Point 3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Point 3) :
    complexSchwartz f hf hc x = (f x : ℂ) := rfl

private theorem integrable_sq_schwartz (F : 𝓢(Point 3, ℂ)) :
    Integrable (fun x => ‖F x‖ ^ 2) volume := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    (F.memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)

private theorem fourier_directional (F : 𝓢(Point 3, ℂ)) (e x : Point 3) :
    𝓕 (SchwartzMap.evalCLM ℝ (Point 3) ℂ e (SchwartzMap.fderivCLM ℝ (Point 3) ℂ F)) x =
      (2 * Real.pi * Complex.I : ℂ) • (inner ℝ x e) • 𝓕 F x := by
  rw [SchwartzMap.fourier_evalCLM_eq, SchwartzMap.fourier_fderivCLM_eq]
  simp [SchwartzMap.evalCLM_apply_apply]
  exact Or.inl (innerSL_apply_apply ℝ x e)

private theorem fourier_tail_bound {f : Point 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {g : Lp (Point 3) 2 (volume : Measure (Point 3))}
    (hg : g =ᵐ[volume] gradient f) {R : ℝ} (hR : 0 < R) :
    (∫ x in (Metric.closedBall (0 : Point 3) R)ᶜ,
      ‖𝓕 (complexSchwartz f hf hc) x‖ ^ 2 ∂volume) ≤
      3 * ‖g‖ ^ 2 / R ^ 2 := by
  classical
  let F := complexSchwartz f hf hc
  let e : OrthonormalBasis (Fin 3) ℝ (Point 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  let D (i : Fin 3) := SchwartzMap.evalCLM ℝ (Point 3) ℂ (e i)
    (SchwartzMap.fderivCLM ℝ (Point 3) ℂ F)
  have hD (i : Fin 3) (x : Point 3) : ‖D i x‖ ≤ ‖gradient f x‖ := by
    have h : fderiv ℝ (fun x => (f x : ℂ)) x =
        Complex.ofRealCLM.comp (fderiv ℝ f x) :=
      (Complex.ofRealCLM.hasFDerivAt.comp x
        (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    simp only [D, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]
    change ‖fderiv ℝ (fun x => (f x : ℂ)) x (e i)‖ ≤ _
    rw [h, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      ← inner_gradient_left]
    simpa [e.orthonormal.norm_eq_one] using norm_inner_le_norm (𝕜 := ℝ) (gradient f x) (e i)
  have hP (i : Fin 3) : (∫ x, ‖𝓕 (D i) x‖ ^ 2 ∂volume) ≤ ‖g‖ ^ 2 := by
    rw [SchwartzMap.integral_norm_sq_fourier, ← L2_integral_sq g]
    have hgi : Integrable (fun x => ‖g x‖ ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        (Lp.memLp g).integrable_norm_rpow (by norm_num) (by norm_num)
    refine integral_mono_ae (integrable_sq_schwartz (D i)) hgi ?_
    filter_upwards [hg] with x hx
    rw [hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (hD i x) _
  have hsum (x : Point 3) :
      (∑ i : Fin 3, ‖𝓕 (D i) x‖ ^ 2) =
        (2 * Real.pi) ^ 2 * ‖x‖ ^ 2 * ‖𝓕 F x‖ ^ 2 := by
    simp only [D, fourier_directional, norm_smul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_two,
      mul_pow]
    calc
      _ = ((2 * Real.pi) ^ 2 * ‖𝓕 F x‖ ^ 2) *
          ∑ i : Fin 3, ‖inner ℝ x (e i)‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [e.sum_sq_norm_inner_left]; ring
  let s := (Metric.closedBall (0 : Point 3) R)ᶜ
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet.compl
  have hsumI : Integrable (fun x => ∑ i : Fin 3, ‖𝓕 (D i) x‖ ^ 2) volume :=
    integrable_finset_sum _ fun i _ => integrable_sq_schwartz _
  have htail :
      (∫ x in s, R ^ 2 * ‖𝓕 F x‖ ^ 2 ∂volume) ≤
        ∫ x in s, ∑ i : Fin 3, ‖𝓕 (D i) x‖ ^ 2 ∂volume := by
    refine integral_mono_ae ((integrable_sq_schwartz _).const_mul _).integrableOn
      hsumI.integrableOn ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    have hx' : R ≤ ‖x‖ := by
      have : ¬ dist x 0 ≤ R := hx
      simpa using (lt_of_not_ge this).le
    have hπ : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [hsum]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      R ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR.le hx' _
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hπ
  rw [integral_const_mul] at htail
  change (∫ x in s, ‖𝓕 F x‖ ^ 2 ∂volume) ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos hR)).2
  rw [mul_comm]
  refine htail.trans ((integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _) hsumI).trans ?_)
  rw [integral_finset_sum _ fun i _ => integrable_sq_schwartz (𝓕 (D i))]
  calc
    ∑ i : Fin 3, ∫ x, ‖𝓕 (D i) x‖ ^ 2 ∂volume ≤ ∑ _i : Fin 3, ‖g‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hP i
    _ = _ := by simp


private noncomputable def fourierL1Bound (r : ℕ) : ℝ :=
  (2 * ((volume : Measure (Point 3)) (Metric.ball 0 (r : ℝ))) ^ (1 / 2 : ℝ) :
    ℝ≥0∞).toReal

private theorem schwartzL1_le {r : ℕ} {f : Point 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.ball 0 (r : ℝ))
    {u : Lp ℝ 2 (volume : Measure (Point 3))}
    (hu : u =ᵐ[volume] f) (hb : ‖u‖ ≤ 2) :
    ‖(complexSchwartz f hf hc).toLp 1 volume‖ ≤ fourierL1Bound r := by
  let F := complexSchwartz f hf hc
  let s := Metric.ball (0 : Point 3) (r : ℝ)
  have hFs : Function.support F ⊆ s := by
    intro x hx
    apply hs
    apply subset_tsupport
    exact fun h => hx (by rw [complexSchwartz_apply, h, Complex.ofReal_zero])
  have h2 : eLpNorm F 2 volume ≤ 2 := by
    have hEq : eLpNorm F 2 volume = ‖u‖ₑ := by
      rw [Lp.enorm_def]
      apply eLpNorm_congr_norm_ae
      filter_upwards [hu] with x hx
      change ‖F x‖ = ‖u x‖
      rw [complexSchwartz_apply, Complex.norm_real, hx]
    rw [hEq, ← ofReal_norm]
    exact_mod_cast ENNReal.ofReal_le_ofReal hb
  have hvol : (volume : Measure (Point 3)) s < (∞ : ℝ≥0∞) := measure_ball_lt_top
  change ‖F.toLp 1 volume‖ ≤ _
  rw [SchwartzMap.norm_toLp, fourierL1Bound]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hvol.ne).ne)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict s)
    (p := 1) (q := 2) (by norm_num) F.continuous.aestronglyMeasurable
  rw [eLpNorm_restrict_eq_of_support_subset hFs,
    eLpNorm_restrict_eq_of_support_subset hFs, Measure.restrict_apply_univ] at h
  norm_num at h
  exact h.trans (mul_le_mul' h2 le_rfl)

private theorem fourier_lipschitz_bound {r : ℕ} {f : Point 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.ball 0 (r : ℝ)) {A : ℝ} (hA : 0 ≤ A)
    (hL1 : ‖(complexSchwartz f hf hc).toLp 1 volume‖ ≤ A) :
    ∀ x y, dist (𝓕 (complexSchwartz f hf hc) x) (𝓕 (complexSchwartz f hf hc) y) ≤
      (2 * Real.pi * (r : ℝ) * A) * dist x y := by
  let F := complexSchwartz f hf hc
  let C : ℝ≥0 := ⟨2 * Real.pi * (r : ℝ) * A, by positivity⟩
  have hi : Integrable (fun x => ‖x‖ * ‖F x‖) volume := by
    simpa using F.integrable_pow_mul volume 1
  have hLip : LipschitzWith C (𝓕 (F : Point 3 → ℂ)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (Real.differentiable_fourier F.integrable hi)
    intro y
    change ‖fderiv ℝ (𝓕 (F : Point 3 → ℂ)) y‖ ≤ 2 * Real.pi * (r : ℝ) * A
    rw [Real.fderiv_fourier F.integrable hi]
    refine (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ (Point 3)) (VectorFourier.fourierSMulRight (innerSL ℝ) F) y).trans ?_
    have hn (x : Point 3) :
        ‖VectorFourier.fourierSMulRight (innerSL ℝ) F x‖ = 2 * Real.pi * ‖x‖ * ‖F x‖ :=
      (VectorFourier.norm_fourierSMulRight (innerSL ℝ) F x).trans
        (congrArg (fun t : ℝ => 2 * Real.pi * t * ‖F x‖) (innerSL_apply_norm ℝ x))
    simp_rw [hn]
    calc
      _ ≤ ∫ x, (2 * Real.pi * (r : ℝ)) * ‖F x‖ ∂volume := by
        have hI : Integrable (fun x => 2 * Real.pi * ‖x‖ * ‖F x‖) volume := by
          simpa only [mul_assoc] using hi.const_mul (2 * Real.pi)
        refine integral_mono_ae hI (F.integrable.norm.const_mul _) (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ tsupport f
        · have hx' : ‖x‖ ≤ (r : ℝ) := by
            exact (show ‖x‖ < (r : ℝ) by simpa [Metric.mem_ball, dist_zero_right] using hs hx).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx' (by positivity)) (norm_nonneg _)
        · have hz : F x = 0 := by
            rw [complexSchwartz_apply, image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero]
          simp [hz]
      _ ≤ _ := by
        rw [integral_const_mul, ← SchwartzMap.norm_toLp_one]
        gcongr
  intro x y
  exact hLip.dist_le_mul x y

private theorem fourier_L2_bound {f : Point 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (u : SobolevPair 3) (hu : u.1 =ᵐ[volume] f)
    (hg : u.2 =ᵐ[volume] gradient f) {R : ℝ} (hR : 0 < R)
    {d : ℝ}
    (hsmall : ∀ x ∈ Metric.closedBall 0 R, ‖𝓕 (complexSchwartz f hf hc) x‖ ≤ d) :
    ‖u.1‖ ^ 2 ≤ (volume : Measure (Point 3)).real (Metric.closedBall 0 R) * d ^ 2 +
      3 * ‖u.2‖ ^ 2 / R ^ 2 := by
  let F := complexSchwartz f hf hc
  let s := Metric.closedBall (0 : Point 3) R
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  letI : IsFiniteMeasure ((volume : Measure (Point 3)).restrict s) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hP : (∫ x, ‖𝓕 F x‖ ^ 2 ∂volume) = ‖u.1‖ ^ 2 := by
    rw [SchwartzMap.integral_norm_sq_fourier, ← L2_integral_sq u.1]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [complexSchwartz_apply, Complex.norm_real, hx]
  have hLow : (∫ x in s, ‖𝓕 F x‖ ^ 2 ∂volume) ≤
      (volume : Measure (Point 3)).real s * d ^ 2 := by
    have h := integral_mono_ae (μ := (volume : Measure (Point 3)).restrict s)
      (integrable_sq_schwartz (𝓕 F)).integrableOn (integrable_const (d ^ 2))
      (by filter_upwards [ae_restrict_mem hs] with x hx
          exact pow_le_pow_left₀ (norm_nonneg _) (hsmall x hx) _)
    rwa [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      ← measureReal_def] at h
  rw [← hP, ← integral_add_compl hs (integrable_sq_schwartz (𝓕 F))]
  exact add_le_add hLow (fourier_tail_bound hf hc hg hR)

private theorem fourier_L2_sub_bound {f g : Point 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (u v : SobolevPair 3) (hu₁ : u.1 =ᵐ[volume] f) (hv₁ : v.1 =ᵐ[volume] g)
    (hu₂ : u.2 =ᵐ[volume] gradient f) (hv₂ : v.2 =ᵐ[volume] gradient g)
    {R : ℝ} (hR : 0 < R) {d : ℝ}
    (hsmall : ∀ z ∈ Metric.closedBall 0 R,
      dist (𝓕 (complexSchwartz f hf hfc) z) (𝓕 (complexSchwartz g hg hgc) z) ≤ d) :
    ‖(u - v).1‖ ^ 2 ≤ (volume : Measure (Point 3)).real (Metric.closedBall 0 R) * d ^ 2 +
      3 * ‖(u - v).2‖ ^ 2 / R ^ 2 := by
  have hgrad (z : Point 3) : gradient (f - g) z = gradient f z - gradient g z := by
    simp only [gradient, fderiv_sub (hf.differentiable (by simp) z)
      (hg.differentiable (by simp) z), map_sub]
  have h₁ : (u - v).1 =ᵐ[volume] f - g :=
    (Lp.coeFn_sub u.1 v.1).trans (hu₁.sub hv₁)
  have h₂ : (u - v).2 =ᵐ[volume] gradient (f - g) := by
    filter_upwards [Lp.coeFn_sub u.2 v.2, hu₂, hv₂] with z hz hzu hzv
    rw [hgrad]
    exact hz.trans (congrArg₂ Sub.sub hzu hzv)
  apply fourier_L2_bound (hf.sub hg) (hfc.sub hgc) (u - v) h₁ h₂ hR
  intro z hz
  let F := complexSchwartz f hf hfc
  let G := complexSchwartz g hg hgc
  have hdiff : complexSchwartz (f - g) (hf.sub hg) (hfc.sub hgc) = F - G := by
    ext x
    simp only [F, G, complexSchwartz_apply, SchwartzMap.sub_apply,
      Pi.sub_apply, Complex.ofReal_sub]
  have hFourier : 𝓕 (F - G) = 𝓕 F - 𝓕 G :=
    (SchwartzMap.fourierTransformCLM ℂ).map_sub _ _
  change ‖𝓕 (complexSchwartz (f - g) (hf.sub hg) (hfc.sub hgc)) z‖ ≤ d
  rw [hdiff, hFourier, SchwartzMap.sub_apply, ← dist_eq_norm]
  exact hsmall z hz

private theorem exists_frequency_tolerance (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ d > 0, M * d ^ 2 ≤ ε ^ 2 / 4 := by
  let d := min 1 (ε ^ 2 / (4 * (M + 1)))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, ?_⟩
  have hdle : d ≤ 1 := min_le_left _ _
  calc
    M * d ^ 2 ≤ (M + 1) * d := by
      have hd2 : d ^ 2 ≤ d := by
        nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hdle)]
      gcongr
      linarith
    _ ≤ (M + 1) * (ε ^ 2 / (4 * (M + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = _ := by field_simp

private theorem finite_cover_from_approximation {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {S : Set X} {F : S → Y}
    (hF : TotallyBounded (Set.range F)) {d ε : ℝ} (hd : 0 < d)
    (h : ∀ x y : S, dist (F x) (F y) < d → dist (x : X) y < ε) :
    ∃ t : Set X, t.Finite ∧ S ⊆ ⋃ y ∈ t, Metric.ball y ε := by
  classical
  obtain ⟨t, ht, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hF d hd
  have hp (c : t) : ∃ x : S, F x = (c : Y) := ht c.property
  choose pick hpick using hp
  letI := htfin.fintype
  refine ⟨Set.range (fun c => (pick c : X)), finite_range _, ?_⟩
  intro x hx
  obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (hcover (mem_range_self (f := F) ⟨x, hx⟩))
  have hnear : dist (F ⟨x, hx⟩) (F (pick ⟨c, hct⟩)) < d := by
    rw [hpick]
    exact hxc
  let z : X := pick ⟨c, hct⟩
  refine mem_iUnion₂.mpr ⟨z, ⟨⟨c, hct⟩, rfl⟩, ?_⟩
  exact h ⟨x, hx⟩ (pick ⟨c, hct⟩) hnear

set_option maxHeartbeats 600000 in
private theorem smooth_ball_first_totallyBounded (r : ℕ) :
    TotallyBounded
      (Prod.fst '' {v ∈ smoothPairs 3 (Metric.ball 0 (r : ℝ)) | q v ≤ 2}) := by
  classical
  let S := Prod.fst '' {v ∈ smoothPairs 3 (Metric.ball 0 (r : ℝ)) | q v ≤ 2}
  have hrep (x : S) : ∃ (v : SobolevPair 3) (f : Point 3 → ℝ),
      v.1 = (x : Lp ℝ 2 (volume : Measure (Point 3))) ∧
      q v ≤ 2 ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Metric.ball 0 (r : ℝ) ∧ v.1 =ᵐ[volume] f ∧ v.2 =ᵐ[volume] gradient f := by
    obtain ⟨v, ⟨⟨f, hf, hc, hs, h1, h2⟩, hq⟩, hv⟩ := x.property
    exact ⟨v, f, hv, hq, hf, hc, hs, h1, h2⟩
  choose v f hv hq hf hc hs h1 h2 using hrep
  let F (x : S) := complexSchwartz (f x) (hf x) (hc x)
  have hTwo : Real.sqrt (2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hb (x : S) : ‖v x‖ ≤ 2 :=
    (norm_le_sqrt_q (v x)).trans ((Real.sqrt_le_sqrt (hq x)).trans hTwo)
  let A := fourierL1Bound r
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hL1 (x : S) : ‖(F x).toLp 1 volume‖ ≤ A :=
    schwartzL1_le (hf x) (hc x) (hs x) (h1 x) ((norm_fst_le _).trans (hb x))
  change TotallyBounded S
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let R := 12 / ε
  have hR : 0 < R := by positivity
  let s := Metric.closedBall (0 : Point 3) R
  haveI : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let ιs : C(s, Point 3) := ⟨Subtype.val, continuous_subtype_val⟩
  let G (x : S) := (𝓕 (F x)).toBoundedContinuousFunction.compContinuous ιs
  have hG (x : S) (z : s) : G x z = 𝓕 (F x) z := rfl
  have hK : IsCompact (closure (Set.range G)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) A)
      (isCompact_closedBall _ _)
    · rintro _ z ⟨x, rfl⟩
      rw [hG, Metric.mem_closedBall, dist_zero_right]
      exact (SchwartzMap.norm_fourier_apply_le_toLp_one (F x) z).trans (hL1 x)
    · apply Metric.equicontinuous_of_continuity_modulus
        (fun t => (2 * Real.pi * (r : ℝ) * A) * t)
      · simpa using tendsto_const_nhds.mul (tendsto_id (x := 𝓝 (0 : ℝ)))
      · rintro z w ⟨_, x, rfl⟩
        exact fourier_lipschitz_bound (hf x) (hc x) (hs x) hA (hL1 x) z w
  let M := (volume : Measure (Point 3)).real s
  obtain ⟨d, hd, hMd⟩ := exists_frequency_tolerance M ε ENNReal.toReal_nonneg hε
  have hRR : 48 / R ^ 2 = ε ^ 2 / 3 := by
    dsimp [R]
    field_simp
    <;> ring
  have hdist (x y : S) (hxy : dist (G x) (G y) < d) :
      dist (x : Lp ℝ 2 (volume : Measure (Point 3))) y < ε := by
    have hsmall (z : Point 3) (hz : z ∈ s) : dist (𝓕 (F x) z) (𝓕 (F y) z) ≤ d := by
      rw [← hG x ⟨z, hz⟩, ← hG y ⟨z, hz⟩]
      exact (BoundedContinuousFunction.dist_coe_le_dist (f := G x) (g := G y) ⟨z, hz⟩).trans hxy.le
    have hB := fourier_L2_sub_bound (hf x) (hf y) (hc x) (hc y)
      (v x) (v y) (h1 x) (h1 y) (h2 x) (h2 y) hR hsmall
    have hg : ‖(v x - v y).2‖ ≤ 4 := by
      change ‖(v x).2 - (v y).2‖ ≤ 4
      refine (norm_sub_le _ _).trans ?_
      linarith only [(norm_snd_le (v x)).trans (hb x), (norm_snd_le (v y)).trans (hb y)]
    have htail : 3 * ‖(v x - v y).2‖ ^ 2 / R ^ 2 ≤ ε ^ 2 / 3 := by
      rw [← hRR]
      apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      calc
        _ ≤ 3 * (4 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) (by norm_num)
        _ = _ := by norm_num
    have hclose : ‖(v x - v y).1‖ ^ 2 < ε ^ 2 := by
      apply hB.trans_lt
      exact (add_le_add hMd htail).trans_lt (by nlinarith only [sq_pos_of_pos hε])
    rw [dist_eq_norm, ← hv x, ← hv y]
    change ‖(v x - v y).1‖ < ε
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hclose
  exact finite_cover_from_approximation (hK.totallyBounded.subset subset_closure) hd hdist

end

private theorem symmetric_ball_first_compact (r : ℕ) :
    IsCompact (Prod.fst '' {v ∈ symmetricGraph 3 r | q v ≤ 1}) := by
  have hclosed := first_sublevel_closed (isClosed_symmetricGraph 3 r) 1 zero_le_one
  apply (smooth_ball_first_totallyBounded r).closure.isCompact_of_isClosed isClosed_closure |>.of_isClosed_subset hclosed
  rintro _ ⟨v, ⟨hv, hq⟩, rfl⟩
  obtain ⟨a, ha, hat⟩ := mem_closure_iff_seq_limit.mp hv.1
  apply (isClosed_closure.mem_of_tendsto ((continuous_fst.tendsto v).comp hat))
  have hq' := (q_continuous.tendsto v).comp hat
  have hb := (tendsto_order.mp hq').2 2 (lt_of_le_of_lt hq (by norm_num))
  filter_upwards [hb] with n hn
  change q (a n) < 2 at hn
  exact subset_closure ⟨a n, ⟨ha n, hn.le⟩, rfl⟩

private theorem ball_quartic_attains (r : ℕ) (hpos : 0 < bestBall r) :
    ∃ w ∈ symmetricGraph 3 r, q w = 1 ∧ quartic w = bestBall r :=
  ball_quartic_attains_of_compact r hpos (symmetric_ball_first_compact r)

private theorem integrable_quartic {u : SobolevPair 3} (hu : u ∈ graph 3 univ) :
    Integrable (fun x => (u.1 x)^4) volume := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
    Even.pow_abs (by decide : Even (4 : ℕ))] using
      (graph_memLp_four hu).integrable_norm_rpow (by norm_num) (by norm_num)

private theorem integrable_mixed {u v : SobolevPair 3}
    (hu : u ∈ graph 3 univ) (hv : v ∈ graph 3 univ) {k l : ℕ} (hkl : k + l = 4) :
    Integrable (fun x => (u.1 x)^k * (v.1 x)^l) volume := by
  apply ((integrable_quartic hu).add (integrable_quartic hv)).mono'
  · exact ((Lp.aestronglyMeasurable u.1).pow k).mul ((Lp.aestronglyMeasurable v.1).pow l)
  · refine Eventually.of_forall fun x => ?_
    simp only [Pi.add_apply, norm_mul, norm_pow, Real.norm_eq_abs]
    rcases le_total |u.1 x| |v.1 x| with h | h
    · calc
        _ ≤ |v.1 x| ^ k * |v.1 x| ^ l :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)
        _ = _ := by rw [← pow_add, hkl, Even.pow_abs (by decide : Even (4 : ℕ))]
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · calc
        _ ≤ |u.1 x| ^ k * |u.1 x| ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)
        _ = _ := by rw [← pow_add, hkl, Even.pow_abs (by decide : Even (4 : ℕ))]
        _ ≤ _ := le_add_of_nonneg_right (by positivity)

private noncomputable def mixed (u v : SobolevPair 3) (k l : ℕ) : ℝ :=
  ∫ x, (u.1 x)^k * (v.1 x)^l ∂volume

private theorem quartic_add_smul {u v : SobolevPair 3}
    (hu : u ∈ graph 3 univ) (hv : v ∈ graph 3 univ) (t : ℝ) :
    quartic (u + t • v) = quartic u + 4*t*mixed u v 3 1 +
      6*t^2*mixed u v 2 2 + 4*t^3*mixed u v 1 3 + t^4*quartic v := by
  have h0 := integrable_quartic hu
  have h1 := (integrable_mixed hu hv (by decide : 3 + 1 = 4)).const_mul (4*t)
  have h2 := (integrable_mixed hu hv (by decide : 2 + 2 = 4)).const_mul (6*t^2)
  have h3 := (integrable_mixed hu hv (by decide : 1 + 3 = 4)).const_mul (4*t^3)
  have h4 := (integrable_quartic hv).const_mul (t^4)
  unfold quartic mixed
  calc
    _ = ∫ x, ((u.1 x)^4 + (4*t)*((u.1 x)^3*(v.1 x)^1) +
          (6*t^2)*((u.1 x)^2*(v.1 x)^2) +
          (4*t^3)*((u.1 x)^1*(v.1 x)^3)) + (t^4)*(v.1 x)^4 ∂volume := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add u.1 (t • v.1), Lp.coeFn_smul t v.1] with x hx hs
      change (((u.1 + t • v.1) : Lp ℝ 2 volume) x)^4 = _
      rw [hx, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      have h01 := integral_add h0 h1
      have h012 := integral_add (h0.add h1) h2
      have h0123 := integral_add ((h0.add h1).add h2) h3
      have h01234 := integral_add (((h0.add h1).add h2).add h3) h4
      simp only [Pi.add_apply] at h012 h0123 h01234
      rw [h01234, h0123, h012, h01]
      simp only [integral_const_mul]

private theorem q_add_smul (u v : SobolevPair 3) (t : ℝ) :
    q (u + t • v) = q u + 2*t*sobolevInner u v + t^2*q v := by
  simp only [q, sobolevInner, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v.1 u.1, real_inner_comm v.2 u.2]
  ring

private theorem graph_zero_off_ball {R : ℝ} {u : SobolevPair 3}
    (hu : u ∈ graph 3 (Metric.ball 0 R)) :
    ∀ᵐ x ∂volume, x ∉ Metric.ball 0 R → u.1 x = 0 ∧ u.2 x = 0 := by
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hu
  have h₁ := (continuous_fst.tendsto u).comp ht
  have h₂ := (continuous_snd.tendsto u).comp ht
  obtain ⟨i, -, hi⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨j, -, hj⟩ := (tendstoInMeasure_of_tendsto_Lp h₂).exists_seq_tendsto_ae
  have hv0 (n : ℕ) : ∀ᵐ x ∂volume, x ∉ Metric.ball 0 R →
      (v n).1 x = 0 ∧ (v n).2 x = 0 := by
    obtain ⟨f, hf, hc, hs, ha, hb⟩ := hv n
    filter_upwards [ha, hb] with x hxa hxb hx
    have hfs : x ∉ tsupport f := fun h => hx (hs h)
    exact ⟨hxa.trans (image_eq_zero_of_notMem_tsupport hfs),
      hxb.trans (by
        rw [gradient, image_eq_zero_of_notMem_tsupport
          (fun h => hfs (tsupport_fderiv_subset ℝ h)), map_zero])⟩
  filter_upwards [ae_all_iff.mpr hv0, hi, hj] with x hx hxi hxj h
  constructor
  · apply tendsto_nhds_unique hxi
    have hh : (fun n => (v (i n)).1 x) = fun _ => 0 := funext fun n => (hx (i n) h).1
    dsimp only [Function.comp_apply]
    rw [hh]
    exact tendsto_const_nhds
  · apply tendsto_nhds_unique hxj
    have hh : (fun n => (v (j n)).2 x) = fun _ => 0 := funext fun n => (hx (j n) h).2
    dsimp only [Function.comp_apply]
    rw [hh]
    exact tendsto_const_nhds

private theorem flip_flip (x : Point 3) : flip (flip x) = x :=
  Submodule.reflection_reflection _ x

private theorem double_hasSymmetry (u : SobolevPair 3) (hu : Axial u) (a : ℝ) :
    hasSymmetry (pull (LinearIsometryEquiv.refl ℝ (Point 3)) (a • axis 3) u -
      pull flip (a • axis 3) u) := by
  let A := a • axis 3
  let τ₀ := LinearIsometryEquiv.refl ℝ (Point 3)
  let w := pull τ₀ A u - pull flip A u
  have hw : w.1 =ᵐ[volume] fun x => u.1 (x + A) - u.1 (flip x + A) := by
    refine (Lp.coeFn_sub (pull τ₀ A u).1 (pull flip A u).1).trans ?_
    exact (pull_first τ₀ A u).sub (pull_first flip A u)
  intro τ s hs hτ
  rcases hs with rfl | rfl
  · have hτ' : τ (axis 3) = axis 3 := by simpa using hτ
    have hA : τ A = A := by simp [A, hτ']
    filter_upwards [hw, τ.measurePreserving.quasiMeasurePreserving.ae hw,
      (mp_affine τ₀ A).quasiMeasurePreserving.ae (hu τ hτ'),
      (mp_affine flip A).quasiMeasurePreserving.ae (hu τ hτ')] with x h₁ h₂ h₃ h₄
    change w.1 (τ x) = u.1 (τ x + A) - u.1 (flip (τ x) + A) at h₂
    change u.1 (τ (x + A)) = u.1 (x + A) at h₃
    change u.1 (τ (flip x + A)) = u.1 (flip x + A) at h₄
    rw [map_add, hA] at h₃ h₄
    change 1 * w.1 (τ x) = w.1 x
    rw [one_mul, h₂, h₁, flip_comm τ (Or.inl rfl) hτ, h₃, h₄]
  · let κ := flip.trans τ
    have hκ : κ (axis 3) = axis 3 := by
      change τ (flip (axis 3)) = axis 3
      rw [flip_axis, map_smul, hτ, smul_smul]
      simp
    have hA : κ A = A := by simp [A, hκ]
    filter_upwards [hw, τ.measurePreserving.quasiMeasurePreserving.ae hw,
      (mp_affine τ₀ A).quasiMeasurePreserving.ae (hu κ hκ),
      (mp_affine flip A).quasiMeasurePreserving.ae (hu κ hκ)] with x h₁ h₂ h₃ h₄
    change w.1 (τ x) = u.1 (τ x + A) - u.1 (flip (τ x) + A) at h₂
    change u.1 (κ (x + A)) = u.1 (x + A) at h₃
    change u.1 (κ (flip x + A)) = u.1 (flip x + A) at h₄
    rw [map_add, hA] at h₃ h₄
    change u.1 (τ (flip x) + A) = u.1 (x + A) at h₃
    change u.1 (τ (flip (flip x)) + A) = u.1 (flip x + A) at h₄
    rw [flip_flip] at h₄
    change (-1 : ℝ) * w.1 (τ x) = w.1 x
    rw [h₂, h₁, flip_comm τ (Or.inr rfl) hτ, h₃, h₄]
    ring

private theorem double_disjoint {u v : SobolevPair 3}
    (hu : u ∈ graph 3 univ) (hv : v ∈ graph 3 univ)
    (h : ∀ᵐ x ∂volume, (u.1 x = 0 ∧ u.2 x = 0) ∨ (v.1 x = 0 ∧ v.2 x = 0)) :
    q (u - v) = q u + q v ∧ quartic (u - v) = quartic u + quartic v := by
  have hB : sobolevInner u v = 0 := by
    rw [sobolevInner, L2.inner_def, L2.inner_def]
    have h₁ : (∫ x, inner ℝ (u.1 x) (v.1 x) ∂volume) = 0 := by
      rw [← integral_zero (α := Point 3) (μ := volume) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [h] with x hx
      rcases hx with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> simp [h₁]
    have h₂ : (∫ x, inner ℝ (u.2 x) (v.2 x) ∂volume) = 0 := by
      rw [← integral_zero (α := Point 3) (μ := volume) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [h] with x hx
      rcases hx with ⟨-, h₂⟩ | ⟨-, h₂⟩ <;> simp [h₂]
    rw [h₁, h₂, add_zero]
  constructor
  · simpa [sub_eq_add_neg, neg_one_smul, hB] using q_add_smul u v (-1 : ℝ)
  · unfold quartic
    rw [← integral_add (integrable_quartic hu) (integrable_quartic hv)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u.1 v.1, h] with x hx hdisj
    change ((u.1 - v.1) x)^4 = (u.1 x)^4 + (v.1 x)^4
    rw [hx, Pi.sub_apply]
    rcases hdisj with ⟨hzero, -⟩ | ⟨hzero, -⟩ <;> simp [hzero] <;> ring

private theorem compact_axial_doubling (v : SobolevPair 3) {R : ℝ}
    (hv : v ∈ graph 3 (Metric.ball 0 R)) (ha : Axial v) (hR : 0 ≤ R) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ w ∈ symmetricGraph 3 r,
      q w = 2 * q v ∧ quartic w = 2 * quartic v := by
  let A := (-R : ℝ) • axis 3
  let τ₀ := LinearIsometryEquiv.refl ℝ (Point 3)
  let l := pull τ₀ A v
  let m := pull flip A v
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 (R + ‖A‖))
  have hr₁ : 1 ≤ r := by
    have h := (le_max_left (1 : ℝ) (R + ‖A‖)).trans_lt hr
    exact_mod_cast h.le
  have hr₂ : R + ‖A‖ ≤ r := (le_max_right _ _).trans hr.le
  have hl := pull_graph_ball τ₀ A hr₂ hv
  have hm := pull_graph_ball flip A hr₂ hv
  have hlim (x : Point 3) : height (x + A) = height x - R := by
    simp [A, height, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_axis]
    ring
  have hdisj : ∀ᵐ x ∂volume, (l.1 x = 0 ∧ l.2 x = 0) ∨ (m.1 x = 0 ∧ m.2 x = 0) := by
    have hvan := graph_zero_off_ball hv
    filter_upwards [pull_first τ₀ A v, pull_second τ₀ A v,
      pull_first flip A v, pull_second flip A v,
      (mp_affine τ₀ A).quasiMeasurePreserving.ae hvan,
      (mp_affine flip A).quasiMeasurePreserving.ae hvan] with x hl₁ hl₂ hm₁ hm₂ hv₁ hv₂
    by_cases hx : height x ≤ 0
    · left
      have hh : x + A ∉ Metric.ball 0 R := by
        have hn := abs_height_le (x + A)
        rw [hlim] at hn
        have hs := neg_le_abs (height x - R)
        simp only [Metric.mem_ball, dist_zero_right, not_lt]
        linarith
      change x + A ∉ Metric.ball 0 R → v.1 (x + A) = 0 ∧ v.2 (x + A) = 0 at hv₁
      obtain ⟨h₁, h₂⟩ := hv₁ hh
      exact ⟨hl₁.trans h₁, hl₂.trans (by change τ₀.symm (v.2 (x + A)) = 0; rw [h₂, map_zero])⟩
    · right
      have hh : flip x + A ∉ Metric.ball 0 R := by
        have hn := abs_height_le (flip x + A)
        rw [hlim, height_map flip (Or.inr rfl) flip_axis] at hn
        have hs := neg_le_abs ((-1 : ℝ) * height x - R)
        simp only [Metric.mem_ball, dist_zero_right, not_lt]
        linarith [lt_of_not_ge hx]
      obtain ⟨h₁, h₂⟩ := hv₂ hh
      exact ⟨hm₁.trans h₁, hm₂.trans (by rw [h₂, map_zero])⟩
  obtain ⟨hQ, hP⟩ := double_disjoint
    (graph_mono (subset_univ _) hl) (graph_mono (subset_univ _) hm) hdisj
  refine ⟨r, hr₁, l - m, mem_symmetricGraph.mpr
    ⟨mem_graph.mp ((graph 3 _).sub_mem hl hm), double_hasSymmetry v ha (-R)⟩, ?_, ?_⟩
  · rw [hQ, q_pull, q_pull, two_mul]
  · rw [hP, quartic_pull, quartic_pull, two_mul]

private theorem lp2_of_dominated_limit {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → Lp E 2 (volume : Measure (Point 3))) (v : Lp E 2 (volume : Measure (Point 3)))
    (g : Point 3 → ℝ) (hg : MemLp g 2 volume)
    (hb : ∀ n, ∀ᵐ x ∂volume, ‖u n x - v x‖ ≤ ‖g x‖)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto u atTop (𝓝 v) := by
  have h0 : (Lp.memLp v).toLp (fun x => v x) = v := by
    apply Lp.ext
    exact MemLp.coeFn_toLp _
  rw [← h0]
  apply Lp.tendsto_Lp_of_tendsto_eLpNorm
  have hl : Tendsto (fun n => ∫⁻ x, ‖u n x - v x‖ₑ ^ (2 : ℕ) ∂volume) atTop (𝓝 0) := by
    have hfin' : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂volume) ≠ (∞ : ℝ≥0∞) := by
      have h := hg.integrable_norm_rpow (by norm_num) (by simp)
      apply ne_of_lt
      have heq (x : Point 3) : (ENNReal.ofReal |g x|)^2 = ENNReal.ofReal ((g x)^2) := by
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simpa [hasFiniteIntegral_iff_enorm, ← ofReal_norm, Real.rpow_ofNat,
        Real.norm_eq_abs, heq] using h.hasFiniteIntegral
    have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => ‖u n x - v x‖ₑ ^ (2 : ℕ)) atTop
        (𝓝 ((fun _ : Point 3 => (0 : ℝ≥0∞)) x)) := by
      filter_upwards [ht] with x hx
      have T := ((hx.sub_const (v x)).enorm).ennrpow_const (2 : ℝ)
      simpa only [sub_self, enorm_zero, ENNReal.rpow_ofNat, zero_pow (by decide : (2 : ℕ) ≠ 0)] using T
    have hmeas (n : ℕ) : AEMeasurable (fun x => ‖u n x - v x‖ₑ ^ (2 : ℕ)) volume :=
      ((Lp.aestronglyMeasurable (u n)).sub (Lp.aestronglyMeasurable v)).enorm.pow_const 2
    simpa using tendsto_lintegral_of_dominated_convergence' (fun x => ‖g x‖ₑ ^ (2 : ℕ)) hmeas
      (fun n => (hb n).mono fun x hx => pow_le_pow_left' (by simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal hx) 2)
      hfin' hlim
  have hr := hl.ennrpow_const (1 / 2 : ℝ)
  simpa [eLpNorm_eq_lintegral_rpow_enorm_toReal (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
    (show (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) by simp), Pi.sub_apply, ENNReal.rpow_ofNat] using hr

private theorem gradient_real_mul {f g : Point 3 → ℝ} {x : Point 3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  change gradient (f * g) x = _
  rw [gradient, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv, map_add, map_smul, map_smul]
  rfl

private theorem lp2_bound {E : Type*} [NormedAddCommGroup E]
    {u : Lp E 2 (volume : Measure (Point 3))} {g : Point 3 → ℝ} (hg : MemLp g 2 volume)
    (h : ∀ᵐ x ∂volume, ‖u x‖ ≤ ‖g x‖) : ‖u‖ ≤ ‖hg.toLp g‖ := by
  rw [Lp.norm_def, Lp.norm_toLp]
  exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae h)

private theorem cutoff_pair {Ω : Set (Point 3)} {u : SobolevPair 3}
    (hu : u ∈ graph 3 univ) {b : Point 3 → ℝ} (hb : ContDiff ℝ ∞ b)
    (hs : tsupport b ⊆ Ω) (B C : ℝ) (hB : ∀ x, ‖b x‖ ≤ B)
    (hC : ∀ x, ‖gradient b x‖ ≤ C) :
    ∃ z ∈ graph 3 Ω, z.1 =ᵐ[volume] (fun x => b x * u.1 x) ∧
      z.2 =ᵐ[volume] (fun x => b x • u.2 x + u.1 x • gradient b x) := by
  let μ : Measure (Point 3) := volume
  letI : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  have hgc : Continuous (gradient b) := (InnerProductSpace.toDual ℝ (Point 3)).symm.continuous.comp
    (hb.continuous_fderiv (by simp))
  let bLp : Lp ℝ ∞ μ := (memLp_top_of_bound hb.continuous.aestronglyMeasurable B
    (Eventually.of_forall hB)).toLp b
  let gLp : Lp (Point 3) ∞ μ := (memLp_top_of_bound hgc.aestronglyMeasurable C
    (Eventually.of_forall hC)).toLp (gradient b)
  have hbl : bLp =ᵐ[μ] b := MemLp.coeFn_toLp _
  have hgl : gLp =ᵐ[μ] gradient b := MemLp.coeFn_toLp _
  let F (v : SobolevPair 3) : SobolevPair 3 :=
    ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 bLp v.1,
      (ContinuousLinearMap.lsmul ℝ ℝ (E := Point 3)).holderL μ ∞ 2 2 bLp v.2 +
      (ContinuousLinearMap.lsmul ℝ ℝ (E := Point 3)).flip.holderL μ ∞ 2 2 gLp v.1)
  have hf (v : SobolevPair 3) : (F v).1 =ᵐ[volume] (fun x => b x * v.1 x) := by
    refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) bLp v.1).trans ?_
    filter_upwards [hbl] with x hx
    simp [hx]
  have hg (v : SobolevPair 3) : (F v).2 =ᵐ[volume] (fun x => b x • v.2 x + v.1 x • gradient b x) := by
    let L := ContinuousLinearMap.lsmul ℝ ℝ (E := Point 3)
    refine (Lp.coeFn_add (L.holderL μ ∞ 2 2 bLp v.2) (L.flip.holderL μ ∞ 2 2 gLp v.1)).trans ?_
    filter_upwards [L.coeFn_holder (r := 2) bLp v.2, L.flip.coeFn_holder (r := 2) gLp v.1, hbl, hgl]
      with x h₁ h₂ h₃ h₄
    simp only [Pi.add_apply, ContinuousLinearMap.holderL_apply_apply]
    rw [h₁, h₂]
    simp [L, h₃, h₄]
  have hFc : Continuous F := by
    dsimp only [F]
    exact (((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 bLp).continuous.comp continuous_fst).prodMk
      ((((ContinuousLinearMap.lsmul ℝ ℝ (E := Point 3)).holderL μ ∞ 2 2 bLp).continuous.comp continuous_snd).add
        (((ContinuousLinearMap.lsmul ℝ ℝ (E := Point 3)).flip.holderL μ ∞ 2 2 gLp).continuous.comp continuous_fst))
  refine ⟨F u, ?_, hf u, hg u⟩
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hu
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n => F (v n), ?_, (hFc.tendsto u).comp ht⟩
  intro n
  obtain ⟨f, hfs, hfc, -, hff, hfg⟩ := hv n
  refine ⟨fun x => b x * f x, hb.mul hfs, hfc.mul_left,
    (tsupport_mul_subset_left (f := b) (g := f)).trans hs, ?_, ?_⟩
  · exact (hf _).trans (by filter_upwards [hff] with x hx; rw [hx])
  · filter_upwards [hg (v n), hff, hfg] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, gradient_real_mul (hb.differentiable (by simp) x) (hfs.differentiable (by simp) x)]

private theorem gradient_dilate {b : Point 3 → ℝ} (hb : Differentiable ℝ b)
    (c : ℝ) (x : Point 3) :
    gradient (fun y => b (c • y)) x = c • gradient b (c • x) := by
  let L : Point 3 →L[ℝ] Point 3 := c • ContinuousLinearMap.id ℝ _
  have h := (hb (L x)).hasFDerivAt.comp x L.hasFDerivAt
  change gradient (b ∘ L) x = c • gradient b (L x)
  rw [gradient, h.fderiv, gradient, ← map_smul]
  congr 1
  ext y
  simp [L]

private theorem radial_cutoffs :
    ∃ (b : ℕ → Point 3 → ℝ) (C : ℝ),
      (∀ n, ContDiff ℝ ∞ (b n)) ∧
      (∀ n, tsupport (b n) ⊆ Metric.ball 0 ((n : ℝ) + 1)) ∧
      (∀ n x, ‖b n x‖ ≤ 1) ∧
      (∀ n x, ‖gradient (b n) x‖ ≤ C) ∧
      (∀ n (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) x, b n (τ x) = b n x) ∧
      (∀ x, Tendsto (fun n => b n x) atTop (𝓝 1)) ∧
      (∀ x, Tendsto (fun n => gradient (b n) x) atTop (𝓝 0)) := by
  let B : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : Point 3 → ℝ := fun x => B (‖x‖ ^ 2)
  have hf : ContDiff ℝ ∞ f := B.contDiff.comp (contDiff_norm_sq ℝ)
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let b (n : ℕ) (x : Point 3) := f (a n • x)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha₁ (n : ℕ) : a n ≤ 1 := by
    dsimp [a]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 1)
  have haft : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hbDiff (n : ℕ) : ContDiff ℝ ∞ (b n) :=
    hf.comp (contDiff_id.const_smul (a n))
  have hzero (x : Point 3) (hx : (3 : ℝ) / 4 < ‖x‖) : f x = 0 := by
    change B (‖x‖ ^ 2) = 0
    apply Function.notMem_support.mp
    rw [B.support_eq]
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]
    change ¬ ‖x‖ ^ 2 < 1 / 2
    nlinarith
  have hs (n : ℕ) : tsupport (b n) ⊆ Metric.closedBall 0 ((3 / 4 : ℝ) * ((n : ℝ) + 1)) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra! h
    apply hx
    have hn : (3 / 4 : ℝ) * ((n : ℝ) + 1) < ‖x‖ := by simpa using h
    apply hzero
    rw [norm_smul, Real.norm_of_nonneg (ha n).le, mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2 hn
  have hfc : HasCompactSupport f := by
    have hh : b 0 = f := by ext x; simp [b, a]
    rw [← hh]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hs 0)
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (hfc.fderiv ℝ).norm
  have hgrad (x : Point 3) : ‖gradient f x‖ ≤ C := by
    unfold gradient
    rw [LinearIsometryEquiv.norm_map]
    exact hC (mem_range_self x)
  have h₀C : 0 ≤ C := (norm_nonneg _).trans (hgrad 0)
  have hg (n : ℕ) (x : Point 3) : ‖gradient (b n) x‖ ≤ a n * C := by
    rw [gradient_dilate (hf.differentiable (by simp)), norm_smul, Real.norm_of_nonneg (ha n).le]
    exact mul_le_mul_of_nonneg_left (hgrad _) (ha n).le
  refine ⟨b, C, hbDiff, fun n => (hs n).trans (Metric.closedBall_subset_ball ?_),
    ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · intro n x
    exact (Real.norm_of_nonneg (B.nonneg' _)).trans_le B.le_one
  · intro n x
    exact (hg n x).trans (mul_le_of_le_one_left h₀C (ha₁ n))
  · intro n τ x
    simp [b, f, norm_smul, τ.norm_map]
  · intro x
    have ht : Tendsto (fun n => a n • x) atTop (𝓝 (0 : Point 3)) := by
      simpa using haft.smul_const x
    have he : f 0 = 1 := B.one_of_mem_closedBall (by norm_num [Metric.mem_closedBall, B])
    simpa [b, he, Function.comp_def] using (hf.continuous.tendsto 0).comp ht
  · intro x
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hg n x) (by simpa using haft.mul_const C)

private theorem cutoff_tendsto (v : SobolevPair 3) (z : ℕ → SobolevPair 3)
    (b : ℕ → Point 3 → ℝ) (C : ℝ)
    (hB : ∀ n x, ‖b n x‖ ≤ 1) (hC : ∀ n x, ‖gradient (b n) x‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun n => b n x) atTop (𝓝 1))
    (hg : ∀ x, Tendsto (fun n => gradient (b n) x) atTop (𝓝 0))
    (hz₁ : ∀ n, (z n).1 =ᵐ[volume] fun x => b n x * v.1 x)
    (hz₂ : ∀ n, (z n).2 =ᵐ[volume] fun x => b n x • v.2 x + v.1 x • gradient (b n) x) :
    Tendsto z atTop (𝓝 v) := by
  have hC' : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hfst : Tendsto (fun n => (z n).1) atTop (𝓝 v.1) := by
    apply lp2_of_dominated_limit _ _ (fun x => 2 * ‖v.1 x‖) ((Lp.memLp v.1).norm.const_smul (2 : ℝ))
    · intro n
      filter_upwards [hz₁ n] with x hx
      rw [hx, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖v.1 x‖)]
      calc
        _ ≤ ‖b n x * v.1 x‖ + ‖v.1 x‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_right (hB n x) (norm_nonneg (v.1 x))]
    · filter_upwards [ae_all_iff.mpr hz₁] with x hx
      simpa only [hx, one_mul] using (hlim x).mul_const (v.1 x)
  have hsnd : Tendsto (fun n => (z n).2) atTop (𝓝 v.2) := by
    apply lp2_of_dominated_limit _ _ (fun x => 2 * ‖v.2 x‖ + C * ‖v.1 x‖)
      (((Lp.memLp v.2).norm.const_smul (2 : ℝ)).add ((Lp.memLp v.1).norm.const_smul C))
    · intro n
      filter_upwards [hz₂ n] with x hx
      rw [hx, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖v.2 x‖ + C * ‖v.1 x‖)]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [norm_smul, norm_smul]
      have h₁ := mul_le_mul_of_nonneg_right (hB n x) (norm_nonneg (v.2 x))
      have h₂ := mul_le_mul_of_nonneg_left (hC n x) (norm_nonneg (v.1 x))
      linarith
    · filter_upwards [ae_all_iff.mpr hz₂] with x hx
      simpa only [hx, one_smul, smul_zero, add_zero] using
        ((hlim x).smul_const (v.2 x)).add ((hg x).const_smul (v.1 x))
  exact hfst.prodMk_nhds hsnd

private theorem axial_cutoff_approximation (v : SobolevPair 3) (hv : v ∈ graph 3 univ)
    (ha : Axial v) :
    ∃ z : ℕ → SobolevPair 3, (∀ n : ℕ, z n ∈ graph 3 (Metric.ball 0 ((n : ℝ) + 1))) ∧
      (∀ n, Axial (z n)) ∧ Tendsto z atTop (𝓝 v) := by
  obtain ⟨b, C, hb, hs, hB, hC, hr, hlim, hg⟩ := radial_cutoffs
  choose z hz hz₁ hz₂ using fun n => cutoff_pair hv (hb n) (hs n) 1 C (hB n) (hC n)
  refine ⟨z, hz, ?_, ?_⟩
  · intro n τ hτ
    filter_upwards [hz₁ n, τ.measurePreserving.quasiMeasurePreserving.ae (hz₁ n), ha τ hτ]
      with x hx hy hs'
    change (z n).1 (τ x) = b n (τ x) * v.1 (τ x) at hy
    change (z n).1 (τ x) = (z n).1 x
    change v.1 (τ x) = v.1 x at hs'
    rw [hx, hy, hr, hs']
  · exact cutoff_tendsto v z b C hB hC hlim hg hz₁ hz₂

private theorem axial_doubling (v : SobolevPair 3) (hv : v ∈ graph 3 univ) (ha : Axial v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ w ∈ symmetricGraph 3 r,
      q w ≤ 2 * q v + ε ∧ 2 * quartic v - ε ≤ quartic w := by
  obtain ⟨z, hzm, hza, hz⟩ := axial_cutoff_approximation v hv ha
  have hq := (q_continuous.tendsto v).comp hz
  have hzg (n : ℕ) : z n ∈ graph 3 univ := graph_mono (subset_univ _) (hzm n)
  have hzu : Tendsto (fun n => (⟨z n, hzg n⟩ : graph 3 univ)) atTop (𝓝 ⟨v, hv⟩) :=
    tendsto_subtype_rng.mpr hz
  have hp := ((continuous_quartic univ).tendsto ⟨v, hv⟩).comp hzu
  obtain ⟨n, hqn, hpn⟩ := (((tendsto_order.mp hq).2 _ (by linarith : q v < q v + ε / 2)).and
    ((tendsto_order.mp hp).1 _ (by linarith : quartic v - ε / 2 < quartic v))).exists
  change q (z n) < q v + ε / 2 at hqn
  change quartic v - ε / 2 < quartic (z n) at hpn
  obtain ⟨r, hr, w, hw, hQ, hP⟩ :=
    compact_axial_doubling (z n) (hzm n) (hza n) (by positivity)
  exact ⟨r, hr, w, hw, by linarith, by linarith⟩

private theorem axial_bound {v : SobolevPair 3} (hv : v ∈ graph 3 univ) (ha : Axial v) :
    quartic v ≤ 2 * bestLimit * q v ^ 2 := by
  have hM : 0 ≤ bestLimit :=
    (bestBall_nonneg 1).trans (bestBall_le_bestLimit 1)
  have h : ∀ ε : ℝ, 0 < ε →
      2 * quartic v - ε ≤ bestLimit * (2 * q v + ε) ^ 2 := by
    intro ε hε
    obtain ⟨r, -, w, hw, hq, hp⟩ := axial_doubling v hv ha ε hε
    calc
      2 * quartic v - ε ≤ quartic w := hp
      _ ≤ bestBall r * q w ^ 2 := quartic_le_bestBall hw
      _ ≤ bestLimit * q w ^ 2 :=
        mul_le_mul_of_nonneg_right (bestBall_le_bestLimit r) (sq_nonneg _)
      _ ≤ bestLimit * (2 * q v + ε) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (q_nonneg _) hq _) hM
  have hlim₁ : Tendsto (fun ε : ℝ => 2 * quartic v - ε) (𝓝[>] 0) (𝓝 (2 * quartic v)) := by
    have hc : Continuous (fun ε : ℝ => 2 * quartic v - ε) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim₂ : Tendsto (fun ε : ℝ => bestLimit * (2 * q v + ε) ^ 2)
      (𝓝[>] 0) (𝓝 (bestLimit * (2 * q v) ^ 2)) := by
    have hc : Continuous (fun ε : ℝ => bestLimit * (2 * q v + ε) ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh := le_of_tendsto_of_tendsto hlim₁ hlim₂
    (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)
  nlinarith


private theorem maximizer_critical {r : ℕ} {w : SobolevPair 3}
    (hm : 0 < bestBall r) (hw : w ∈ symmetricGraph 3 r)
    (hq : q w = 1) (hp : quartic w = bestBall r) :
    ∀ v ∈ symmetricBallSpace 3 r,
      sobolevInner ((Real.sqrt (bestBall r))⁻¹ • w) v =
        ∫ x, |(((Real.sqrt (bestBall r))⁻¹ • w : SobolevPair 3).1 x)| ^
          ((4 : ℝ) - 2) * (((Real.sqrt (bestBall r))⁻¹ • w : SobolevPair 3).1 x) *
          v.1 x ∂volume := by
  intro v hv
  have hv' := mem_symmetricGraph.mpr hv
  let M := bestBall r
  let B := sobolevInner w v
  let d := mixed w v 3 1
  let F := fun t : ℝ => M * (1 + 2*t*B + t^2*q v)^2 -
    (M + 4*t*d + 6*t^2*mixed w v 2 2 + 4*t^3*mixed w v 1 3 + t^4*quartic v)
  have hF (t : ℝ) : 0 ≤ F t := by
    have h := quartic_le_bestBall ((symmetricGraph 3 r).add_mem hw ((symmetricGraph 3 r).smul_mem t hv'))
    rw [quartic_add_smul (symmetricGraph_whole _ hw) (symmetricGraph_whole _ hv'),
      q_add_smul, hq, hp] at h
    exact sub_nonneg.mpr h
  have hF0 : F 0 = 0 := by simp [F]
  have hmin : IsLocalMin F 0 := by
    apply IsMinOn.isLocalMin (s := univ)
    · intro t ht
      rw [hF0]
      exact hF t
    · exact univ_mem
  have hder : HasDerivAt F (4 * M * B - 4 * d) 0 := by
    have ht := hasDerivAt_id (0 : ℝ)
    have hlin := ((ht.const_mul 2).mul_const B).const_add 1
    have hquadratic := hlin.add ((ht.pow 2).mul_const (q v))
    have hp₁ := (hquadratic.pow 2).const_mul M
    have hp₂ := (((((ht.const_mul 4).mul_const d).const_add M).add
      (((ht.pow 2).const_mul 6).mul_const (mixed w v 2 2))).add
      (((ht.pow 3).const_mul 4).mul_const (mixed w v 1 3))).add
      ((ht.pow 4).mul_const (quartic v))
    have hh := hp₁.sub hp₂
    change HasDerivAt F _ 0 at hh
    convert hh using 1
    norm_num [id]
    <;> ring
  have hBd : M * B = d := by linarith [hmin.hasDerivAt_eq_zero hder]
  let c := (Real.sqrt M)⁻¹
  have hc : c ^ 2 * M = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  have hright : (∫ x, |((c • w : SobolevPair 3).1 x)| ^ ((4 : ℝ) - 2) *
      ((c • w : SobolevPair 3).1 x) * v.1 x ∂volume) = c ^ 3 * d := by
    unfold d mixed
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c w.1] with x hx
    change |(c • w.1) x| ^ ((4 : ℝ) - 2) * (c • w.1) x * v.1 x = _
    rw [hx, Pi.smul_apply, smul_eq_mul]
    norm_num [Real.rpow_ofNat]
    rw [mul_pow, sq_abs, sq_abs]
    ring
  change sobolevInner (c • w) v = _
  rw [hright, ← hBd]
  calc
    _ = c * B := by simp [sobolevInner, B, real_inner_smul_left, mul_add]
    _ = (c ^ 2 * M) * (c * B) := by rw [hc, one_mul]
    _ = _ := by ring

private theorem mp_upper {r : ℕ} {endpoint w : SobolevPair 3}
    (he : endpoint ∈ symmetricGraph 3 r) (hn : energy 4 endpoint < 0)
    (hw : w ∈ symmetricGraph 3 r) (hq : q w = 1) (hp : quartic w = bestBall r) :
    mountainPassLevel 4 r endpoint ≤ 1 / (4 * bestBall r) := by
  let M := bestBall r
  have hM : 0 < M := bestBall_pos he hn
  let S := symmetricGraph 3 r
  have hP : 0 < quartic endpoint := by
    rw [energy_four, ← q_apply] at hn
    linarith [q_nonneg endpoint]
  have he₁ : endpoint.1 ≠ 0 := fun h =>
    (ne_of_gt hP) ((quartic_eq_zero (symmetricGraph_whole _ he)).mpr h)
  obtain ⟨v, hv, hqv, hpv, hB⟩ :
      ∃ v ∈ S, q v = 1 ∧ quartic v = M ∧ 0 ≤ inner ℝ v.1 endpoint.1 := by
    by_cases hh : 0 ≤ inner ℝ w.1 endpoint.1
    · exact ⟨w, hw, hq, hp, hh⟩
    · refine ⟨(-1 : ℝ) • w, S.smul_mem _ hw, ?_, ?_, ?_⟩
      · rw [q_smul, hq]; norm_num
      · rw [quartic_smul, hp]; norm_num [M]
      · simpa [real_inner_smul_left] using neg_nonneg.mpr (le_of_not_ge hh)
  let K := Set.Icc (0 : ℝ) 1
  let L := Path.segment v endpoint
  have hL (t : K) : L t = (1 - (t : ℝ)) • v + (t : ℝ) • endpoint := by
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  have hmem (t : K) : L t ∈ S := by
    rw [hL]
    exact S.add_mem (S.smul_mem _ hv) (S.smul_mem _ he)
  have hpositive (t : K) : 0 < quartic (L t) := by
    apply lt_of_le_of_ne (quartic_nonneg _)
    intro hz
    have hzero := (quartic_eq_zero (symmetricGraph_whole _ (hmem t))).mp hz.symm
    by_cases ht : (t : ℝ) = 0
    · have ht' : t = ⟨0, by simp [K]⟩ := Subtype.ext ht
      rw [ht'] at hzero
      change (L 0).1 = 0 at hzero
      rw [L.source] at hzero
      exact hM.ne' (hpv.symm.trans ((quartic_eq_zero (symmetricGraph_whole _ hv)).mpr hzero))
    · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      have hmul : 0 ≤ (1 - (t : ℝ)) * inner ℝ v.1 endpoint.1 :=
        mul_nonneg (sub_nonneg.mpr t.2.2) hB
      have hE : 0 < inner ℝ endpoint.1 endpoint.1 := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_pos (norm_pos_iff.mpr he₁) _
      have hh := congrArg (fun a => inner ℝ a endpoint.1) hzero
      rw [hL] at hh
      simp only [Prod.fst_add, Prod.smul_fst, inner_add_left, real_inner_smul_left, inner_zero_left] at hh
      nlinarith [mul_pos htp hE]
  have hLc : Continuous (fun t : K =>
      (⟨L t, symmetricGraph_whole _ (hmem t)⟩ : graph 3 univ)) :=
    L.continuous.subtype_mk _
  have hK : (univ : Set K).Nonempty := ⟨⟨0, by simp [K]⟩, mem_univ _⟩
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_univ : IsCompact (univ : Set K)).exists_isMinOn
    hK ((continuous_quartic univ).comp hLc).continuousOn
  obtain ⟨t₁, -, ht₁⟩ := (isCompact_univ : IsCompact (univ : Set K)).exists_isMaxOn
    hK (q_continuous.comp L.continuous).continuousOn
  let b := quartic (L t₀)
  let T := q (L t₁)
  have hb : 0 < b := hpositive t₀
  let A := 1 + Real.sqrt (2 * T / b)
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hT : 2 * T ≤ A ^ 2 * b := by
    rw [← div_le_iff₀ hb]
    have hT₀ : 0 ≤ T := q_nonneg _
    have h : (Real.sqrt (2 * T / b)) ^ 2 = 2 * T / b :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hT₀) hb.le)
    dsimp [A]
    nlinarith [Real.sqrt_nonneg (2 * T / b)]
  let p₁ := Path.segment (0 : SobolevPair 3) (A • v)
  let p₂ := Path.segment (A • v) (A • endpoint)
  let p₃ := Path.segment (A • endpoint) endpoint
  have h₁ (t : K) : p₁ t = ((t : ℝ) * A) • v := by
    rw [Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add, smul_smul]
  have h₂ (t : K) : p₂ t = A • L t := by
    rw [Path.segment_apply, AffineMap.lineMap_apply_module, hL, smul_add]
    module
  have h₃ (t : K) : p₃ t = ((1 - (t : ℝ)) * A + (t : ℝ)) • endpoint := by
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
    module
  let E := 1 / (4 * M)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hm₁ (t : K) : p₁ t ∈ S := h₁ t ▸ S.smul_mem _ hv
  have hm₂ (t : K) : p₂ t ∈ S := h₂ t ▸ S.smul_mem _ (hmem t)
  have hm₃ (t : K) : p₃ t ∈ S := h₃ t ▸ S.smul_mem _ he
  have he₁' (t : K) : energy 4 (p₁ t) ≤ E := by
    rw [h₁, ray_energy_eq hM (fun _ => by rw [energy_four, ← q_apply]) quartic_smul
      (by simpa [hqv] using hpv)]
    exact sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _))
  have he₂ (t : K) : energy 4 (p₂ t) ≤ E := by
    have hpt : b ≤ quartic (L t) := ht₀ (mem_univ t)
    have hqt : q (L t) ≤ T := ht₁ (mem_univ t)
    have hh := (mul_le_mul_of_nonneg_left hpt (sq_nonneg A))
    have hqa : 2 * q (L t) ≤ A^2 * quartic (L t) := by linarith
    have hqaa := mul_le_mul_of_nonneg_left hqa (sq_nonneg A)
    rw [h₂, energy_four, ← q_apply, q_smul, quartic_smul]
    have hAA : A ^ 4 = A ^ 2 * A ^ 2 := by ring
    rw [hAA, mul_assoc]
    linarith
  have he₃ (t : K) : energy 4 (p₃ t) ≤ E := by
    let a := (1 - (t : ℝ)) * A + (t : ℝ)
    have ha : 1 ≤ a := by
      have h := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr t.2.2)
      dsimp [a]
      linarith
    have ha₂ : 1 ≤ a^2 := by nlinarith [sq_nonneg (a-1)]
    have hed : 2 * q endpoint ≤ quartic endpoint := by
      rw [energy_four, ← q_apply] at hn
      linarith
    have h := hed.trans (le_mul_of_one_le_left hP.le ha₂)
    have hh := mul_le_mul_of_nonneg_left h (sq_nonneg a)
    rw [h₃, energy_four, ← q_apply, q_smul, quartic_smul]
    change a^2 * q endpoint / 2 - a^4 * quartic endpoint / 4 ≤ E
    have haa : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    rw [haa, mul_assoc]
    linarith
  obtain ⟨h₁₂, h₁₂'⟩ := path_energy_trans hm₁ hm₂ he₁' he₂
  obtain ⟨hγ, hγ'⟩ := path_energy_trans h₁₂ hm₃ h₁₂' he₃
  let γ := (p₁.trans p₂).trans p₃
  let paths := {c : ℝ | ∃ γ : K → SobolevPair 3, Continuous γ ∧
      (∀ t, γ t ∈ symmetricBallSpace 3 r) ∧
      γ ⟨0, by simp [K]⟩ = 0 ∧ γ ⟨1, by simp [K]⟩ = endpoint ∧
        c = sSup (range fun t => energy 4 (γ t))}
  have hlower : BddBelow paths := by
    refine ⟨0, ?_⟩
    rintro c ⟨δ, hd, hdm, hd₀, hd₁, rfl⟩
    have hc : Continuous (fun t => (⟨δ t, symmetricGraph_whole _
      (mem_symmetricGraph.mpr (hdm t))⟩ : graph 3 univ)) := hd.subtype_mk _
    have hcont : Continuous fun t => energy 4 (δ t) := by
      simp_rw [energy_four, ← q_apply]
      exact ((q_continuous.comp hd).div_const _).sub
        (((continuous_quartic univ).comp hc).div_const _)
    have hh := le_csSup (isCompact_range hcont).bddAbove
      (mem_range_self (⟨0, by simp [K]⟩ : K))
    rw [hd₀, energy_four, ← q_apply] at hh
    simpa [q_eq, quartic] using hh
  have hpath : sSup (range fun t => energy 4 (γ t)) ∈ paths :=
    ⟨γ, γ.continuous, fun t => mem_symmetricGraph.mp (hγ t), γ.source, γ.target, rfl⟩
  exact (csInf_le hlower hpath).trans (csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hγ' t))

private theorem weighted_cube_tendsto_zero (a : ℕ → ℝ) (Q : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (h : ∀ (n : ℕ) (t : ℝ), 0 < t →
      4 * t * a n ≤ 2 * bestLimit * (1 / 2 + t^2 * Q)^2 - bestBall (n + 1) / 2) :
    Tendsto a atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall fun n => hx.trans_le (ha n)
  · intro ε hε
    let F := fun t : ℝ => bestLimit * (t * Q + t^3 * Q^2) / 2
    have hF : Continuous F := by dsimp [F]; fun_prop
    have hF0 : F 0 = 0 := by simp [F]
    have htnd : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      simpa only [hF0] using ((hF.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    have hev := (tendsto_order.mp htnd).2 ε hε
    obtain ⟨t, ht, htε⟩ := (eventually_mem_nhdsWithin.and hev).exists
    have ht' : 0 < t := ht
    have hEq : (2 * bestLimit * (1 / 2 + t^2 * Q)^2 - bestLimit / 2) / (4*t) = F t := by
      dsimp [F]
      field_simp [ht'.ne']
      <;> ring
    have hct : Tendsto (fun n => (2 * bestLimit * (1 / 2 + t^2 * Q)^2 -
        bestBall (n + 1) / 2) / (4*t)) atTop (𝓝 (F t)) := by
      rw [← hEq]
      exact (tendsto_const_nhds.sub (bestBall_tendsto.div_const 2)).div_const (4*t)
    exact ((tendsto_order.mp hct).2 ε htε).mono fun n hn =>
      ((le_div_iff₀ (by positivity : 0 < 4*t)).2 (by linarith [h n t ht'])).trans_lt hn

private theorem weak_zero_of_smooth_tests (w : ℕ → SobolevPair 3)
    (hq : ∀ n, q (w n) ≤ 1)
    (h : ∀ v ∈ smoothPairs 3 univ,
      Tendsto (fun n => sobolevInner (w n) v) atTop (𝓝 0)) :
    ∀ v ∈ graph 3 univ, Tendsto (fun n => sobolevInner (w n) v) atTop (𝓝 0) := by
  intro v hv
  have hw (n : ℕ) : ‖w n‖ ≤ 1 :=
    (norm_le_sqrt_q _).trans (by simpa using Real.sqrt_le_sqrt (hq n))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp hv (ε / 4) (by positivity)
  have hsmall := Metric.tendsto_nhds.mp (h a ha) (ε / 2) (by positivity)
  filter_upwards [hsmall] with n hn
  have hBd : |sobolevInner (w n) (v - a)| ≤ 2 * ‖v - a‖ := by
    rw [sobolevInner]
    calc
      _ ≤ |inner ℝ (w n).1 (v - a).1| + |inner ℝ (w n).2 (v - a).2| := abs_add_le _ _
      _ ≤ ‖(w n).1‖ * ‖(v - a).1‖ + ‖(w n).2‖ * ‖(v - a).2‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ 1 * ‖v - a‖ + 1 * ‖v - a‖ := add_le_add
        (mul_le_mul (norm_fst_le _ |>.trans (hw n)) (norm_fst_le _) (norm_nonneg _) zero_le_one)
        (mul_le_mul (norm_snd_le _ |>.trans (hw n)) (norm_snd_le _) (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  have hdiff : sobolevInner (w n) v = sobolevInner (w n) (v - a) + sobolevInner (w n) a := by
    simp only [sobolevInner, Prod.fst_sub, Prod.snd_sub, inner_sub_right]
    ring
  simp only [Real.dist_eq, sub_zero] at hn ⊢
  rw [hdiff]
  have hd' : ‖v - a‖ < ε / 4 := by simpa [dist_eq_norm, dist_comm v a] using hd
  exact (abs_add_le _ _).trans_lt (by linarith)

private noncomputable def divergence (G : Point 3 → Point 3) (x : Point 3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => G y i) x (EuclideanSpace.single i 1)

private theorem gradient_coord (f : Point 3 → ℝ) (x : Point 3) (i : Fin 3) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := x) (y := EuclideanSpace.single i 1)
  rw [EuclideanSpace.inner_single_right] at h
  change 1 * (gradient f x) i = _ at h
  rwa [one_mul] at h

private theorem divergence_continuous {G : Point 3 → Point 3} (hG : ContDiff ℝ 1 G) :
    Continuous (divergence G) := by
  unfold divergence
  apply continuous_finset_sum
  intro i hi
  have h : ContDiff ℝ 1 (fun y => G y i) := ((EuclideanSpace.proj i : Point 3 →L[ℝ] ℝ).contDiff.comp hG)
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem divergence_compact {G : Point 3 → Point 3} (hG : HasCompactSupport G) :
    HasCompactSupport (divergence G) := by
  apply hG.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra! hs
  apply hx
  unfold divergence
  apply Finset.sum_eq_zero
  intro i hi
  have hh : x ∉ tsupport (fun y => G y i) := by
    intro hz
    apply hs
    exact (closure_mono (show Function.support (fun y => G y i) ⊆ Function.support G by
      intro y hy
      by_contra hn
      exact hy (by simp [Function.notMem_support.mp hn]))) hz
  rw [image_eq_zero_of_notMem_tsupport (fun hy => hh (tsupport_fderiv_subset ℝ hy)),
    ContinuousLinearMap.zero_apply]

private theorem gradient_contDiff {f : Point 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  (InnerProductSpace.toDual ℝ (Point 3)).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (by simp))

private theorem gradient_compact {f : Point 3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  apply hf.of_isClosed_subset isClosed_closure
  apply Subset.trans _ (tsupport_fderiv_subset (𝕜 := ℝ))
  apply closure_mono
  intro x hx
  contrapose! hx
  simp [Function.mem_support, gradient, Function.notMem_support.mp hx]

private theorem divergence_ibp_smooth {f : Point 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {G : Point 3 → Point 3} (hG : ContDiff ℝ 1 G) :
    (∫ x, inner ℝ (gradient f x) (G x) ∂volume) = -(∫ x, f x * divergence G x ∂volume) := by
  let e (i : Fin 3) : Point 3 := EuclideanSpace.single i 1
  let Gc (i : Fin 3) (x : Point 3) : ℝ := G x i
  have hGc (i : Fin 3) : ContDiff ℝ 1 (Gc i) := ((EuclideanSpace.proj i : Point 3 →L[ℝ] ℝ).contDiff.comp hG)
  have hf₁ (i : Fin 3) : Continuous (fun x => fderiv ℝ f x (e i)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hf₂ (i : Fin 3) : HasCompactSupport (fun x => fderiv ℝ f x (e i)) :=
    (hfc.fderiv ℝ).comp_left (g := fun A : Point 3 →L[ℝ] ℝ => A (e i)) (by simp)
  have hI₁ (i : Fin 3) : Integrable (fun x => fderiv ℝ f x (e i) * Gc i x) volume :=
    ((hf₁ i).mul (hGc i).continuous).integrable_of_hasCompactSupport ((hf₂ i).mul_right)
  have hI₂ (i : Fin 3) : Integrable (fun x => f x * fderiv ℝ (Gc i) x (e i)) volume :=
    (hf.continuous.mul (((hGc i).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hfc.mul_right
  have hI₃ (i : Fin 3) : Integrable (fun x => f x * Gc i x) volume :=
    (hf.continuous.mul (hGc i).continuous).integrable_of_hasCompactSupport hfc.mul_right
  have hip (i : Fin 3) : (∫ x, fderiv ℝ f x (e i) * Gc i x ∂volume) =
      -(∫ x, f x * fderiv ℝ (Gc i) x (e i) ∂volume) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e i)
      (hI₁ i) (hI₂ i) (hI₃ i) (fun x _ => hf.differentiable (by simp) x)
      (fun x _ => (hGc i).differentiable (by simp) x)
    linarith
  have hsum₁ (x : Point 3) : inner ℝ (gradient f x) (G x) =
      ∑ i : Fin 3, fderiv ℝ f x (e i) * Gc i x := by
    rw [PiLp.inner_apply]
    simp [gradient_coord, e, Gc, Real.inner_apply, mul_comm]
  have hsum₂ (x : Point 3) : f x * divergence G x =
      ∑ i : Fin 3, f x * fderiv ℝ (Gc i) x (e i) := by
    rw [divergence, Finset.mul_sum]
  simp_rw [hsum₁, hsum₂]
  rw [integral_finset_sum _ (fun i _ => hI₁ i), integral_finset_sum _ (fun i _ => hI₂ i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hip i)

private theorem divergence_ibp {v : SobolevPair 3} (hv : v ∈ graph 3 univ)
    {G : Point 3 → Point 3} (hG : ContDiff ℝ 1 G)
    {g : Lp (Point 3) 2 (volume : Measure (Point 3))}
    {d : Lp ℝ 2 (volume : Measure (Point 3))}
    (hg : g =ᵐ[volume] G) (hd : d =ᵐ[volume] divergence G) :
    inner ℝ v.2 g = -inner ℝ v.1 d := by
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp hv
  have h₁ : Continuous (fun w : SobolevPair 3 => inner ℝ w.2 g) :=
    continuous_snd.inner continuous_const
  have h₂ : Continuous (fun w : SobolevPair 3 => -inner ℝ w.1 d) :=
    (continuous_fst.inner continuous_const).neg
  apply (isClosed_eq h₁ h₂).mem_of_tendsto ht
  apply Eventually.of_forall
  intro n
  obtain ⟨f, hf, hfc, -, h₃, h₄⟩ := ha n
  change inner ℝ (a n).2 g = -inner ℝ (a n).1 d
  rw [L2.inner_def, L2.inner_def]
  rw [integral_congr_ae (show (fun x => inner ℝ ((a n).2 x) (g x)) =ᵐ[volume]
        fun x => inner ℝ (gradient f x) (G x) by
      filter_upwards [h₄, hg] with x hx hy
      rw [hx, hy]),
    integral_congr_ae (show (fun x => inner ℝ ((a n).1 x) (d x)) =ᵐ[volume]
        fun x => f x * divergence G x by
      filter_upwards [h₃, hd] with x hx hy
      rw [hx, hy, Real.inner_apply, mul_comm])]
  exact divergence_ibp_smooth hf hfc hG

private theorem smooth_test_integral {a : SobolevPair 3} (ha : a ∈ smoothPairs 3 univ) :
    ∃ b : Point 3 → ℝ, Continuous b ∧ HasCompactSupport b ∧
      ∀ v ∈ graph 3 univ, Integrable (fun x => v.1 x * b x) volume ∧
        sobolevInner v a = ∫ x, v.1 x * b x ∂volume := by
  obtain ⟨f, hf, hfc, -, h₁, h₂⟩ := ha
  have hG : ContDiff ℝ 1 (gradient f) := (gradient_contDiff hf).of_le (by simp)
  have hD := divergence_continuous hG
  have hDc := divergence_compact (gradient_compact hfc)
  have hd := hD.memLp_of_hasCompactSupport hDc (p := 2) (μ := (volume : Measure (Point 3)))
  let d := hd.toLp _
  have hda : d =ᵐ[volume] divergence (gradient f) := MemLp.coeFn_toLp _
  let b : Point 3 → ℝ := f - divergence (gradient f)
  refine ⟨b, hf.continuous.sub hD, hfc.sub hDc, ?_⟩
  intro v hv
  have hb : (a.1 - d : Lp ℝ 2 (volume : Measure (Point 3))) =ᵐ[volume] b :=
    (Lp.coeFn_sub _ _).trans (h₁.sub hda)
  have hi : (fun x => inner ℝ (v.1 x) ((a.1 - d : Lp ℝ 2 (volume : Measure (Point 3))) x)) =ᵐ[volume]
      fun x => v.1 x * b x := by
    filter_upwards [hb] with x hx
    rw [hx, Real.inner_apply, mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr hi, ?_⟩
  rw [sobolevInner, divergence_ibp hv hG h₂ hda, ← sub_eq_add_neg, ← inner_sub_right, L2.inner_def]
  exact integral_congr_ae hi

private theorem smooth_whole_pair {f : Point 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp (gradient f) 2 volume) :
    ∃ v ∈ graph 3 univ, v.1 =ᵐ[volume] f ∧ v.2 =ᵐ[volume] gradient f := by
  let v : SobolevPair 3 := (hf₂.toLp f, hg₂.toLp (gradient f))
  have hv₁ : v.1 =ᵐ[volume] f := hf₂.coeFn_toLp
  have hv₂ : v.2 =ᵐ[volume] gradient f := hg₂.coeFn_toLp
  obtain ⟨b, C, hb, hs, hB, hC, hr, hlim, hg⟩ := radial_cutoffs
  have hc (n : ℕ) : HasCompactSupport (b n) :=
    (isCompact_closedBall 0 ((n : ℝ) + 1)).of_isClosed_subset isClosed_closure
      ((hs n).trans Metric.ball_subset_closedBall)
  choose z hz hz₁ hz₂ using fun n => smoothPair_exists (fun x => b n x * f x)
    ((hb n).mul hf) (hc n).mul_right (subset_univ _)
  refine ⟨v, ?_, hv₁, hv₂⟩
  apply (isClosed_closure : IsClosed (graph 3 univ : Set (SobolevPair 3))).mem_of_tendsto
    (cutoff_tendsto v z b C hB hC hlim hg ?_ ?_) (Eventually.of_forall fun n => subset_closure (hz n))
  · intro n
    filter_upwards [hz₁ n, hv₁] with x hx hy
    rw [hx, hy]
  · intro n
    filter_upwards [hz₂ n, hv₁, hv₂] with x hx hy hz'
    rw [hx, hy, hz', gradient_real_mul ((hb n).differentiable (by simp) x)
      (hf.differentiable (by simp) x)]

private theorem gaussian_profile (A : Point 3) :
    let f : Point 3 → ℝ := fun x => Real.exp (-‖x + A‖ ^ 2)
    ContDiff ℝ ∞ f ∧
      (∀ x, gradient f x = (-2 * f x) • (x + A)) ∧
      (∀ x, divergence (gradient f) x = (4 * ‖x + A‖ ^ 2 - 6) * f x) := by
  let f : Point 3 → ℝ := fun x => Real.exp (-‖x + A‖ ^ 2)
  have hf : ContDiff ℝ ∞ f := ((contDiff_id.add contDiff_const).norm_sq ℝ).neg.exp
  have hF (x : Point 3) : HasFDerivAt f ((-2 * f x) • innerSL ℝ (x + A)) x := by
    have h := (((hasStrictFDerivAt_norm_sq (x + A)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const A))).neg.exp
    have he : (-2 * f x) • innerSL ℝ (x + A) =
        f x • (-(2 • innerSL ℝ (x + A))) := by
      ext y
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul]
      ring
    rw [he]
    simp only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, Pi.neg_apply] at h
    exact h
  have hG (x : Point 3) : gradient f x = (-2 * f x) • (x + A) := by
    rw [gradient, (hF x).fderiv, map_smul]
    have h : (InnerProductSpace.toDual ℝ (Point 3) (x + A)) = innerSL ℝ (x + A) := rfl
    rw [← h, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨hf, hG, fun x => ?_⟩
  have hD (i : Fin 3) :
      fderiv ℝ (fun y => gradient f y i) x (EuclideanSpace.single i 1) =
        4 * (x + A) i ^ 2 * f x - 2 * f x := by
    have hEq : (fun y => gradient f y i) = fun y => (-2 * f y) * (y + A) i := by
      funext y
      rw [hG]
      rfl
    rw [hEq]
    let L : Point 3 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : HasFDerivAt (fun y : Point 3 => (y + A) i)
        L x := by
      change HasFDerivAt (fun y => L (y + A)) L x
      simpa only [← L.map_add] using (L.hasFDerivAt (x := x)).add_const (L A)
    let F : Point 3 → ℝ := (fun y => -2 * f y) * (fun y => (y + A) i)
    change fderiv ℝ F x (EuclideanSpace.single i 1) = _
    rw [(((hF x).const_mul (-2)).mul hc).fderiv]
    have hL : L (EuclideanSpace.single i 1) = 1 := by simp [L]
    simp [hL, ContinuousLinearMap.comp_apply, EuclideanSpace.inner_single_right]
    <;> ring
  change divergence (gradient f) x = (4 * ‖x + A‖ ^ 2 - 6) * f x
  simp only [divergence, hD, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum, Finset.sum_mul]
  rw [sub_mul, Finset.sum_mul]
  ring

private theorem gaussian_memLp (A : Point 3) {E : Type*} [NormedAddCommGroup E]
    {f : Point 3 → E} (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x + A‖ ^ 2) * Real.exp (-‖x + A‖ ^ 2)) :
    MemLp f 2 volume := by
  let g : Point 3 → ℝ := fun x => 4 * C * (1 + ‖x‖ ^ 2)⁻¹
  have hg : MemLp g 2 volume := by
    have hI : Integrable (fun x : Point 3 => (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ))) volume :=
      by
        have H := integrable_rpow_neg_one_add_norm_sq (E := Point 3)
          (μ := (volume : Measure (Point 3))) (r := 4) (by simp <;> norm_num)
        rw [show -(4 : ℝ) / 2 = -2 by norm_num] at H
        exact H
    apply (memLp_two_iff_integrable_sq (show Continuous g by
      exact continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).inv₀
        (fun x => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖))))).aestronglyMeasurable).mpr
    apply (hI.const_mul ((4 * C)^2)).congr
    apply Eventually.of_forall
    intro x
    simp only [g, mul_pow, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2),
      Real.rpow_ofNat, inv_pow]
  have hs : MemLp (fun x : Point 3 => g (x + A)) 2 volume :=
    hg.comp_measurePreserving (measurePreserving_add_right volume A)
  apply hs.mono' hf.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  let s := ‖x + A‖ ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : 0 < 1 + s := by linarith
  have h₀ : (1 + s) ^ 2 / 4 ≤ Real.exp s := by
    have h := Real.add_one_le_exp (s / 2)
    rw [show s = s / 2 + s / 2 by ring, Real.exp_add]
    nlinarith [mul_le_mul h h (by positivity : 0 ≤ s / 2 + 1) (Real.exp_pos (s / 2)).le]
  calc
    ‖f x‖ ≤ C * (1 + s) * Real.exp (-s) := hb x
    _ ≤ C * (1 + s) * (4 / (1 + s) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hs1.le)
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos s) (by positivity)]
      linarith
    _ = g (x + A) := by
      rw [show g (x + A) = 4 * C * (1 + s)⁻¹ by rfl]
      field_simp
      <;> ring

private theorem shifted_test :
    ∃ φ ∈ graph 3 univ, Axial φ ∧ (∀ᵐ x ∂volume, 0 ≤ φ.1 x) ∧
      ∃ k : Point 3 → ℝ, Continuous k ∧ (∀ x, 0 ≤ height x → 0 < k x) ∧
        ∀ v ∈ graph 3 univ, Integrable (fun x => v.1 x * k x) volume ∧
          sobolevInner v φ = -(∫ x, v.1 x * k x ∂volume) := by
  let A : Point 3 := (2 : ℝ) • axis 3
  let f : Point 3 → ℝ := fun x => Real.exp (-‖x + A‖ ^ 2)
  obtain ⟨hf, hG, hD⟩ := gaussian_profile A
  change ContDiff ℝ ∞ f at hf
  change (∀ x, gradient f x = (-2 * f x) • (x + A)) at hG
  change (∀ x, divergence (gradient f) x = (4 * ‖x + A‖ ^ 2 - 6) * f x) at hD
  have hfp (x : Point 3) : 0 < f x := Real.exp_pos _
  have hG' := gradient_contDiff hf
  have hD' := divergence_continuous (hG'.of_le (by simp))
  have hfl : MemLp f 2 volume := by
    apply gaussian_memLp A hf.continuous 1 (by norm_num)
    intro x
    rw [Real.norm_of_nonneg (hfp x).le]
    change f x ≤ 1 * (1 + ‖x + A‖ ^ 2) * f x
    nlinarith [mul_nonneg (sq_nonneg ‖x + A‖) (hfp x).le]
  have hgl : MemLp (gradient f) 2 volume := by
    apply gaussian_memLp A hG'.continuous 2 (by norm_num)
    intro x
    rw [hG, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hfp x)]
    change |-2| * f x * ‖x + A‖ ≤ 2 * (1 + ‖x + A‖ ^ 2) * f x
    norm_num
    have hn : ‖x + A‖ ≤ 1 + ‖x + A‖ ^ 2 := by nlinarith [sq_nonneg (‖x + A‖ - 1)]
    nlinarith [mul_le_mul_of_nonneg_right hn (hfp x).le]
  have hdl : MemLp (divergence (gradient f)) 2 volume := by
    apply gaussian_memLp A hD' 6 (by norm_num)
    intro x
    rw [hD, Real.norm_eq_abs, abs_mul, abs_of_pos (hfp x)]
    change |4 * ‖x + A‖ ^ 2 - 6| * f x ≤ 6 * (1 + ‖x + A‖ ^ 2) * f x
    apply mul_le_mul_of_nonneg_right _ (hfp x).le
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖x + A‖], by nlinarith [sq_nonneg ‖x + A‖]⟩
  obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := smooth_whole_pair hf hfl hgl
  let d := hdl.toLp _
  have hd : d =ᵐ[volume] divergence (gradient f) := hdl.coeFn_toLp
  let k : Point 3 → ℝ := divergence (gradient f) - f
  refine ⟨φ, hφ, ?_, hφ₁.mono (fun x hx => hx.symm ▸ (hfp x).le),
    k, hD'.sub hf.continuous, ?_, ?_⟩
  · intro τ hτ
    filter_upwards [hφ₁, τ.measurePreserving.quasiMeasurePreserving.ae hφ₁] with x hx hy
    change φ.1 (τ x) = f (τ x) at hy
    change φ.1 (τ x) = φ.1 x
    rw [hx, hy]
    have he : τ (x + A) = τ x + A := by simp [A, map_add, map_smul, hτ]
    simp only [f, ← he, τ.norm_map]
  · intro x hx
    have hh : height (x + A) = height x + 2 := by
      simp only [height, inner_add_right, A, inner_smul_right, real_inner_self_eq_norm_sq, norm_axis]
      ring
    have hn : 2 ≤ ‖x + A‖ := by
      have h := abs_height_le (x + A)
      rw [hh, abs_of_nonneg (by linarith)] at h
      linarith
    change 0 < divergence (gradient f) x - f x
    rw [hD]
    have hpos : 0 < 4 * ‖x + A‖ ^ 2 - 7 := by nlinarith
    linarith [mul_pos hpos (hfp x)]
  · intro v hv
    have hem : ((d - φ.1 : Lp ℝ 2 (volume : Measure (Point 3))) : Point 3 → ℝ) =ᵐ[volume] k :=
      (Lp.coeFn_sub _ _).trans (hd.sub hφ₁)
    have hei : (fun x => inner ℝ (v.1 x) ((d - φ.1 : Lp ℝ 2 (volume : Measure (Point 3))) x)) =ᵐ[volume]
        fun x => v.1 x * k x := by
      filter_upwards [hem] with x hx
      rw [hx, Real.inner_apply, mul_comm]
    refine ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr hei, ?_⟩
    rw [sobolevInner, divergence_ibp hv (hG'.of_le (by simp)) hφ₂ hd, ← sub_eq_add_neg, ← neg_sub,
      ← inner_sub_right, L2.inner_def, integral_congr_ae hei]

private theorem axial_add_smul {v w : SobolevPair 3} (hv : Axial v) (hw : Axial w) (a : ℝ) :
    Axial (v + a • w) := by
  intro τ hτ
  have hLp : (v + a • w : SobolevPair 3).1 =ᵐ[volume] fun x => v.1 x + a * w.1 x :=
    (Lp.coeFn_add v.1 (a • w.1)).trans (EventuallyEq.rfl.add (Lp.coeFn_smul a w.1))
  filter_upwards [hLp, τ.measurePreserving.quasiMeasurePreserving.ae hLp, hv τ hτ, hw τ hτ]
    with x hx hy h₁ h₂
  change (v + a • w : SobolevPair 3).1 (τ x) = _ at hy
  change v.1 (τ x) = v.1 x at h₁
  change w.1 (τ x) = w.1 x at h₂
  change (v + a • w : SobolevPair 3).1 (τ x) = (v + a • w : SobolevPair 3).1 x
  rw [hy, hx, h₁, h₂]

private theorem scalar_abs_pair {v : SobolevPair 3} (hv : v ∈ graph 3 univ) :
    ∃ w ∈ graph 3 univ, q w ≤ q v ∧ w.1 =ᵐ[volume] fun x => |v.1 x| := by
  have hf' := (Lp.memLp v.1).norm
  let f := hf'.toLp _
  have hf : (f : Point 3 → ℝ) =ᵐ[volume] fun x => |v.1 x| := by
    filter_upwards [hf'.coeFn_toLp] with x hx
    exact hx.trans (Real.norm_eq_abs _)
  by_cases hq : q v = 0
  · have hvz := q_eq_zero v |>.mp hq
    refine ⟨0, (graph 3 univ).zero_mem, by simp [hq, q_eq], ?_⟩
    subst v
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Point 3))] with x hx
    change (0 : Lp ℝ 2 (volume : Measure (Point 3))) x = |(0 : Lp ℝ 2 (volume : Measure (Point 3))) x|
    rw [hx]
    exact (abs_zero : |(0 : ℝ)| = 0).symm
  have hsm (a : SobolevPair 3) (ha : a ∈ smoothPairs 3 univ) :
      ∃ b ∈ graph 3 univ, q b ≤ q a ∧ b.1 =ᵐ[volume] fun x => |a.1 x| := by
    by_cases hqa : q a = 0
    · have haz := q_eq_zero a |>.mp hqa
      refine ⟨0, (graph 3 univ).zero_mem, by simp [hqa, q_eq], ?_⟩
      subst a
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Point 3))] with x hx
      change (0 : Lp ℝ 2 (volume : Measure (Point 3))) x = |(0 : Lp ℝ 2 (volume : Measure (Point 3))) x|
      rw [hx]
      exact (abs_zero : |(0 : ℝ)| = 0).symm
    obtain ⟨g, hg, hgc, -, ha₁, ha₂⟩ := ha
    let e (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
    let F (n : ℕ) (t : ℝ) : ℝ := Real.sqrt (t ^ 2 + e n ^ 2) - e n
    have hF (n : ℕ) : ContDiff ℝ ∞ (F n) :=
      (((contDiff_id.pow 2).add contDiff_const).sqrt
        (fun t => (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos (he n))).ne')).sub contDiff_const
    have hder (n : ℕ) (t : ℝ) : HasDerivAt (F n) (t / Real.sqrt (t ^ 2 + e n ^ 2)) t := by
      have h := (((hasDerivAt_id t).pow 2).add_const (e n ^ 2)).sqrt
        ((add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos (he n))).ne')
      convert h.sub_const (e n) using 1
      all_goals first | rfl | (simp only [Nat.cast_ofNat, pow_one, mul_one, id_eq, Pi.pow_apply, Nat.reduceSub]; field_simp <;> ring)
    have hF0 (n : ℕ) : F n 0 = 0 := by simp [F, Real.sqrt_sq (he n).le]
    have hFnon (n : ℕ) (t : ℝ) : 0 ≤ F n t := by
      dsimp [F]
      rw [sub_nonneg]
      calc
        e n = Real.sqrt (e n ^ 2) := (Real.sqrt_sq (he n).le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg t))
    have hFbound (n : ℕ) (t : ℝ) : F n t ≤ |t| := by
      dsimp [F]
      apply sub_le_iff_le_add.mpr
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [mul_nonneg (abs_nonneg t) (he n).le, sq_abs t]⟩
    have hd (n : ℕ) (t : ℝ) : |t / Real.sqrt (t ^ 2 + e n ^ 2)| ≤ 1 := by
      have hpos : 0 < Real.sqrt (t ^ 2 + e n ^ 2) :=
        Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos (he n)))
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hc (n : ℕ) : HasCompactSupport (F n ∘ g) := hgc.comp_left (hF0 n)
    choose b hb hb₁ hb₂ using fun n => smoothPair_exists (F n ∘ g) ((hF n).comp hg) (hc n) (subset_univ _)
    have hin (n : ℕ) : b n ∈ graph 3 univ := subset_closure (hb n)
    have hq' (n : ℕ) : q (b n) ≤ q a := by
      have H₁ : ‖(b n).1‖ ≤ ‖a.1‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [hb₁ n, ha₁] with x hx hy
        rw [hx, hy]
        exact (Real.norm_of_nonneg (hFnon n (g x))).trans_le (hFbound n (g x))
      have H₂ : ‖(b n).2‖ ≤ ‖a.2‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [hb₂ n, ha₂] with x hx hy
        rw [hx, hy, gradient, ((hder n (g x)).comp_hasFDerivAt x
          ((hg.differentiable (by simp) x).hasFDerivAt)).fderiv, map_smul]
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hd n (g x))
      simp only [q_eq]
      gcongr
    have habs := (Lp.memLp a.1).norm
    let c := habs.toLp _
    have hc₁ : (c : Point 3 → ℝ) =ᵐ[volume] fun x => |g x| := by
      filter_upwards [habs.coeFn_toLp, ha₁] with x hx hy
      exact hx.trans (by rw [hy, Real.norm_eq_abs])
    have ht : Tendsto (fun n => (b n).1) atTop (𝓝 c) := by
      apply lp2_of_dominated_limit _ _ (fun x => 2 * ‖a.1 x‖)
        ((Lp.memLp a.1).norm.const_smul (2 : ℝ))
      · intro n
        filter_upwards [hb₁ n, hc₁, ha₁] with x hx hy hz
        rw [hx, hy, hz]
        change ‖F n (g x) - |g x|‖ ≤ ‖2 * ‖g x‖‖
        rw [Real.norm_of_nonneg (show 0 ≤ 2 * ‖g x‖ by positivity), Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hFbound n (g x)))]
        rw [Real.norm_eq_abs (g x)]
        linarith [hFnon n (g x), abs_nonneg (g x)]
      · filter_upwards [ae_all_iff.mpr hb₁, hc₁] with x hx hy
        simp only [hx, hy, Function.comp_apply]
        have hE : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
        have h := ((tendsto_const_nhds (x := g x ^ 2)).add (hE.pow 2)).sqrt.sub hE
        simpa [F, Real.sqrt_sq_eq_abs] using h
    obtain ⟨d, hd, hq', heq⟩ := first_sublevel_limit
      (isClosed_closure : IsClosed (graph 3 univ : Set (SobolevPair 3))) b hin
      (lt_of_le_of_ne (q_nonneg a) (Ne.symm hqa)) tendsto_const_nhds hq' ht
    exact ⟨d, hd, hq', heq ▸ (hc₁.trans (ha₁.fun_comp abs).symm)⟩
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp hv
  choose b hb hq' hb₁ using fun n => hsm (a n) (ha n)
  have ht₁ : Tendsto (fun n => (b n).1) atTop (𝓝 f) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _)
      (g := fun n => ‖(a n).1 - v.1‖) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_fst.tendsto v).comp ht))
    intro n
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (b n).1 f, Lp.coeFn_sub (a n).1 v.1, hb₁ n, hf] with x h₁ h₂ h₃ h₄
    change ((b n).1 - f) x = (b n).1 x - f x at h₁
    change ((a n).1 - v.1) x = (a n).1 x - v.1 x at h₂
    rw [h₁, h₂, h₃, h₄]
    exact abs_abs_sub_abs_le_abs_sub _ _
  obtain ⟨w, hw, hqw, heq⟩ := first_sublevel_limit
    (isClosed_closure : IsClosed (graph 3 univ : Set (SobolevPair 3))) b hb
    (lt_of_le_of_ne (q_nonneg v) (Ne.symm hq)) ((q_continuous.tendsto v).comp ht) hq' ht₁
  exact ⟨w, hw, hqw, heq ▸ hf⟩

private theorem pull_smooth_univ (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) {u : SobolevPair 3}
    (hu : u ∈ smoothPairs 3 univ) : pull τ 0 u ∈ smoothPairs 3 univ := by
  obtain ⟨f, hf, hc, -, h₁, h₂⟩ := hu
  let g : Point 3 → ℝ := f ∘ τ
  refine ⟨g, hf.comp τ.toContinuousLinearEquiv.toContinuousLinearMap.contDiff,
    hc.comp_homeomorph τ.toHomeomorph, subset_univ _, (pull_first τ 0 u).trans ?_,
    (pull_second τ 0 u).trans ?_⟩
  · change (fun x => u.1 (τ x + 0)) =ᵐ[volume] (fun x => f (τ x))
    filter_upwards [τ.measurePreserving.quasiMeasurePreserving.ae h₁] with x hx
    change u.1 (τ x) = f (τ x) at hx
    simpa only [add_zero] using hx
  · have h := τ.measurePreserving.quasiMeasurePreserving.ae h₂
    filter_upwards [h] with x hx
    change τ.symm (u.2 (τ x + 0)) = gradient (fun y => f (τ y)) x
    change u.2 (τ x) = gradient f (τ x) at hx
    simpa only [add_zero, hx] using (gradient_affine τ 0 (hf.differentiable (by simp)) x).symm

private theorem pull_univ (τ : Point 3 ≃ₗᵢ[ℝ] Point 3) {u : SobolevPair 3}
    (hu : u ∈ graph 3 univ) : pull τ 0 u ∈ graph 3 univ :=
  map_mem_closure (continuous_pull τ 0) hu (fun _ h => pull_smooth_univ τ h)

private noncomputable def oddPart (u : SobolevPair 3) : SobolevPair 3 :=
  (1 / 2 : ℝ) • (u - pull flip 0 u)

private theorem continuous_oddPart : Continuous oddPart := by
  unfold oddPart
  exact (continuous_id.sub (continuous_pull flip 0)).const_smul (1 / 2 : ℝ)

private theorem oddPart_first (u : SobolevPair 3) :
    (oddPart u).1 =ᵐ[volume] fun x => (u.1 x - u.1 (flip x)) / 2 := by
  unfold oddPart
  change (↑↑((1 / 2 : ℝ) • (u.1 - (pull flip 0 u).1))) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (u.1 - (pull flip 0 u).1),
    Lp.coeFn_sub u.1 (pull flip 0 u).1, pull_first flip 0 u] with x hx hy hz
  change ((1 / 2 : ℝ) • (u.1 - (pull flip 0 u).1)) x = _
  rw [hx, Pi.smul_apply, hy, Pi.sub_apply, hz, add_zero, smul_eq_mul]
  ring

private theorem q_oddPart (u : SobolevPair 3) : q (oddPart u) ≤ q u := by
  rw [oddPart, q_smul]
  have he : q (u + pull flip 0 u) + q (u - pull flip 0 u) = 4 * q u := by
    rw [show u + pull flip 0 u = u + (1 : ℝ) • pull flip 0 u by simp,
      show u - pull flip 0 u = u + (-1 : ℝ) • pull flip 0 u by simp [sub_eq_add_neg],
      q_add_smul, q_add_smul, q_pull]
    ring
  nlinarith [q_nonneg (u + pull flip 0 u)]

private theorem oddPart_smooth (u : SobolevPair 3) (hu : u ∈ smoothPairs 3 univ) :
    ∃ f : Point 3 → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x, f (flip x) = -f x) ∧ (oddPart u).1 =ᵐ[volume] f ∧
      (oddPart u).2 =ᵐ[volume] gradient f := by
  have hv : oddPart u ∈ smoothPairs 3 univ :=
    (smoothPairs 3 univ).smul_mem _ ((smoothPairs 3 univ).sub_mem hu (pull_smooth_univ flip hu))
  obtain ⟨f, hf, hc, -, h₁, h₂⟩ := hv
  have H : (fun x => f (flip x)) =ᵐ[volume] (fun x => -f x) := by
    filter_upwards [h₁, oddPart_first u,
      flip.measurePreserving.quasiMeasurePreserving.ae h₁,
      flip.measurePreserving.quasiMeasurePreserving.ae (oddPart_first u)] with x h₁x hx h₁y hy
    change (oddPart u).1 (flip x) = f (flip x) at h₁y
    change (oddPart u).1 (flip x) = (u.1 (flip x) - u.1 (flip (flip x))) / 2 at hy
    rw [← h₁y, hy, flip_flip, ← h₁x, hx]
    ring
  exact ⟨f, hf, hc, congrFun (Measure.eq_of_ae_eq H
    (hf.continuous.comp flip.continuous) hf.continuous.neg), h₁, h₂⟩

private def upper : Set (Point 3) := {x | 0 < height x}

private theorem measurable_upper : MeasurableSet upper :=
  measurableSet_lt continuous_const.measurable (innerSL ℝ (axis 3)).continuous.measurable

private noncomputable def truncate {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 (volume : Measure (Point 3))) : Lp E 2 (volume : Measure (Point 3)) :=
  ((Lp.memLp u).indicator measurable_upper).toLp _

private theorem truncate_ae {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 (volume : Measure (Point 3))) : truncate u =ᵐ[volume] upper.indicator u :=
  MemLp.coeFn_toLp _

private theorem truncate_continuous {E : Type*} [NormedAddCommGroup E] :
    Continuous (@truncate E _) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (truncate a) (truncate b), Lp.coeFn_sub a b,
    truncate_ae a, truncate_ae b] with x h₁ h₂ h₃ h₄
  change (truncate a - truncate b) x = truncate a x - truncate b x at h₁
  change (a - b) x = a x - b x at h₂
  rw [h₁, h₂, h₃, h₄]
  by_cases hx : x ∈ upper <;> simp [hx]

private noncomputable def upperPair (u : SobolevPair 3) : SobolevPair 3 :=
  (truncate u.1, truncate u.2)

private theorem continuous_upperPair : Continuous upperPair :=
  (truncate_continuous.comp continuous_fst).prodMk (truncate_continuous.comp continuous_snd)

private theorem transition_deriv_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx | hx
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds hx).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
    rw [h.deriv_eq, deriv_const]
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds hx).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
    rw [h.deriv_eq, deriv_const]

private theorem transition_deriv_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖deriv Real.smoothTransition x‖ ≤ D := by
  have h : Continuous (fun x => ‖deriv Real.smoothTransition x‖) :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).continuous_deriv
      (by simp)).norm
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image h).bddAbove
  refine ⟨max 0 D, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact (hD ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · rw [transition_deriv_zero (by
      rcases lt_or_ge x 0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (lt_of_not_ge fun h₁ => hx ⟨hh, h₁⟩)), norm_zero]
    exact le_max_left _ _

private theorem smooth_odd_upper {u : SobolevPair 3} (f : Point 3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ho : ∀ x, f (flip x) = -f x)
    (h₁ : u.1 =ᵐ[volume] f) (h₂ : u.2 =ᵐ[volume] gradient f) :
    upperPair u ∈ graph 3 univ := by
  let P := innerSL ℝ (axis 3)
  let U := upperPair u
  obtain ⟨D, hD, hDa⟩ := transition_deriv_bound
  have hPb : ‖P‖ ≤ 1 := by simp [P, norm_axis]
  have hlip : ∃ L : ℝ≥0, LipschitzWith L f := by
    have hC := (hf.continuous_fderiv (by simp)).nnnorm
    obtain ⟨B, hB⟩ := (hc.image hC).bddAbove
    refine ⟨B, lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact hB ⟨x, hx, rfl⟩
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h)),
        nnnorm_zero]
      exact zero_le
  obtain ⟨L, hL⟩ := hlip
  have hvan (x : Point 3) : |f x| ≤ (L : ℝ) * |height x| := by
    let y := x - height x • axis 3
    have hy : height y = 0 := by
      simp [y, height, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_axis]
    have hyf : f y = 0 := by
      have hyy : flip y = y := by simp [flip_apply, hy]
      have h := ho y
      rw [hyy] at h
      linarith
    have hx := hL.dist_le_mul x y
    rw [Real.dist_eq, hyf, sub_zero, dist_eq_norm] at hx
    simpa [y, norm_smul, norm_axis, Real.norm_eq_abs] using hx
  let a (n : ℕ) : ℝ := (n : ℝ) + 1
  have hap (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  let b (n : ℕ) (x : Point 3) : ℝ := Real.smoothTransition (a n * height x - 1)
  have hb (n : ℕ) : ContDiff ℝ ∞ (b n) := by
    have hP : ContDiff ℝ ∞ (fun x : Point 3 => height x) := P.contDiff
    have he : ContDiff ℝ ∞ (fun x => a n * height x - 1) :=
      (contDiff_const.mul hP).sub contDiff_const
    exact Real.smoothTransition.contDiff.comp he
  have hgb (n : ℕ) (x : Point 3) :
      gradient (b n) x = (deriv Real.smoothTransition (a n * height x - 1) * a n) • axis 3 := by
    have hlin : HasFDerivAt (fun x => a n * height x - 1) (a n • P) x := by
      exact ((P.hasFDerivAt (x := x)).const_mul (a n)).sub_const 1
    have hd : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable (by simp)
    have H := (hd (a n * height x - 1)).hasDerivAt.comp_hasFDerivAt x hlin
    change gradient (Real.smoothTransition ∘ fun y => a n * height y - 1) x = _
    rw [gradient, H.fderiv, map_smul, map_smul, smul_smul]
    congr 1
    exact (InnerProductSpace.toDual ℝ (Point 3)).symm_apply_apply (axis 3)
  have hr (n : ℕ) (x : Point 3) : ‖f x • gradient (b n) x‖ ≤ 2 * (L : ℝ) * D := by
    rw [hgb, norm_smul, norm_smul, norm_mul, norm_axis, mul_one, Real.norm_eq_abs (a n), abs_of_pos (hap n)]
    by_cases H : a n * height x - 1 ∈ Set.Icc (0 : ℝ) 1
    · have hx : 0 < height x := by
        have h := H.1
        by_contra! hn
        have := mul_nonpos_of_nonneg_of_nonpos (hap n).le hn
        linarith
      rw [Real.norm_eq_abs (f x), mul_comm ‖deriv Real.smoothTransition _‖ (a n), ← mul_assoc]
      refine mul_le_mul ?_ (hDa _) (norm_nonneg _) (by positivity)
      have hv := mul_le_mul_of_nonneg_right (hvan x) (hap n).le
      rw [abs_of_pos hx] at hv
      have hm : a n * height x ≤ 2 := by linarith [H.2]
      calc
        |f x| * a n ≤ (L : ℝ) * |height x| * a n := by rwa [abs_of_pos hx]
        _ = (L : ℝ) * (a n * height x) := by rw [abs_of_pos hx]; ring
        _ ≤ 2 * (L : ℝ) := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hm L.coe_nonneg
    · rw [transition_deriv_zero (by
        rcases lt_or_ge (a n * height x - 1) 0 with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_not_ge (fun hh => H ⟨h, hh⟩))), norm_zero, zero_mul, mul_zero]
      positivity
  choose z hz hz₁ hz₂ using fun n => smoothPair_exists (fun x => b n x * f x)
    ((hb n).mul hf) hc.mul_left (subset_univ _)
  have hu₁ : U.1 =ᵐ[volume] upper.indicator f := by
    filter_upwards [truncate_ae u.1, h₁] with x hx hy
    change truncate u.1 x = _
    rw [hx]
    by_cases h : x ∈ upper <;> simp [h, hy]
  have hu₂ : U.2 =ᵐ[volume] upper.indicator (gradient f) := by
    filter_upwards [truncate_ae u.2, h₂] with x hx hy
    change truncate u.2 x = _
    rw [hx]
    by_cases h : x ∈ upper <;> simp [h, hy]
  have he (x : Point 3) : ∀ᶠ n in atTop,
      b n x = upper.indicator (fun _ => (1 : ℝ)) x ∧ gradient (b n) x = 0 := by
    by_cases hx : x ∈ upper
    · have hp : 0 < height x := hx
      have ha : Tendsto a atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have ht := (tendsto_atTop.mp ha (3 / height x))
      filter_upwards [ht] with n hn
      have hh : 1 < a n * height x - 1 := by linarith [(div_le_iff₀ hp).mp hn]
      refine ⟨?_, ?_⟩
      · change Real.smoothTransition (a n * height x - 1) = _
        rw [Real.smoothTransition.one_of_one_le hh.le, Set.indicator_of_mem hx]
      · rw [hgb, transition_deriv_zero (Or.inr hh), zero_mul, zero_smul]
    · have hn : height x ≤ 0 := le_of_not_gt (show ¬ 0 < height x from hx)
      apply Eventually.of_forall
      intro n
      have hh : a n * height x - 1 < 0 := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (hap n).le hn]
      refine ⟨?_, ?_⟩
      · change Real.smoothTransition (a n * height x - 1) = _
        rw [Real.smoothTransition.zero_of_nonpos hh.le, Set.indicator_of_notMem hx]
      · rw [hgb, transition_deriv_zero (Or.inl hh), zero_mul, zero_smul]
  have hnorm (n : ℕ) (x : Point 3) : ‖b n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hlim₁ : Tendsto (fun n => (z n).1) atTop (𝓝 U.1) := by
    apply lp2_of_dominated_limit _ _ (fun x => 2 * ‖u.1 x‖)
      ((Lp.memLp u.1).norm.const_smul (2 : ℝ))
    · intro n
      filter_upwards [hz₁ n, hu₁, h₁] with x hx hy hz'
      rw [hx, hy, hz', Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖f x‖)]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have h := mul_le_mul_of_nonneg_right (hnorm n x) (norm_nonneg (f x))
      have hi : ‖upper.indicator f x‖ ≤ ‖f x‖ := by
        by_cases hh : x ∈ upper
        · rw [Set.indicator_of_mem hh]
        · rw [Set.indicator_of_notMem hh, norm_zero]
          exact norm_nonneg _
      simp only [one_mul] at h
      linarith
    · filter_upwards [ae_all_iff.mpr hz₁, hu₁] with x hx hy
      apply tendsto_const_nhds.congr'
      filter_upwards [he x] with n hn
      rw [hx, hy, hn.1]
      by_cases hh : x ∈ upper <;> simp [hh]
  have hK : MemLp (fun x => (tsupport f).indicator (fun _ => 2 * (L : ℝ) * D) x) 2 volume := by
    exact memLp_indicator_const 2 isClosed_closure.measurableSet _ (Or.inr hc.measure_lt_top.ne)
  have hlim₂ : Tendsto (fun n => (z n).2) atTop (𝓝 U.2) := by
    apply lp2_of_dominated_limit _ _ (fun x => 2 * ‖u.2 x‖ +
      (tsupport f).indicator (fun _ => 2 * (L : ℝ) * D) x)
      (((Lp.memLp u.2).norm.const_smul (2 : ℝ)).add hK)
    · intro n
      filter_upwards [hz₂ n, hu₂, h₂] with x hx hy hz'
      rw [hx, hy, hz', gradient_real_mul ((hb n).differentiable (by simp) x)
        (hf.differentiable (by simp) x), Real.norm_of_nonneg]
      · refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        rw [norm_smul]
        have hx₁ := mul_le_mul_of_nonneg_right (hnorm n x) (norm_nonneg (gradient f x))
        have hx₂ : ‖f x • gradient (b n) x‖ ≤ (tsupport f).indicator (fun _ => 2 * (L : ℝ) * D) x := by
          by_cases hh : x ∈ tsupport f
          · simpa [hh] using hr n x
          · rw [Set.indicator_of_notMem hh, image_eq_zero_of_notMem_tsupport hh, zero_smul, norm_zero]
        have hgi : ‖upper.indicator (gradient f) x‖ ≤ ‖gradient f x‖ := by
          by_cases hh : x ∈ upper
          · rw [Set.indicator_of_mem hh]
          · rw [Set.indicator_of_notMem hh, norm_zero]
            exact norm_nonneg _
        linarith
      · apply add_nonneg (by positivity)
        by_cases hh : x ∈ tsupport f
        · rw [Set.indicator_of_mem hh]
          positivity
        · rw [Set.indicator_of_notMem hh]
    · filter_upwards [ae_all_iff.mpr hz₂, hu₂] with x hx hy
      apply tendsto_const_nhds.congr'
      filter_upwards [he x] with n hn
      rw [hx, hy, gradient_real_mul ((hb n).differentiable (by simp) x)
        (hf.differentiable (by simp) x), hn.1, hn.2, smul_zero, add_zero]
      by_cases hh : x ∈ upper <;> simp [hh]
  exact (isClosed_closure : IsClosed (graph 3 univ : Set (SobolevPair 3))).mem_of_tendsto
    (hlim₁.prodMk_nhds hlim₂) (Eventually.of_forall fun n => subset_closure (hz n))

private theorem oddPart_second (u : SobolevPair 3) :
    (oddPart u).2 =ᵐ[volume] fun x => (1 / 2 : ℝ) • (u.2 x - flip.symm (u.2 (flip x))) := by
  change (↑↑((1 / 2 : ℝ) • (u.2 - (pull flip 0 u).2))) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (u.2 - (pull flip 0 u).2),
    Lp.coeFn_sub u.2 (pull flip 0 u).2, pull_second flip 0 u] with x hx hy hz
  change ((1 / 2 : ℝ) • (u.2 - (pull flip 0 u).2)) x = _
  rw [hx, Pi.smul_apply, hy, Pi.sub_apply, hz, add_zero]

private theorem height_flip (x : Point 3) : height (flip x) = -height x := by
  simpa using height_map flip (Or.inr rfl) flip_axis x

private theorem nonnegative_upper_half (w : SobolevPair 3) (hw : w ∈ graph 3 univ)
    (hs : hasSymmetry w) :
    ∃ z ∈ graph 3 univ, Axial z ∧ q z ≤ q w / 2 ∧ quartic z = quartic w / 2 ∧
      z.1 =ᵐ[volume] (fun x => if 0 < height x then |w.1 x| else 0) := by
  let u := oddPart w
  let v := upperPair u
  let v' := pull flip 0 v
  have hv : v ∈ graph 3 univ := by
    obtain ⟨a, ha, hat⟩ := mem_closure_iff_seq_limit.mp hw
    apply (isClosed_closure : IsClosed (graph 3 univ : Set (SobolevPair 3))).mem_of_tendsto
      ((continuous_upperPair.comp continuous_oddPart).continuousAt.tendsto.comp hat)
    apply Eventually.of_forall
    intro n
    obtain ⟨f, hf, hc, ho, h₁, h₂⟩ := oddPart_smooth (a n) (ha n)
    exact smooth_odd_upper f hf hc ho h₁ h₂
  have hv' : v' ∈ graph 3 univ := pull_univ flip hv
  have hodd := hs flip (-1) (Or.inr rfl) flip_axis
  have hu : u.1 =ᵐ[volume] w.1 := by
    filter_upwards [oddPart_first w, hodd] with x hx hy
    change (-1 : ℝ) * w.1 (flip x) = w.1 x at hy
    rw [hx]
    linarith
  have hsym : (fun x => flip.symm (u.2 (flip x))) =ᵐ[volume] (fun x => -u.2 x) := by
    have hF (x : Point 3) : flip.symm (flip.symm x) = x := by
      have h : flip.symm x = flip x := flip.injective (by rw [flip.apply_symm_apply, flip_flip])
      rw [h]
      exact flip.symm_apply_apply x
    filter_upwards [oddPart_second w,
      flip.measurePreserving.quasiMeasurePreserving.ae (oddPart_second w)] with x hx hy
    change u.2 x = _ at hx
    change u.2 (flip x) = (1 / 2 : ℝ) • (w.2 (flip x) - flip.symm (w.2 (flip (flip x)))) at hy
    change flip.symm (u.2 (flip x)) = -u.2 x
    rw [hx, hy, flip_flip, map_smul, map_sub, hF]
    module
  have hf : (v - v').1 =ᵐ[volume] w.1 := by
    filter_upwards [truncate_ae u.1, flip.measurePreserving.quasiMeasurePreserving.ae (truncate_ae u.1),
      hu, flip.measurePreserving.quasiMeasurePreserving.ae hu, hodd, pull_first flip 0 v,
      Lp.coeFn_sub v.1 v'.1] with x a b c d hodd hq hr
    change v.1 x = _ at a
    change v.1 (flip x) = upper.indicator u.1 (flip x) at b
    change u.1 (flip x) = w.1 (flip x) at d
    change (-1 : ℝ) * w.1 (flip x) = w.1 x at hodd
    change v'.1 x = v.1 (flip x + 0) at hq
    change (v.1 - v'.1) x = _
    rw [hr, Pi.sub_apply, hq, add_zero, a, b]
    by_cases hx : 0 < height x
    · have hflip : flip x ∉ upper := by change ¬ 0 < height (flip x); rw [height_flip]; linarith
      simp [show x ∈ upper from hx, hflip, c]
    · by_cases hy : height x < 0
      · have hflip : flip x ∈ upper := by change 0 < height (flip x); rw [height_flip]; linarith
        rw [Set.indicator_of_notMem (show x ∉ upper from hx), Set.indicator_of_mem hflip, d]
        linarith
      · have hz : height x = 0 := le_antisymm (le_of_not_gt hx) (le_of_not_gt hy)
        have heq : flip x = x := by simp [flip_apply, hz]
        rw [heq] at hodd ⊢
        simp [show x ∉ upper from hx]
        linarith
  have h₂ : ‖(v - v').2‖ ≤ ‖u.2‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [truncate_ae u.2, flip.measurePreserving.quasiMeasurePreserving.ae (truncate_ae u.2),
      pull_second flip 0 v, Lp.coeFn_sub v.2 v'.2, hsym] with x a b c d h
    change v.2 x = _ at a
    change v.2 (flip x) = upper.indicator u.2 (flip x) at b
    change v'.2 x = flip.symm (v.2 (flip x + 0)) at c
    change flip.symm (u.2 (flip x)) = -u.2 x at h
    change ‖(v.2 - v'.2) x‖ ≤ _
    rw [d, Pi.sub_apply, c, add_zero, a, b]
    by_cases hx : 0 < height x
    · have hflip : flip x ∉ upper := by change ¬ 0 < height (flip x); rw [height_flip]; linarith
      simp [show x ∈ upper from hx, hflip]
    · by_cases hy : height x < 0
      · have hflip : flip x ∈ upper := by change 0 < height (flip x); rw [height_flip]; linarith
        simp [show x ∉ upper from hx, hflip, h]
      · have hflip : flip x ∉ upper := by change ¬ 0 < height (flip x); rw [height_flip]; linarith
        simp [show x ∉ upper from hx, hflip]
  have hdis : ∀ᵐ x ∂volume, (v.1 x = 0 ∧ v.2 x = 0) ∨ (v'.1 x = 0 ∧ v'.2 x = 0) := by
    filter_upwards [truncate_ae u.1, truncate_ae u.2,
      flip.measurePreserving.quasiMeasurePreserving.ae (truncate_ae u.1),
      flip.measurePreserving.quasiMeasurePreserving.ae (truncate_ae u.2),
      pull_first flip 0 v, pull_second flip 0 v] with x a b c d e f
    change v.1 x = _ at a
    change v.2 x = _ at b
    change v.1 (flip x) = upper.indicator u.1 (flip x) at c
    change v.2 (flip x) = upper.indicator u.2 (flip x) at d
    change v'.1 x = v.1 (flip x + 0) at e
    change v'.2 x = flip.symm (v.2 (flip x + 0)) at f
    by_cases hx : 0 < height x
    · have hflip : flip x ∉ upper := by change ¬ 0 < height (flip x); rw [height_flip]; linarith
      exact Or.inr ⟨by simp [e, c, hflip], by simp [f, d, hflip]⟩
    · exact Or.inl ⟨by simp [a, show x ∉ upper from hx], by simp [b, show x ∉ upper from hx]⟩
  obtain ⟨hq, hp⟩ := double_disjoint hv hv' hdis
  change q (v - v') = q v + q (pull flip 0 v) at hq
  rw [q_pull] at hq
  change quartic (v - v') = quartic v + quartic (pull flip 0 v) at hp
  rw [quartic_pull] at hp
  have hq' : q v ≤ q w / 2 := by
    have he : (v - v').1 = u.1 := Lp.ext (hf.trans hu.symm)
    have hh : q (v - v') ≤ q u := by
      rw [q_eq, q_eq, he]
      gcongr
    have H := q_oddPart w
    change q u ≤ q w at H
    linarith
  have hp' : quartic v = quartic w / 2 := by
    have he : quartic (v - v') = quartic w :=
      integral_congr_ae (hf.fun_comp (fun x : ℝ => x ^ (4 : ℕ)))
    linarith
  obtain ⟨z, hz, hzq, hzf⟩ := scalar_abs_pair hv
  have hz' : z.1 =ᵐ[volume] fun x => if 0 < height x then |w.1 x| else 0 := by
    filter_upwards [hzf, truncate_ae u.1, hu] with x a b c
    change v.1 x = _ at b
    rw [a, b]
    by_cases hx : 0 < height x <;> simp [hx, show (x ∈ upper) ↔ 0 < height x from Iff.rfl, c]
  have hzp : quartic z = quartic v := by
    apply integral_congr_ae
    filter_upwards [hzf] with x hx
    change (z.1 x)^4 = (v.1 x)^4
    rw [hx, show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  refine ⟨z, hz, ?_, hzq.trans hq', hzp.trans hp', hz'⟩
  intro τ hτ
  have H := hs τ 1 (Or.inl rfl) (by simpa using hτ)
  have hH (x : Point 3) := height_map τ (Or.inl rfl) (by simpa using hτ) x
  filter_upwards [hz', τ.measurePreserving.quasiMeasurePreserving.ae hz', H] with x a b c
  change z.1 (τ x) = if 0 < height (τ x) then |w.1 (τ x)| else 0 at b
  change 1 * w.1 (τ x) = w.1 x at c
  change z.1 (τ x) = z.1 x
  simp only [one_mul] at c hH
  rw [a, b, c, hH]

private theorem linear_variation_bound {v φ : SobolevPair 3}
    (hv : v ∈ graph 3 univ) (hφ : φ ∈ graph 3 univ)
    (hva : Axial v) (hφa : Axial φ)
    (hvn : ∀ᵐ x ∂volume, 0 ≤ v.1 x) (hφn : ∀ᵐ x ∂volume, 0 ≤ φ.1 x)
    (hq : q v ≤ 1 / 2) (t : ℝ) (ht : 0 < t) (hL : 0 < bestLimit)
    (hM : ∀ u ∈ graph 3 univ, Axial u → quartic u ≤ 2 * bestLimit * q u ^ 2) :
    2 * t * (-sobolevInner v φ) ≤ (1 / 2 - Real.sqrt (quartic v / (2 * bestLimit))) + t ^ 2 * q φ := by
  have hs : v + t • φ ∈ graph 3 univ :=
    (graph 3 univ).add_mem hv ((graph 3 univ).smul_mem t hφ)
  have hm : quartic v ≤ quartic (v + t • φ) := by
    apply integral_mono_ae (integrable_quartic hv) (integrable_quartic hs)
    filter_upwards [hvn, hφn, Lp.coeFn_add v.1 (t • φ.1), Lp.coeFn_smul t φ.1]
      with x hx hy h₁ h₂
    change ((v + t • φ).1) x = _ at h₁
    rw [h₁, Pi.add_apply, h₂]
    exact pow_le_pow_left₀ hx (le_add_of_nonneg_right (mul_nonneg ht.le hy)) 4
  have h := hm.trans (hM _ hs (axial_add_smul hva hφa t))
  have h' : quartic v / (2 * bestLimit) ≤ q (v + t • φ)^2 :=
    (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
  have h'' := Real.sqrt_le_sqrt h'
  rw [Real.sqrt_sq (q_nonneg _), q_add_smul] at h''
  linarith

private theorem weighted_mass_tendsto_zero (w : ℕ → SobolevPair 3)
    (hw : ∀ n, w n ∈ symmetricGraph 3 (n + 1))
    (hq : ∀ n, q (w n) = 1) (hp : ∀ n, quartic (w n) = bestBall (n + 1))
    (hM : ∀ v ∈ graph 3 univ, Axial v → quartic v ≤ 2 * bestLimit * q v ^ 2) :
    ∃ k : Point 3 → ℝ, Continuous k ∧ (∀ x, 0 ≤ height x → 0 < k x) ∧
      (∀ n, Integrable (fun x =>
        (if 0 < height x then |(w n).1 x| else 0) * k x) volume) ∧
      Tendsto (fun n => ∫ x, (if 0 < height x then |(w n).1 x| else 0) * k x ∂volume)
        atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hφa, hφn, k, hk, hkp, htest⟩ := shifted_test
  choose z hz hza hqz hpz hzz using fun n =>
    nonnegative_upper_half (w n) (symmetricGraph_whole _ (hw n)) (mem_symmetricGraph.mp (hw n)).2
  have hz0 (n : ℕ) : ∀ᵐ x ∂volume, 0 ≤ (z n).1 x := by
    filter_upwards [hzz n] with x hx
    rw [hx]
    split_ifs <;> positivity
  have hpos : 0 < bestLimit := by
    obtain ⟨e, he, hne⟩ := exists_endpoint
    exact (bestBall_pos he hne).trans_le (bestBall_le_bestLimit 1)
  have hi (n : ℕ) : (∫ x, (if 0 < height x then |(w n).1 x| else 0) * k x ∂volume) =
      -sobolevInner (z n) φ := by
    rw [(htest _ (hz n)).2, neg_neg]
    apply integral_congr_ae
    filter_upwards [hzz n] with x hx
    change (if 0 < height x then |(w n).1 x| else 0) * k x = (z n).1 x * k x
    rw [hx]
  refine ⟨k, hk, hkp, ?_, ?_⟩
  · intro n
    apply (htest _ (hz n)).1.congr
    filter_upwards [hzz n] with x hx
    change (z n).1 x * k x = (if 0 < height x then |(w n).1 x| else 0) * k x
    rw [hx]
  ·
    apply tendsto_order.mpr
    constructor
    · intro b hb
      apply Eventually.of_forall
      intro n
      apply hb.trans_le
      apply integral_nonneg
      intro x
      by_cases hx : 0 < height x
      · simp only [hx, if_true]
        exact mul_nonneg (abs_nonneg _) (hkp x hx.le).le
      · simp [hx]
    · intro ε hε
      let t := ε / (1 + q φ)
      have ht : 0 < t := div_pos hε (by linarith [q_nonneg φ])
      have hsmall : t * q φ < ε := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [q_nonneg φ] : 0 < 1 + q φ)]
        nlinarith
      have hq' (n : ℕ) : q (z n) ≤ 1 / 2 := by simpa [hq n] using hqz n
      have heq (n : ℕ) : quartic (z n) = bestBall (n + 1) / 2 := (hpz n).trans (by rw [hp n])
      have hlim : Tendsto (fun n => 1 / 2 - Real.sqrt (quartic (z n) / (2 * bestLimit)))
          atTop (𝓝 0) := by
        have H := tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.sub
          (((bestBall_tendsto.div_const 2).div_const (2 * bestLimit)).sqrt)
        have hval : bestLimit / 2 / (2 * bestLimit) = 1 / 4 := by field_simp [hpos.ne'] <;> ring
        have hsqrt : Real.sqrt (1 / 4) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hval, hsqrt, sub_self] at H
        simpa only [heq] using H
      have hb : 0 < t * ε := mul_pos ht hε
      filter_upwards [(tendsto_order.mp hlim).2 _ hb] with n hn
      have H := linear_variation_bound (hz n) hφ (hza n) hφa (hz0 n) hφn (hq' n) t ht hpos hM
      rw [hi n]
      nlinarith [mul_lt_mul_of_pos_left hsmall ht]

private theorem maxima_weak_zero (w : ℕ → SobolevPair 3)
    (hw : ∀ n, w n ∈ symmetricGraph 3 (n + 1))
    (hq : ∀ n, q (w n) = 1) (hp : ∀ n, quartic (w n) = bestBall (n + 1))
    (hM : ∀ v ∈ graph 3 univ, Axial v → quartic v ≤ 2 * bestLimit * q v ^ 2) :
    ∀ v ∈ graph 3 univ, Tendsto (fun n => sobolevInner (w n) v) atTop (𝓝 0) := by
  obtain ⟨k, hk, hkp, hki, hkl⟩ := weighted_mass_tendsto_zero w hw hq hp hM
  apply weak_zero_of_smooth_tests w (fun n => (hq n).le)
  intro v hv
  obtain ⟨b, hb, hbc, htest⟩ := smooth_test_integral hv
  let b' : Point 3 → ℝ := fun x => |b x| + |b (flip x)|
  have hb' : Continuous b' := hb.abs.add (hb.comp flip.continuous).abs
  have hbc' : HasCompactSupport b' := hbc.abs.add
    ((hbc.comp_homeomorph flip.toHomeomorph).abs)
  let K := tsupport b' ∩ {x | 0 ≤ height x}
  have hK : IsCompact K := hbc'.inter_right (isClosed_le continuous_const (innerSL ℝ (axis 3)).continuous)
  obtain ⟨C, hC₀, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 ≤ height x → b' x ≤ C * k x := by
    have hcont : ContinuousOn (fun x => b' x / k x) K :=
      hb'.continuousOn.div hk.continuousOn (fun x hx => (hkp x hx.2).ne')
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hcont).bddAbove
    refine ⟨max 0 M, le_max_left _ _, ?_⟩
    intro x hx
    by_cases hx' : x ∈ tsupport b'
    · exact (div_le_iff₀ (hkp x hx)).1 ((hM ⟨x, ⟨hx', hx⟩, rfl⟩).trans (le_max_right _ _))
    · rw [image_eq_zero_of_notMem_tsupport hx']
      exact mul_nonneg (le_max_left _ _) (hkp x hx).le
  have hbnd (n : ℕ) : |sobolevInner (w n) v| ≤
      C * (∫ x, (if 0 < height x then |(w n).1 x| else 0) * k x ∂volume) := by
    let f : Point 3 → ℝ := fun x => |(w n).1 x * b x|
    have hf : Integrable f volume := (htest _ (symmetricGraph_whole _ (hw n))).1.abs
    have hodd := (mem_symmetricGraph.mp (hw n)).2 flip (-1) (Or.inr rfl) flip_axis
    have hf' : Integrable (fun x => f (flip x)) volume := flip.measurePreserving.integrable_comp_of_integrable hf
    let U : Set (Point 3) := {x | 0 < height x}
    have hU : MeasurableSet U := measurableSet_lt continuous_const.measurable
      (innerSL ℝ (axis 3)).continuous.measurable
    let g : Point 3 → ℝ := U.indicator (fun x => |(w n).1 x| * |b (flip x)|)
    have hpnt : (fun x => (Uᶜ.indicator f) (flip x)) =ᵐ[volume] g := by
      dsimp only [g]
      filter_upwards [hodd] with x hx
      have hx' : (-1 : ℝ) * (w n).1 (flip x) = (w n).1 x := hx
      have hxabs : |(w n).1 (flip x)| = |(w n).1 x| := by rw [← hx', abs_mul]; norm_num
      have hh : height (flip x) = -height x := by simpa using height_map flip (Or.inr rfl) flip_axis x
      by_cases h : 0 < height x
      · have h' : flip x ∈ Uᶜ := by
          change ¬ 0 < height (flip x)
          rw [hh]
          linarith
        rw [Set.indicator_of_mem h', Set.indicator_of_mem (show x ∈ U from h)]
        simp [f, abs_mul, hxabs]
      · by_cases hz : height x = 0
        · have heq : flip x = x := by simp [flip_apply, hz]
          have hz' : (w n).1 x = 0 := by rw [heq] at hx'; linarith
          rw [heq, Set.indicator_of_mem (show x ∈ Uᶜ from h),
            Set.indicator_of_notMem (show x ∉ U from h)]
          simp [f, hz']
        · have h' : flip x ∉ Uᶜ := by
            change ¬ ¬ 0 < height (flip x)
            rw [not_not, hh]
            have hp : height x < 0 := lt_of_le_of_ne (le_of_not_gt h) hz
            linarith
          rw [Set.indicator_of_notMem h', Set.indicator_of_notMem (show x ∉ U from h)]
    have hg : Integrable g volume :=
      (flip.measurePreserving.integrable_comp_of_integrable (hf.indicator hU.compl)).congr hpnt
    have hident : (U.indicator f + g) =
        fun x => if 0 < height x then |(w n).1 x| * b' x else 0 := by
      funext x
      change U.indicator f x + U.indicator (fun y => |(w n).1 y| * |b (flip y)|) x = _
      by_cases hx : 0 < height x
      · rw [Set.indicator_of_mem (show x ∈ U from hx),
          Set.indicator_of_mem (show x ∈ U from hx), if_pos hx]
        simp [f, b', abs_mul, mul_add]
      · rw [Set.indicator_of_notMem (show x ∉ U from hx),
          Set.indicator_of_notMem (show x ∉ U from hx), if_neg hx, add_zero]
    have he : (∫ x, f x ∂volume) = ∫ x, if 0 < height x then |(w n).1 x| * b' x else 0 ∂volume := by
      have hpres := flip.measurePreserving.integral_comp
        flip.toHomeomorph.isClosedEmbedding.measurableEmbedding (Uᶜ.indicator f)
      have hdecomp : (∫ x, f x ∂volume) =
          (∫ x, U.indicator f x ∂volume) + ∫ x, Uᶜ.indicator f x ∂volume := by
        rw [← integral_add (hf.indicator hU) (hf.indicator hU.compl)]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by by_cases hx : x ∈ U <;> simp [hx]
      rw [hdecomp, ← hpres, integral_congr_ae hpnt,
        ← integral_add (hf.indicator hU) hg]
      exact congrArg (fun F : Point 3 → ℝ => ∫ x, F x ∂volume) hident
    rw [(htest _ (symmetricGraph_whole _ (hw n))).2]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    change (∫ x, f x ∂volume) ≤ _
    rw [he, ← integral_const_mul]
    apply integral_mono_ae
    · rw [← hident]
      exact (hf.indicator hU).add hg
    · exact (hki n).const_mul C
    · exact Eventually.of_forall fun x => by
        by_cases hx : 0 < height x
        · simp only [hx, if_true]
          calc
            _ ≤ |(w n).1 x| * (C * k x) :=
              mul_le_mul_of_nonneg_left (hC x hx.le) (abs_nonneg _)
            _ = _ := by ring
        · simp [hx]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) hbnd (by simpa using hkl.const_mul C)

private theorem mp_solution_of_maximizer {r : ℕ} {endpoint w : SobolevPair 3}
    (he : endpoint ∈ symmetricGraph 3 r) (hn : energy 4 endpoint < 0)
    (hw : w ∈ symmetricGraph 3 r) (hq : q w = 1) (hp : quartic w = bestBall r) :
    mountainPassSolution 4 r endpoint ((Real.sqrt (bestBall r))⁻¹ • w) := by
  let M := bestBall r
  let c := (Real.sqrt M)⁻¹
  have hM : 0 < M := bestBall_pos he hn
  have hc₂ : c ^ 2 = 1 / M := by rw [inv_pow, Real.sq_sqrt hM.le, one_div]
  have hc₄ : c ^ 4 = (1 / M) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hc₂]
  have hne : {a : ℝ | ∃ γ : Set.Icc (0 : ℝ) 1 → SobolevPair 3,
      Continuous γ ∧ (∀ t, γ t ∈ symmetricBallSpace 3 r) ∧
        γ ⟨0, by simp⟩ = 0 ∧ γ ⟨1, by simp⟩ = endpoint ∧
        a = sSup (Set.range fun t => energy 4 (γ t))}.Nonempty := by
    refine ⟨_, fun t => (t : ℝ) • endpoint, continuous_subtype_val.smul continuous_const,
      fun t => mem_symmetricGraph.mp ((symmetricGraph 3 r).smul_mem (t : ℝ) he), ?_, ?_, rfl⟩
    · simp
    · simp
  have hcont (γ : Set.Icc (0 : ℝ) 1 → SobolevPair 3) (hγ : Continuous γ)
      (hmem : ∀ t, γ t ∈ symmetricBallSpace 3 r) :
      Continuous fun t => energy 4 (γ t) := by
    have hγ' : Continuous (fun t => (⟨γ t, symmetricGraph_whole _ (mem_symmetricGraph.mpr (hmem t))⟩ :
        graph 3 univ)) := hγ.subtype_mk _
    simp_rw [energy_four, ← q_apply]
    exact ((q_continuous.comp hγ).div_const _).sub
      (((continuous_quartic univ).comp hγ').div_const _)
  have hlower : 1 / (4 * M) ≤ mountainPassLevel 4 r endpoint := by
    apply mp_lower r endpoint M hM hn _ (mem_symmetricGraph.mp he) hne hcont
    intro u hu
    rw [energy_four, ← q]
    have hh := quartic_le_bestBall (mem_symmetricGraph.mpr hu)
    linarith
  refine ⟨mem_symmetricGraph.mp ((symmetricGraph 3 r).smul_mem c hw), ?_, ?_,
    maximizer_critical hM hw hq hp⟩
  · intro hz
    have hh := (quartic_eq_zero (symmetricGraph_whole _ ((symmetricGraph 3 r).smul_mem c hw))).mpr hz
    rw [quartic_smul, hp, hc₄] at hh
    exact (ne_of_gt (mul_pos (pow_pos (one_div_pos.mpr hM) _) hM)) hh
  · rw [energy_four, ← q, q_smul, quartic_smul, hq, hp, hc₂, hc₄]
    calc
      _ = 1 / (4 * M) := by
        change (1 / M) * 1 / 2 - (1 / M)^2 * M / 4 = _
        field_simp [hM.ne'] <;> ring
      _ = mountainPassLevel 4 r endpoint :=
        le_antisymm hlower (mp_upper he hn hw hq hp)

end MO63842

open MO63842

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_63842.main) := by
  intro h
  obtain ⟨endpoint, he, hn⟩ := exists_endpoint
  have he' (n : ℕ) : endpoint ∈ symmetricGraph 3 (n + 1) :=
    symmetricGraph_mono (by omega) he
  have hM (n : ℕ) : 0 < bestBall (n + 1) := bestBall_pos (he' n) hn
  choose w hw hq hp using fun n => ball_quartic_attains (n + 1) (hM n)
  let c := fun n : ℕ => (Real.sqrt (bestBall (n + 1)))⁻¹
  let u := fun n => c n • w n
  have hweak (v : SobolevPair 3) (hv : v ∈ wholeSpace 3) :
      Tendsto (fun n => sobolevInner (u n) v) atTop (𝓝 (sobolevInner 0 v)) := by
    have hL : 0 < bestLimit := (hM 0).trans_le (bestBall_le_bestLimit 1)
    have hc : Tendsto c atTop (𝓝 ((Real.sqrt bestLimit)⁻¹)) :=
      bestBall_tendsto.sqrt.inv₀ (Real.sqrt_pos.2 hL).ne'
    have hh := maxima_weak_zero w hw hq hp (fun _ => axial_bound) v hv
    simpa [u, sobolevInner, real_inner_smul_left, mul_add] using hc.mul hh
  have hbound : ∃ C : ℝ, ∀ n, Real.sqrt (sobolevInner (u n) (u n)) ≤ C := by
    refine ⟨(Real.sqrt (bestBall 1))⁻¹, fun n => ?_⟩
    change Real.sqrt (q (c n • w n)) ≤ _
    have hc : 0 < c n := inv_pos.mpr (Real.sqrt_pos.2 (hM n))
    rw [q_smul, hq, mul_one, Real.sqrt_sq hc.le]
    exact inv_le_inv₀ (Real.sqrt_pos.2 (hM n)) (Real.sqrt_pos.2 (hM 0)) |>.mpr
      (Real.sqrt_le_sqrt (bestBall_mono (by omega)))
  exact h 3 4 (by omega) (by norm_num) (by norm_num) endpoint (mem_symmetricGraph.mp he) hn u 0
    (fun n => mp_solution_of_maximizer (he' n) hn (hw n) (hq n) (hp n))
    hbound ((graph 3 univ).zero_mem) hweak rfl
