import OMAReductions.R_arxiv_2502_13411_R1
import Mathlib

/-!
# Two-step reduction for `arxiv-2502.13411.R1.H1` (Global radial classical existence)

Reduces global positive radially symmetric classical existence for Soga's explicit
Neumann-compatible initial triple `(u₀, u₀, w₀)` on the 2D unit disk `B_1` (`R1.H1`)
to the two standard finite-time PDE pillars formulated in the 1D squared-radius
coordinate `q = ‖x‖² ∈ [0, 1]`:

- `H1`: Uniform short-time 1D radial classical existence on `[0, δ(M))` for every
  positive smooth Neumann-compatible radial initial triple bounded in `C² × C¹ × C²` by `M`.
- `H2`: Finite-time a priori `C² × C¹ × C²` bound on `[ε, S)` (`0 < ε < S ≤ T`) for every
  1D radial classical slab solution starting from Soga's explicit `(U₀, U₀, W₀)`.

Inside `theorem main`, we prove completely (with no unfinished obligations and standard axioms):
1. 1D weighted `L²` overlap uniqueness for arbitrary initial data on `[0, 1] × [0, min S T)`,
2. Open-overlap 1D slab pasting, restriction, and finite-step continuation to every `[0, T)`,
3. Time-global gluing from finite slabs `[0, n + 1)` to `[0, ∞)`, and
4. The exact 1D-to-2D radial classical bridge `u(x, t) = U(‖x‖², t)` discharging all 15
   clauses of `OMA.S_arxiv_2502_13411.IsRadialClassicalSolution`.
-/

namespace OMA.R_arxiv_2502_13411_R1_H1_R1

open Set Function Filter Topology MeasureTheory Metric
open OMA.S_arxiv_2502_13411

noncomputable section

/-! ### Internal 1D slab predicate and helpers -/

private abbrev Q1 : Set ℝ := Icc (0 : ℝ) 1
private abbrev Qo : Set ℝ := Ioo (0 : ℝ) 1
private def dd1 (g : ℝ → ℝ) (q : ℝ) : ℝ := derivWithin g Q1 q
private def dd2 (g : ℝ → ℝ) (q : ℝ) : ℝ := derivWithin (dd1 g) Q1 q

private def C21_1D (I J : Set ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (uncurry g) (Q1 ×ˢ J) ∧ (∀ t ∈ I, ContDiffOn ℝ 2 (g · t) Q1) ∧
  ContinuousOn (fun p : ℝ × ℝ => dd1 (g · p.2) p.1) (Q1 ×ˢ I) ∧
  ContinuousOn (fun p : ℝ × ℝ => dd2 (g · p.2) p.1) (Q1 ×ˢ I) ∧
  (∀ q ∈ Q1, ContDiffOn ℝ 1 (g q) I) ∧ ContinuousOn (fun p : ℝ × ℝ => deriv (g p.1) p.2) (Q1 ×ˢ I)

private def Sol1D (I J : Set ℝ) (U₀ V₀ W₀ : ℝ → ℝ) (U V W : ℝ → ℝ → ℝ) : Prop :=
  C21_1D I J U ∧ C21_1D I J W ∧ ContinuousOn (uncurry V) (Q1 ×ˢ J) ∧
  (∀ t ∈ I, ContDiffOn ℝ 1 (V · t) Q1) ∧
  ContinuousOn (fun p : ℝ × ℝ => dd1 (V · p.2) p.1) (Q1 ×ˢ I) ∧
  (∀ q ∈ Q1, ContDiffOn ℝ 1 (V q) J) ∧
  ContinuousOn (fun p : ℝ × ℝ => derivWithin (V p.1) J p.2) (Q1 ×ˢ J) ∧
  (∀ t ∈ J, ContDiffOn ℝ 1 (W · t) Q1) ∧
  ContinuousOn (fun p : ℝ × ℝ => dd1 (W · p.2) p.1) (Q1 ×ˢ J) ∧
  (∀ q ∈ Q1, ∀ t ∈ I, 0 < U q t ∧ 0 < V q t ∧ 0 < W q t) ∧
  (∀ q ∈ Ico (0 : ℝ) 1, ∀ t ∈ I,
    deriv (U q) t = 4 * (q * dd2 (U · t) q + dd1 (U · t) q - q * dd1 (U · t) q * dd1 (W · t) q -
      U q t * (q * dd2 (W · t) q + dd1 (W · t) q)) ∧
    deriv (V q) t = -V q t + U q t ∧
    deriv (W q) t = 4 * (q * dd2 (W · t) q + dd1 (W · t) q) - W q t + V q t) ∧
  (∀ t ∈ I, dd1 (U · t) 1 = 0 ∧ dd1 (W · t) 1 = 0) ∧
  (∀ q ∈ Ico (0 : ℝ) 1, U q 0 = U₀ q ∧ V q 0 = V₀ q ∧ W q 0 = W₀ q)

private abbrev Slab1D (S : ℝ) := Sol1D (Ioo 0 S) (Ico 0 S)
private abbrev Global1D := Sol1D (Ioi 0) (Ici 0)

/-! ### Part 1: 1D weighted `L²` overlap uniqueness -/

private theorem weighted_rate_1d (U V W X Z B L ru rv rw : ℝ)
    (hu : ru ≤ -X ^ 2 + L * U * X + B * X * Z)
    (hv : rv ≤ U * V - V ^ 2)
    (hw : rw ≤ -Z ^ 2 - W ^ 2 + V * W) :
    let c := 1 + B ^ 2
    2 * (ru + rv + c * rw) ≤ (2 * L ^ 2 + c + 1) * (U ^ 2 + V ^ 2 + c * W ^ 2) := by
  dsimp only
  have hc : 0 ≤ 1 + B ^ 2 := by positivity
  have hu' : 2 * ru ≤ -X ^ 2 + 2 * L ^ 2 * U ^ 2 + 2 * B ^ 2 * Z ^ 2 := by
    nlinarith only [hu, sq_nonneg (X - 2 * L * U), sq_nonneg (X - 2 * B * Z)]
  have hv' : 2 * rv ≤ U ^ 2 - V ^ 2 := by nlinarith only [hv, sq_nonneg (U - V)]
  have hw' : 2 * rw ≤ -2 * Z ^ 2 - W ^ 2 + V ^ 2 := by nlinarith only [hw, sq_nonneg (V - W)]
  have hbase : 2 * (ru + rv + (1 + B ^ 2) * rw) ≤ (2 * L ^ 2 + 1) * U ^ 2 + B ^ 2 * V ^ 2 := by
    nlinarith only [hu', hv', mul_le_mul_of_nonneg_left hw' hc, sq_nonneg X, sq_nonneg Z,
      mul_nonneg hc (sq_nonneg W)]
  apply hbase.trans
  have rest : 0 ≤ (1 + B ^ 2) * U ^ 2 + (2 * L ^ 2 + 2) * V ^ 2 +
      (2 * L ^ 2 + (1 + B ^ 2) + 1) * (1 + B ^ 2) * W ^ 2 := by positivity
  linarith only [rest]

private theorem zero_of_rate_1d {E : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (c : ContinuousOn E (Icc 0 T)) (z : E 0 = 0)
    (n : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (d : ∀ t ∈ Ioo 0 T, ∃ a ≤ C * E t, HasDerivAt E a t) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  let F := fun t : ℝ => Real.exp (-C * t) * E t
  have dc (t : ℝ) (ht : t ∈ Ioo 0 T) : ∃ b ≤ 0, HasDerivAt F b t := by
    obtain ⟨a, ha, da⟩ := d t ht
    have hf := (((hasDerivAt_id t).const_mul (-C)).exp).mul da
    refine ⟨_, ?_, hf⟩
    dsimp only [id_eq, mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left ha (Real.exp_pos (-C * t)).le]
  have anti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul c)
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, _, hd⟩ := dc t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, hb, hd⟩ := dc t ht
      change deriv F t ≤ 0
      rw [hd.deriv]
      exact hb
  intro t ht
  have h := anti (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
  change Real.exp (-C * t) * E t ≤ Real.exp (-C * 0) * E 0 at h
  rw [z, mul_zero] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h (Real.exp_pos _)) (n t ht)

private theorem hasDerivAt_of_contDiffOn_Q1 {g : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hg : ContDiffOn ℝ n g Q1) {q : ℝ} (hq : q ∈ Qo) :
    HasDerivAt g (dd1 g q) q := by
  have nh : Q1 ∈ 𝓝 q := Icc_mem_nhds hq.1 hq.2
  have hd : DifferentiableAt ℝ g q := (hg.contDiffAt nh).differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))
  have heq : dd1 g q = deriv g q := derivWithin_of_mem_nhds nh
  rw [heq]
  exact hd.hasDerivAt

private theorem hasDerivAt_dd1_of_contDiffOn_Q1 {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g Q1) {q : ℝ} (hq : q ∈ Qo) :
    HasDerivAt (dd1 g) (dd2 g q) q := by
  have nh : Q1 ∈ 𝓝 q := Icc_mem_nhds hq.1 hq.2
  have h1 : ContDiffOn ℝ 1 (dd1 g) Q1 := by
    have hcd : ContDiffOn ℝ 1 (derivWithin g Q1) Q1 :=
      hg.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) (by norm_num)
    exact hcd
  have hd : DifferentiableAt ℝ (dd1 g) q := (h1.contDiffAt nh).differentiableAt (by norm_num)
  have heq : dd2 g q = deriv (dd1 g) q := derivWithin_of_mem_nhds nh
  rw [heq]
  exact hd.hasDerivAt

private theorem slice_q {f : ℝ → ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn (uncurry f) (Q1 ×ˢ S))
    {t : ℝ} (ht : t ∈ S) : ContinuousOn (fun q => f q t) Q1 :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hq => ⟨hq, ht⟩)

private theorem slice_q_pair {f : ℝ × ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f (Q1 ×ˢ S))
    {t : ℝ} (ht : t ∈ S) : ContinuousOn (fun q => f (q, t)) Q1 :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hq => ⟨hq, ht⟩)

private theorem int_cont_1d {f : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn (uncurry f) (Q1 ×ˢ Icc 0 T)) :
    ContinuousOn (fun t => ∫ q in (0 : ℝ)..1, f q t) (Icc 0 T) := by
  let k := fun (t q : ℝ) => f (min 1 (max 0 q)) (min T (max 0 t))
  have ck : Continuous (uncurry k) := hf.comp_continuous
    (show Continuous (fun p : ℝ × ℝ => (min 1 (max 0 p.2), min T (max 0 p.1))) by fun_prop)
    (fun p => ⟨⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩,
      le_min hT (le_max_left _ _), min_le_left _ _⟩)
  have ci := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) ck (continuous_const (y := (1 : ℝ)))
  refine ci.continuousOn.congr (fun t ht => ?_)
  apply intervalIntegral.integral_congr
  intro q hq
  have hq' : q ∈ Q1 := by simpa [Q1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hq
  simp [k, max_eq_right ht.1, min_eq_right ht.2, max_eq_right hq'.1, min_eq_right hq'.2]

private theorem int_hasDerivAt_1d {f d : ℝ → ℝ → ℝ} {T t : ℝ} (ht : t ∈ Ioo 0 T)
    (cf : ContinuousOn (uncurry f) (Q1 ×ˢ Ioo 0 T))
    (cd : ContinuousOn (uncurry d) (Q1 ×ˢ Ioo 0 T))
    (df : ∀ q ∈ Q1, ∀ s ∈ Ioo 0 T, HasDerivAt (f q) (d q s) s) :
    HasDerivAt (fun s => ∫ q in (0 : ℝ)..1, f q s) (∫ q in (0 : ℝ)..1, d q t) t := by
  let K := Icc (t / 2) ((t + T) / 2)
  have nh : K ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have ksub : K ⊆ Ioo 0 T := fun s hs => ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have ck : ContinuousOn (uncurry d) (Q1 ×ˢ K) := cd.mono (prod_mono Subset.rfl ksub)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := t / 2) (b := (t + T) / 2))).exists_bound_of_continuousOn ck
  have ae : ∀ᵐ q ∂volume.restrict (Ioc (0 : ℝ) 1), q ∈ Q1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hq => ⟨hq.1.le, hq.2⟩
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 1))
    (F := fun s q => f q s) (F' := fun s q => d q s) (bound := fun _ => C) nh ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [nh] with s hs
    exact ((slice_q cf (ksub hs)).intervalIntegrable_of_Icc (by norm_num)).1.aestronglyMeasurable
  · exact ((slice_q cf ht).intervalIntegrable_of_Icc (by norm_num)).1
  · exact ((slice_q cd ht).intervalIntegrable_of_Icc (by norm_num)).1.aestronglyMeasurable
  · filter_upwards [ae] with q hq using fun s hs => hC (q, s) ⟨hq, hs⟩
  · exact integrableOn_const (by simp)
  · filter_upwards [ae] with q hq using fun s hs => df q hq s (ksub hs)

private theorem int_zero_faithful {f : ℝ → ℝ} (cf : ContinuousOn f Q1)
    (hf : ∀ q ∈ Q1, 0 ≤ f q) (hz : (∫ q in (0 : ℝ)..1, f q) = 0) :
    ∀ q ∈ Q1, f q = 0 := by
  have e : EqOn f (fun _ => 0) Qo := by
    intro q hq
    apply le_antisymm _ (hf q ⟨hq.1.le, hq.2.le⟩)
    by_contra! hp
    have pos := intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) cf
      (fun z hz => hf z ⟨hz.1.le, hz.2⟩) ⟨q, ⟨hq.1.le, hq.2.le⟩, hp⟩
    exact hz.not_gt pos
  exact e.of_subset_closure cf continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])

private theorem ibp_1d {g F G : ℝ → ℝ}
    (cg : ContinuousOn g Q1) (cgp : ContinuousOn (dd1 g) Q1)
    (cF : ContinuousOn F Q1) (cG : ContinuousOn G Q1)
    (dg : ∀ q ∈ Qo, HasDerivAt g (dd1 g q) q)
    (dF : ∀ q ∈ Qo, HasDerivAt (fun s => s * F s) (G q) q)
    (hF1 : F 1 = 0) :
    (∫ q in (0 : ℝ)..1, g q * G q) = - ∫ q in (0 : ℝ)..1, q * dd1 g q * F q := by
  have hprod : ContinuousOn (fun q => g q * (q * F q)) Q1 :=
    cg.mul (continuousOn_id.mul cF)
  have hder : ∀ q ∈ Qo, HasDerivAt (fun s => g s * (s * F s))
      (q * dd1 g q * F q + g q * G q) q := fun q hq =>
    ((dg q hq).mul (dF q hq)).congr_deriv (by ring)
  have h1 : IntervalIntegrable (fun q => q * dd1 g q * F q) volume 0 1 :=
    ((continuousOn_id.mul cgp).mul cF).intervalIntegrable_of_Icc (by norm_num)
  have h2 : IntervalIntegrable (fun q => g q * G q) volume 0 1 :=
    (cg.mul cG).intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hprod hder (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2, hF1] at hftc
  linarith

private theorem overlap_unique_1d {S₁ S₂ : ℝ} (_hS₁ : 0 < S₁) (_hS₂ : 0 < S₂)
    {U₀ V₀ W₀ : ℝ → ℝ} {U₁ V₁ W₁ U₂ V₂ W₂ : ℝ → ℝ → ℝ}
    (h₁ : Slab1D S₁ U₀ V₀ W₀ U₁ V₁ W₁) (h₂ : Slab1D S₂ U₀ V₀ W₀ U₂ V₂ W₂) :
    ∀ q ∈ Q1, ∀ t ∈ Ico 0 (min S₁ S₂),
      U₁ q t = U₂ q t ∧ V₁ q t = V₂ q t ∧ W₁ q t = W₂ q t := by
  intro q hq t ht
  have htS₁ : t < S₁ := lt_of_lt_of_le ht.2 (min_le_left S₁ S₂)
  have htS₂ : t < S₂ := lt_of_lt_of_le ht.2 (min_le_right S₁ S₂)
  set T : ℝ := t
  have hT0 : 0 ≤ T := ht.1
  have hTS₁ : T < S₁ := htS₁
  have hTS₂ : T < S₂ := htS₂
  have sub1 : Icc 0 T ⊆ Ico 0 S₁ := fun s hs => ⟨hs.1, hs.2.trans_lt hTS₁⟩
  have sub2 : Icc 0 T ⊆ Ico 0 S₂ := fun s hs => ⟨hs.1, hs.2.trans_lt hTS₂⟩
  have subo1 : Ioo 0 T ⊆ Ioo 0 S₁ := fun s hs => ⟨hs.1, hs.2.trans hTS₁⟩
  have subo2 : Ioo 0 T ⊆ Ioo 0 S₂ := fun s hs => ⟨hs.1, hs.2.trans hTS₂⟩
  obtain ⟨hU1, hW1, cV1, _, _, dV1t, cV1t, _, cW1q, _, pde1, bc1, ini1⟩ := h₁
  obtain ⟨hU2, hW2, cV2, _, _, dV2t, cV2t, _, cW2q, _, pde2, bc2, ini2⟩ := h₂
  -- Uniform bounds L on |dd1 (W₁ · s)| and B on |U₂| on Q1 ×ˢ Icc 0 T
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn
    (cW1q.mono (prod_mono Subset.rfl sub1))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn
    (hU2.1.mono (prod_mono Subset.rfl sub2))
  let c : ℝ := 1 + B ^ 2
  have hcpos : 0 < c := by dsimp [c]; positivity
  let dU (r s : ℝ) := U₁ r s - U₂ r s
  let dV (r s : ℝ) := V₁ r s - V₂ r s
  let dW (r s : ℝ) := W₁ r s - W₂ r s
  let dUt (r s : ℝ) := deriv (U₁ r) s - deriv (U₂ r) s
  let dWt (r s : ℝ) := deriv (W₁ r) s - deriv (W₂ r) s
  let Efun (r s : ℝ) := dU r s ^ 2 + dV r s ^ 2 + c * dW r s ^ 2
  let dEfun (r s : ℝ) := 2 * (dU r s * dUt r s + dV r s * (dU r s - dV r s) + c * (dW r s * dWt r s))
  have cdU : ContinuousOn (uncurry dU) (Q1 ×ˢ Icc 0 T) :=
    (hU1.1.mono (prod_mono Subset.rfl sub1)).sub (hU2.1.mono (prod_mono Subset.rfl sub2))
  have cdV : ContinuousOn (uncurry dV) (Q1 ×ˢ Icc 0 T) :=
    (cV1.mono (prod_mono Subset.rfl sub1)).sub (cV2.mono (prod_mono Subset.rfl sub2))
  have cdW : ContinuousOn (uncurry dW) (Q1 ×ˢ Icc 0 T) :=
    (hW1.1.mono (prod_mono Subset.rfl sub1)).sub (hW2.1.mono (prod_mono Subset.rfl sub2))
  have cE : ContinuousOn (uncurry Efun) (Q1 ×ˢ Icc 0 T) :=
    ((cdU.pow 2).add (cdV.pow 2)).add (continuousOn_const.mul (cdW.pow 2))
  have cdUt : ContinuousOn (uncurry dUt) (Q1 ×ˢ Ioo 0 T) :=
    (hU1.2.2.2.2.2.mono (prod_mono Subset.rfl subo1)).sub (hU2.2.2.2.2.2.mono (prod_mono Subset.rfl subo2))
  have cdWt : ContinuousOn (uncurry dWt) (Q1 ×ˢ Ioo 0 T) :=
    (hW1.2.2.2.2.2.mono (prod_mono Subset.rfl subo1)).sub (hW2.2.2.2.2.2.mono (prod_mono Subset.rfl subo2))
  have suboo : Q1 ×ˢ Ioo 0 T ⊆ Q1 ×ˢ Icc 0 T := prod_mono Subset.rfl Ioo_subset_Icc_self
  have cdE : ContinuousOn (uncurry dEfun) (Q1 ×ˢ Ioo 0 T) :=
    continuousOn_const.mul ((((cdU.mono suboo).mul cdUt).add
      ((cdV.mono suboo).mul ((cdU.mono suboo).sub (cdV.mono suboo)))).add
      (continuousOn_const.mul ((cdW.mono suboo).mul cdWt)))
  -- Extend t=0 agreement from Ico 0 1 to Q1 = Icc 0 1
  have cl : closure (Ico (0 : ℝ) 1) = Q1 := closure_Ico (by norm_num : (0 : ℝ) ≠ 1)
  have h0U : EqOn (fun r => dU r 0) (fun _ => 0) Q1 :=
    EqOn.of_subset_closure (fun r hr => sub_eq_zero.mpr ((ini1 r hr).1.trans (ini2 r hr).1.symm))
      (slice_q cdU ⟨le_rfl, hT0⟩) continuousOn_const Ico_subset_Icc_self cl.ge
  have h0V : EqOn (fun r => dV r 0) (fun _ => 0) Q1 :=
    EqOn.of_subset_closure (fun r hr => sub_eq_zero.mpr ((ini1 r hr).2.1.trans (ini2 r hr).2.1.symm))
      (slice_q cdV ⟨le_rfl, hT0⟩) continuousOn_const Ico_subset_Icc_self cl.ge
  have h0W : EqOn (fun r => dW r 0) (fun _ => 0) Q1 :=
    EqOn.of_subset_closure (fun r hr => sub_eq_zero.mpr ((ini1 r hr).2.2.trans (ini2 r hr).2.2.symm))
      (slice_q cdW ⟨le_rfl, hT0⟩) continuousOn_const Ico_subset_Icc_self cl.ge
  have hE0 : (∫ r in (0 : ℝ)..1, Efun r 0) = 0 := by
    calc (∫ r in (0 : ℝ)..1, Efun r 0)
        = ∫ r in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr (fun r hr => by
            have hr' : r ∈ Q1 := by simpa [Q1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr
            simp [Efun, h0U hr', h0V hr', h0W hr'])
      _ = 0 := by simp
  have hrate : ∀ s ∈ Ioo 0 T,
      ∃ a ≤ (2 * (2 * L) ^ 2 + c + 1) * (∫ r in (0 : ℝ)..1, Efun r s),
        HasDerivAt (fun τ => ∫ r in (0 : ℝ)..1, Efun r τ) a s := by
    intro s hs
    have hs1 : s ∈ Ioo 0 S₁ := subo1 hs
    have hs2 : s ∈ Ioo 0 S₂ := subo2 hs
    have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    refine ⟨∫ r in (0 : ℝ)..1, dEfun r s, ?_, ?_⟩
    · -- Integration by parts for dU and dW at time s
      have cdUs := slice_q cdU hsI
      have cdVs := slice_q cdV hsI
      have cdWs := slice_q cdW hsI
      have cU1s := slice_q hU1.1 (sub1 hsI)
      have cU2s := slice_q hU2.1 (sub2 hsI)
      have cU1qs := slice_q_pair hU1.2.2.1 hs1
      have cU2qs := slice_q_pair hU2.2.2.1 hs2
      have cW1qs := slice_q_pair hW1.2.2.1 hs1
      have cW2qs := slice_q_pair hW2.2.2.1 hs2
      have cdUqs : ContinuousOn (dd1 (fun r => dU r s)) Q1 := by
        have heq : EqOn (dd1 (fun r => dU r s)) (fun r => dd1 (U₁ · s) r - dd1 (U₂ · s) r) Q1 := by
          intro r hr
          have h1d := ((hU1.2.1 s hs1).differentiableOn (by norm_num) r hr).hasDerivWithinAt
          have h2d := ((hU2.2.1 s hs2).differentiableOn (by norm_num) r hr).hasDerivWithinAt
          exact (h1d.sub h2d).derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) r hr)
        exact (cU1qs.sub cU2qs).congr heq
      have cdWqs : ContinuousOn (dd1 (fun r => dW r s)) Q1 := by
        have heq : EqOn (dd1 (fun r => dW r s)) (fun r => dd1 (W₁ · s) r - dd1 (W₂ · s) r) Q1 := by
          intro r hr
          have h1d := ((hW1.2.1 s hs1).differentiableOn (by norm_num) r hr).hasDerivWithinAt
          have h2d := ((hW2.2.1 s hs2).differentiableOn (by norm_num) r hr).hasDerivWithinAt
          exact (h1d.sub h2d).derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) r hr)
        exact (cW1qs.sub cW2qs).congr heq
      have hdd1_dU : ∀ r ∈ Q1, dd1 (fun z => dU z s) r = dd1 (U₁ · s) r - dd1 (U₂ · s) r := by
        intro r hr
        have h1d := ((hU1.2.1 s hs1).differentiableOn (by norm_num) r hr).hasDerivWithinAt
        have h2d := ((hU2.2.1 s hs2).differentiableOn (by norm_num) r hr).hasDerivWithinAt
        exact (h1d.sub h2d).derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) r hr)
      have hdd1_dW : ∀ r ∈ Q1, dd1 (fun z => dW z s) r = dd1 (W₁ · s) r - dd1 (W₂ · s) r := by
        intro r hr
        have h1d := ((hW1.2.1 s hs1).differentiableOn (by norm_num) r hr).hasDerivWithinAt
        have h2d := ((hW2.2.1 s hs2).differentiableOn (by norm_num) r hr).hasDerivWithinAt
        exact (h1d.sub h2d).derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) r hr)
      -- Flux for dU: F_U(r) = 4 * (dd1 dU r - dU r * dd1 W1 r - U2 r * dd1 dW r)
      let FU (r : ℝ) := 4 * (dd1 (fun z => dU z s) r - dU r s * dd1 (W₁ · s) r - U₂ r s * dd1 (fun z => dW z s) r)
      have cFU : ContinuousOn FU Q1 :=
        continuousOn_const.mul ((cdUqs.sub (cdUs.mul cW1qs)).sub (cU2s.mul cdWqs))
      have hFU1 : FU 1 = 0 := by
        have h1 : (1 : ℝ) ∈ Q1 := ⟨by norm_num, le_rfl⟩
        simp only [FU, hdd1_dU 1 h1, hdd1_dW 1 h1, (bc1 s hs1).1, (bc1 s hs1).2,
          (bc2 s hs2).1, (bc2 s hs2).2]
        ring
      have hdFU : ∀ r ∈ Qo, HasDerivAt (fun z => z * FU z) (dUt r s) r := by
        intro r hr
        have hrI : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
        have hU1d := hasDerivAt_of_contDiffOn_Q1 (by norm_num) (hU1.2.1 s hs1) hr
        have hU2d := hasDerivAt_of_contDiffOn_Q1 (by norm_num) (hU2.2.1 s hs2) hr
        have hU1d2 := hasDerivAt_dd1_of_contDiffOn_Q1 (hU1.2.1 s hs1) hr
        have hU2d2 := hasDerivAt_dd1_of_contDiffOn_Q1 (hU2.2.1 s hs2) hr
        have hW1d2 := hasDerivAt_dd1_of_contDiffOn_Q1 (hW1.2.1 s hs1) hr
        have hW2d2 := hasDerivAt_dd1_of_contDiffOn_Q1 (hW2.2.1 s hs2) hr
        have hF_eq : (fun z => z * FU z) =ᶠ[𝓝 r]
            fun z => 4 * (z * (dd1 (U₁ · s) z - U₁ z s * dd1 (W₁ · s) z) -
              z * (dd1 (U₂ · s) z - U₂ z s * dd1 (W₂ · s) z)) := by
          filter_upwards [Icc_mem_nhds hr.1 hr.2] with z hz
          dsimp only [FU]
          rw [hdd1_dU z hz, hdd1_dW z hz]
          dsimp only [dU]
          ring
        have h1f : HasDerivAt (fun z => z * (dd1 (U₁ · s) z - U₁ z s * dd1 (W₁ · s) z))
            ((dd1 (U₁ · s) r - U₁ r s * dd1 (W₁ · s) r) +
              r * (dd2 (U₁ · s) r - (dd1 (U₁ · s) r * dd1 (W₁ · s) r + U₁ r s * dd2 (W₁ · s) r))) r :=
          ((hasDerivAt_id r).mul (hU1d2.sub (hU1d.mul hW1d2))).congr_deriv
            (by simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring)
        have h2f : HasDerivAt (fun z => z * (dd1 (U₂ · s) z - U₂ z s * dd1 (W₂ · s) z))
            ((dd1 (U₂ · s) r - U₂ r s * dd1 (W₂ · s) r) +
              r * (dd2 (U₂ · s) r - (dd1 (U₂ · s) r * dd1 (W₂ · s) r + U₂ r s * dd2 (W₂ · s) r))) r :=
          ((hasDerivAt_id r).mul (hU2d2.sub (hU2d.mul hW2d2))).congr_deriv
            (by simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring)
        have hcomb := ((h1f.sub h2f).const_mul 4).congr_of_eventuallyEq hF_eq
        refine hcomb.congr_deriv ?_
        dsimp only [dUt]
        rw [(pde1 r hrI s hs1).1, (pde2 r hrI s hs2).1]
        ring
      have hdgU : ∀ r ∈ Qo, HasDerivAt (fun z => dU z s) (dd1 (fun z => dU z s) r) r := by
        intro r hr
        have hrQ : r ∈ Q1 := Ioo_subset_Icc_self hr
        rw [hdd1_dU r hrQ]
        exact (hasDerivAt_of_contDiffOn_Q1 (by norm_num) (hU1.2.1 s hs1) hr).sub
          (hasDerivAt_of_contDiffOn_Q1 (by norm_num) (hU2.2.1 s hs2) hr)
      have hibpU := ibp_1d cdUs cdUqs cFU (slice_q cdUt hs) hdgU hdFU hFU1
      -- Flux for dW: F_W(r) = 4 * dd1 dW r, G_W(r) = dWt r + dW r - dV r
      let FW (r : ℝ) := 4 * dd1 (fun z => dW z s) r
      let GW (r : ℝ) := dWt r s + dW r s - dV r s
      have cFW : ContinuousOn FW Q1 := continuousOn_const.mul cdWqs
      have cGW : ContinuousOn GW Q1 := ((slice_q cdWt hs).add cdWs).sub cdVs
      have hFW1 : FW 1 = 0 := by
        have h1 : (1 : ℝ) ∈ Q1 := ⟨by norm_num, le_rfl⟩
        dsimp only [FW]; rw [hdd1_dW 1 h1, (bc1 s hs1).2, (bc2 s hs2).2]; ring
      have hdFW : ∀ r ∈ Qo, HasDerivAt (fun z => z * FW z) (GW r) r := by
        intro r hr
        have hrI : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
        have hW1d2 := hasDerivAt_dd1_of_contDiffOn_Q1 (hW1.2.1 s hs1) hr
        have hW2d2 := hasDerivAt_dd1_of_contDiffOn_Q1 (hW2.2.1 s hs2) hr
        have hF_eq : (fun z => z * FW z) =ᶠ[𝓝 r]
            fun z => 4 * (z * (dd1 (W₁ · s) z - dd1 (W₂ · s) z)) := by
          filter_upwards [Icc_mem_nhds hr.1 hr.2] with z hz
          dsimp only [FW]; rw [hdd1_dW z hz]; ring
        have h12 := (((hasDerivAt_id r).mul (hW1d2.sub hW2d2)).const_mul 4).congr_of_eventuallyEq hF_eq
        refine h12.congr_deriv ?_
        dsimp only [GW, dWt, dW, dV]
        rw [(pde1 r hrI s hs1).2.2, (pde2 r hrI s hs2).2.2]
        simp only [Pi.sub_apply, id_eq, one_mul]; ring
      have hdgW : ∀ r ∈ Qo, HasDerivAt (fun z => dW z s) (dd1 (fun z => dW z s) r) r := by
        intro r hr
        have hrQ : r ∈ Q1 := Ioo_subset_Icc_self hr
        rw [hdd1_dW r hrQ]
        exact (hasDerivAt_of_contDiffOn_Q1 (by norm_num) (hW1.2.1 s hs1) hr).sub
          (hasDerivAt_of_contDiffOn_Q1 (by norm_num) (hW2.2.1 s hs2) hr)
      have hibpW := ibp_1d cdWs cdWqs cFW cGW hdgW hdFW hFW1
      -- Combine integrals and apply pointwise weighted_rate_1d
      let work (r : ℝ) :=
        -(r * dd1 (fun z => dU z s) r * FU r) + dV r s * (dU r s - dV r s) +
        c * (-(r * dd1 (fun z => dW z s) r * FW r) - dW r s ^ 2 + dV r s * dW r s)
      have cwork : ContinuousOn work Q1 := by
        dsimp only [work]
        exact (((continuousOn_id.mul cdUqs).mul cFU).neg.add (cdVs.mul (cdUs.sub cdVs))).add
          (continuousOn_const.mul ((((continuousOn_id.mul cdWqs).mul cFW).neg.sub (cdWs.pow 2)).add
            (cdVs.mul cdWs)))
      have hsplit : (∫ r in (0 : ℝ)..1, dEfun r s) = ∫ r in (0 : ℝ)..1, 2 * work r := by
        have iU1 : IntervalIntegrable (fun r => dU r s * dUt r s) volume 0 1 :=
          (cdUs.mul (slice_q cdUt hs)).intervalIntegrable_of_Icc (by norm_num)
        have iU2 : IntervalIntegrable (fun r => r * dd1 (fun z => dU z s) r * FU r) volume 0 1 :=
          ((continuousOn_id.mul cdUqs).mul cFU).intervalIntegrable_of_Icc (by norm_num)
        have iW1 : IntervalIntegrable (fun r => dW r s * GW r) volume 0 1 :=
          (cdWs.mul cGW).intervalIntegrable_of_Icc (by norm_num)
        have iW2 : IntervalIntegrable (fun r => r * dd1 (fun z => dW z s) r * FW r) volume 0 1 :=
          ((continuousOn_id.mul cdWqs).mul cFW).intervalIntegrable_of_Icc (by norm_num)
        have iw : IntervalIntegrable work volume 0 1 := cwork.intervalIntegrable_of_Icc (by norm_num)
        have hzeroU : (∫ r in (0 : ℝ)..1, (dU r s * dUt r s + r * dd1 (fun z => dU z s) r * FU r)) = 0 := by
          rw [intervalIntegral.integral_add iU1 iU2, hibpU, neg_add_cancel]
        have hzeroW : (∫ r in (0 : ℝ)..1, (dW r s * GW r + r * dd1 (fun z => dW z s) r * FW r)) = 0 := by
          rw [intervalIntegral.integral_add iW1 iW2, hibpW, neg_add_cancel]
        have hpt : ∀ r, dEfun r s = 2 * (work r + (dU r s * dUt r s + r * dd1 (fun z => dU z s) r * FU r) +
            c * (dW r s * GW r + r * dd1 (fun z => dW z s) r * FW r)) := fun r => by
          dsimp only [dEfun, work, GW]; ring
        simp_rw [hpt, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_add (iw.add (iU1.add iU2)) ((iW1.add iW2).const_mul c),
          intervalIntegral.integral_add iw (iU1.add iU2), intervalIntegral.integral_const_mul,
          hzeroU, hzeroW]
        ring
      rw [hsplit, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        ((continuousOn_const.mul cwork).intervalIntegrable_of_Icc (by norm_num))
        ((continuousOn_const.mul (slice_q cE hsI)).intervalIntegrable_of_Icc (by norm_num)) ?_
      intro r hr
      have hr0 : 0 ≤ r := hr.1
      have hr1 : r ≤ 1 := hr.2
      have hsr : √r ^ 2 = r := Real.sq_sqrt hr0
      have hsr1 : √r ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
      have hLr : |dd1 (W₁ · s) r| ≤ L := by simpa [Real.norm_eq_abs] using hL (r, s) ⟨hr, hsI⟩
      have hBr : |U₂ r s| ≤ B := by simpa [Real.norm_eq_abs] using hB (r, s) ⟨hr, hsI⟩
      have h2L : |2 * √r * dd1 (W₁ · s) r| ≤ 2 * L := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Real.sqrt_nonneg r)]
        have hL0 : 0 ≤ L := le_trans (abs_nonneg _) hLr
        calc 2 * √r * |dd1 (W₁ · s) r| ≤ 2 * 1 * L := by gcongr
          _ = 2 * L := by ring
      let X := 2 * √r * dd1 (fun z => dU z s) r
      let Z := 2 * √r * dd1 (fun z => dW z s) r
      have hrU : -(r * dd1 (fun z => dU z s) r * FU r) ≤ -|X| ^ 2 + (2 * L) * |dU r s| * |X| + B * |X| * |Z| := by
        have hid : -(r * dd1 (fun z => dU z s) r * FU r) =
            -X ^ 2 + (2 * √r * dd1 (W₁ · s) r) * dU r s * X + U₂ r s * X * Z := by
          dsimp only [FU, X, Z]
          calc -(r * dd1 (fun z => dU z s) r * (4 * (dd1 (fun z => dU z s) r - dU r s * dd1 (W₁ · s) r -
                U₂ r s * dd1 (fun z => dW z s) r)))
              = -(√r ^ 2 * dd1 (fun z => dU z s) r * (4 * (dd1 (fun z => dU z s) r - dU r s * dd1 (W₁ · s) r -
                U₂ r s * dd1 (fun z => dW z s) r))) := by rw [hsr]
            _ = _ := by ring
        rw [hid, sq_abs]
        have t1 : (2 * √r * dd1 (W₁ · s) r) * dU r s * X ≤ (2 * L) * |dU r s| * |X| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_mul]; gcongr)
        have t2 : U₂ r s * X * Z ≤ B * |X| * |Z| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_mul]; gcongr)
        linarith only [t1, t2]
      have hrV : dV r s * (dU r s - dV r s) ≤ |dU r s| * |dV r s| - |dV r s| ^ 2 := by
        rw [sq_abs]
        have t : dV r s * dU r s ≤ |dU r s| * |dV r s| :=
          (le_abs_self _).trans (by rw [abs_mul, mul_comm])
        nlinarith only [t]
      have hrW : -(r * dd1 (fun z => dW z s) r * FW r) - dW r s ^ 2 + dV r s * dW r s ≤
          -|Z| ^ 2 - |dW r s| ^ 2 + |dV r s| * |dW r s| := by
        have hid : -(r * dd1 (fun z => dW z s) r * FW r) = -Z ^ 2 := by
          dsimp only [FW, Z]
          calc -(r * dd1 (fun z => dW z s) r * (4 * dd1 (fun z => dW z s) r))
              = -(√r ^ 2 * dd1 (fun z => dW z s) r * (4 * dd1 (fun z => dW z s) r)) := by rw [hsr]
            _ = _ := by ring
        rw [hid, sq_abs, sq_abs]
        have t : dV r s * dW r s ≤ |dV r s| * |dW r s| :=
          (le_abs_self _).trans (by rw [abs_mul])
        linarith only [t]
      have hw := weighted_rate_1d |dU r s| |dV r s| |dW r s| |X| |Z| B (2 * L) _ _ _ hrU hrV hrW
      simpa only [work, Efun, c, sq_abs] using hw
    · -- Time derivative of energy integral
      refine int_hasDerivAt_1d hs (cE.mono suboo) cdE (fun r hr τ hτ => ?_)
      have hτ1 : τ ∈ Ioo 0 S₁ := subo1 hτ
      have hτ2 : τ ∈ Ioo 0 S₂ := subo2 hτ
      have hdU : HasDerivAt (dU r) (dUt r τ) τ :=
        (((hU1.2.2.2.2.1 r hr).contDiffAt (isOpen_Ioo.mem_nhds hτ1)).differentiableAt (by norm_num)).hasDerivAt.sub
        (((hU2.2.2.2.2.1 r hr).contDiffAt (isOpen_Ioo.mem_nhds hτ2)).differentiableAt (by norm_num)).hasDerivAt
      have hdW : HasDerivAt (dW r) (dWt r τ) τ :=
        (((hW1.2.2.2.2.1 r hr).contDiffAt (isOpen_Ioo.mem_nhds hτ1)).differentiableAt (by norm_num)).hasDerivAt.sub
        (((hW2.2.2.2.2.1 r hr).contDiffAt (isOpen_Ioo.mem_nhds hτ2)).differentiableAt (by norm_num)).hasDerivAt
      -- Extend V_t = -V + U from Ico 0 1 to Q1 = Icc 0 1 by continuity
      have hV1der : deriv (V₁ r) τ = -V₁ r τ + U₁ r τ := by
        have heq : EqOn (fun z => deriv (V₁ z) τ) (fun z => -V₁ z τ + U₁ z τ) (Ico 0 1) :=
          fun z hz => (pde1 z hz τ hτ1).2.1
        have c1 : ContinuousOn (fun z => deriv (V₁ z) τ) Q1 := by
          have hsub : ∀ z ∈ Q1, deriv (V₁ z) τ = derivWithin (V₁ z) (Ico 0 S₁) τ :=
            fun z _ => (derivWithin_of_mem_nhds (Ico_mem_nhds hτ1.1 hτ1.2)).symm
          exact (slice_q_pair cV1t (Ioo_subset_Ico_self hτ1)).congr hsub
        have c2 : ContinuousOn (fun z => -V₁ z τ + U₁ z τ) Q1 :=
          (slice_q cV1 (Ioo_subset_Ico_self hτ1)).neg.add (slice_q hU1.1 (Ioo_subset_Ico_self hτ1))
        exact heq.of_subset_closure c1 c2 Ico_subset_Icc_self cl.ge hr
      have hV2der : deriv (V₂ r) τ = -V₂ r τ + U₂ r τ := by
        have heq : EqOn (fun z => deriv (V₂ z) τ) (fun z => -V₂ z τ + U₂ z τ) (Ico 0 1) :=
          fun z hz => (pde2 z hz τ hτ2).2.1
        have c1 : ContinuousOn (fun z => deriv (V₂ z) τ) Q1 := by
          have hsub : ∀ z ∈ Q1, deriv (V₂ z) τ = derivWithin (V₂ z) (Ico 0 S₂) τ :=
            fun z _ => (derivWithin_of_mem_nhds (Ico_mem_nhds hτ2.1 hτ2.2)).symm
          exact (slice_q_pair cV2t (Ioo_subset_Ico_self hτ2)).congr hsub
        have c2 : ContinuousOn (fun z => -V₂ z τ + U₂ z τ) Q1 :=
          (slice_q cV2 (Ioo_subset_Ico_self hτ2)).neg.add (slice_q hU2.1 (Ioo_subset_Ico_self hτ2))
        exact heq.of_subset_closure c1 c2 Ico_subset_Icc_self cl.ge hr
      have hdV1 : HasDerivAt (V₁ r) (-V₁ r τ + U₁ r τ) τ := by
        rw [← hV1der]
        exact ((dV1t r hr).contDiffAt (Ico_mem_nhds hτ1.1 hτ1.2)).differentiableAt (by norm_num) |>.hasDerivAt
      have hdV2 : HasDerivAt (V₂ r) (-V₂ r τ + U₂ r τ) τ := by
        rw [← hV2der]
        exact ((dV2t r hr).contDiffAt (Ico_mem_nhds hτ2.1 hτ2.2)).differentiableAt (by norm_num) |>.hasDerivAt
      have hdV : HasDerivAt (dV r) (dU r τ - dV r τ) τ :=
        (hdV1.sub hdV2).congr_deriv (by dsimp only [dU, dV]; ring)
      exact (((hdU.pow 2).add (hdV.pow 2)).add ((hdW.pow 2).const_mul c)).congr_deriv
        (by dsimp only [dEfun]; ring)
  have hzero := zero_of_rate_1d hT0 (int_cont_1d hT0 cE) hE0
    (fun s _ => intervalIntegral.integral_nonneg (by norm_num) (fun r _ => by dsimp only [Efun]; positivity))
    hrate T ⟨hT0, le_rfl⟩
  have hpt := int_zero_faithful (slice_q cE ⟨hT0, le_rfl⟩) (fun r _ => by dsimp only [Efun]; positivity) hzero q hq
  change dU q T ^ 2 + dV q T ^ 2 + c * dW q T ^ 2 = 0 at hpt
  have hcw : 0 ≤ c * dW q T ^ 2 := mul_nonneg hcpos.le (sq_nonneg _)
  have hu0 : dU q T = 0 := by nlinarith only [hpt, hcw, sq_nonneg (dU q T), sq_nonneg (dV q T)]
  have hv0 : dV q T = 0 := by nlinarith only [hpt, hcw, sq_nonneg (dU q T), sq_nonneg (dV q T)]
  rw [hu0, hv0] at hpt
  have hw0 : dW q T = 0 := by
    have hww : c * dW q T ^ 2 = 0 := by linarith only [hpt]
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp hww).resolve_left hcpos.ne')
  exact ⟨sub_eq_zero.mp hu0, sub_eq_zero.mp hv0, sub_eq_zero.mp hw0⟩

/-! ### Part 2: 1D slab restriction, time-shift, open-overlap pasting, and gluing -/

private theorem restrict_slab1d {S S' : ℝ} (_hS' : 0 < S') (hle : S' ≤ S)
    {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ}
    (h : Slab1D S U₀ V₀ W₀ U V W) : Slab1D S' U₀ V₀ W₀ U V W := by
  have subI : Ioo (0 : ℝ) S' ⊆ Ioo 0 S := Ioo_subset_Ioo_right hle
  have subJ : Ico (0 : ℝ) S' ⊆ Ico 0 S := Ico_subset_Ico_right hle
  obtain ⟨hU, hW, cV, cV1, cVq, dVt, cVt, cW1, cWq, hpos, hpde, hbc, hini⟩ := h
  refine ⟨⟨hU.1.mono (prod_mono Subset.rfl subJ), fun t ht => hU.2.1 t (subI ht),
    hU.2.2.1.mono (prod_mono Subset.rfl subI), hU.2.2.2.1.mono (prod_mono Subset.rfl subI),
    fun q hq => (hU.2.2.2.2.1 q hq).mono subI, hU.2.2.2.2.2.mono (prod_mono Subset.rfl subI)⟩,
    ⟨hW.1.mono (prod_mono Subset.rfl subJ), fun t ht => hW.2.1 t (subI ht),
    hW.2.2.1.mono (prod_mono Subset.rfl subI), hW.2.2.2.1.mono (prod_mono Subset.rfl subI),
    fun q hq => (hW.2.2.2.2.1 q hq).mono subI, hW.2.2.2.2.2.mono (prod_mono Subset.rfl subI)⟩,
    cV.mono (prod_mono Subset.rfl subJ), fun t ht => cV1 t (subI ht),
    cVq.mono (prod_mono Subset.rfl subI), fun q hq => (dVt q hq).mono subJ,
    ?_, fun t ht => cW1 t (subJ ht), cWq.mono (prod_mono Subset.rfl subJ),
    fun q hq t ht => hpos q hq t (subI ht), fun q hq t ht => hpde q hq t (subI ht),
    fun t ht => hbc t (subI ht), hini⟩
  refine (cVt.mono (prod_mono Subset.rfl subJ)).congr ?_
  rintro ⟨q, t⟩ ⟨_, ht⟩
  have hmem : Iio S' ∈ 𝓝 t := isOpen_Iio.mem_nhds ht.2
  have heq : Ico (0 : ℝ) S' = Ico (0 : ℝ) S ∩ Iio S' := by
    ext x; simp only [mem_Ico, mem_inter_iff, mem_Iio]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans_le hle⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  rw [heq]
  exact derivWithin_inter hmem

private theorem shift_slab1d {S a : ℝ} (ha : 0 < a) (haS : a < S)
    {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ}
    (h : Slab1D S U₀ V₀ W₀ U V W) :
    Slab1D (S - a) (U · a) (V · a) (W · a)
      (fun q τ => U q (a + τ)) (fun q τ => V q (a + τ)) (fun q τ => W q (a + τ)) := by
  have hSa : 0 < S - a := sub_pos.mpr haS
  have mapI : MapsTo (fun p : ℝ × ℝ => (p.1, a + p.2)) (Q1 ×ˢ Ioo 0 (S - a)) (Q1 ×ˢ Ioo 0 S) :=
    fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have mapJ : MapsTo (fun p : ℝ × ℝ => (p.1, a + p.2)) (Q1 ×ˢ Ico 0 (S - a)) (Q1 ×ˢ Ioo 0 S) :=
    fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have mapJ' : MapsTo (fun p : ℝ × ℝ => (p.1, a + p.2)) (Q1 ×ˢ Ico 0 (S - a)) (Q1 ×ˢ Ico 0 S) :=
    fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have csh : Continuous (fun p : ℝ × ℝ => (p.1, a + p.2)) := by fun_prop
  have dshift : ∀ (f : ℝ → ℝ) (τ : ℝ), deriv (fun s => f (a + s)) τ = deriv f (a + τ) := by
    intro f τ
    have := deriv_comp_const_add f a τ
    exact this
  obtain ⟨hU, hW, cV, cV1, cVq, dVt, cVt, cW1, cWq, hpos, hpde, hbc, _⟩ := h
  refine ⟨⟨hU.1.comp csh.continuousOn mapJ', fun τ hτ => hU.2.1 (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    hU.2.2.1.comp csh.continuousOn mapI, hU.2.2.2.1.comp csh.continuousOn mapI,
    fun q hq => (hU.2.2.2.2.1 q hq).comp (contDiffOn_const.add contDiffOn_id)
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩),
    (hU.2.2.2.2.2.comp csh.continuousOn mapI).congr (fun p _ => dshift (U p.1) p.2)⟩,
    ⟨hW.1.comp csh.continuousOn mapJ', fun τ hτ => hW.2.1 (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    hW.2.2.1.comp csh.continuousOn mapI, hW.2.2.2.1.comp csh.continuousOn mapI,
    fun q hq => (hW.2.2.2.2.1 q hq).comp (contDiffOn_const.add contDiffOn_id)
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩),
    (hW.2.2.2.2.2.comp csh.continuousOn mapI).congr (fun p _ => dshift (W p.1) p.2)⟩,
    cV.comp csh.continuousOn mapJ',
    fun τ hτ => cV1 (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    cVq.comp csh.continuousOn mapI,
    fun q hq => (dVt q hq).comp (contDiffOn_const.add contDiffOn_id)
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩),
    ?_,
    fun τ hτ => cW1 (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    cWq.comp csh.continuousOn mapJ',
    fun q hq τ hτ => hpos q hq (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    fun q hq τ hτ => by
      have ht' : a + τ ∈ Ioo 0 S := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      simpa only [dshift] using hpde q hq (a + τ) ht',
    fun τ hτ => hbc (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    fun q _ => by simp⟩
  refine (cVt.comp csh.continuousOn mapJ').congr ?_
  rintro ⟨q, τ⟩ ⟨hq, hτ⟩
  have hmem : Ico (0 : ℝ) S ∈ 𝓝 (a + τ) := Ico_mem_nhds (by linarith [hτ.1]) (by linarith [hτ.2])
  have hda : HasDerivAt (V q) (derivWithin (V q) (Ico 0 S) (a + τ)) (a + τ) := by
    rw [derivWithin_of_mem_nhds hmem]
    exact ((dVt q hq).contDiffAt hmem).differentiableAt (by norm_num) |>.hasDerivAt
  have hcomp : HasDerivAt (fun s => V q (a + s)) (derivWithin (V q) (Ico 0 S) (a + τ)) τ :=
    (hda.comp τ ((hasDerivAt_const τ a).add (hasDerivAt_id τ))).congr_deriv (by ring)
  exact hcomp.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico (0 : ℝ) (S - a) τ hτ)

private theorem contOn_union_open_time {α : Type*} [TopologicalSpace α]
    {f : ℝ × ℝ → α} {A B : Set ℝ} {S : Set ℝ}
    (hAB : S ⊆ A ∪ B)
    (hAo : ∀ t ∈ S ∩ A, ∃ U, IsOpen U ∧ t ∈ U ∧ S ∩ U ⊆ A)
    (hBo : ∀ t ∈ S ∩ B, ∃ U, IsOpen U ∧ t ∈ U ∧ S ∩ U ⊆ B)
    (hfA : ContinuousOn f (Q1 ×ˢ (S ∩ A))) (hfB : ContinuousOn f (Q1 ×ˢ (S ∩ B))) :
    ContinuousOn f (Q1 ×ˢ S) := by
  rintro ⟨q, t⟩ ⟨hq, ht⟩
  rcases hAB ht with htA | htB
  · obtain ⟨U, hUo, htU, hsub⟩ := hAo t ⟨ht, htA⟩
    refine (hfA (q, t) ⟨hq, ht, htA⟩).mono_of_mem_nhdsWithin ?_
    refine mem_of_superset (inter_mem_nhdsWithin _ ((hUo.preimage continuous_snd).mem_nhds htU)) ?_
    rintro ⟨r, s⟩ ⟨⟨hr, hs⟩, hsU⟩
    exact ⟨hr, hs, hsub ⟨hs, hsU⟩⟩
  · obtain ⟨U, hUo, htU, hsub⟩ := hBo t ⟨ht, htB⟩
    refine (hfB (q, t) ⟨hq, ht, htB⟩).mono_of_mem_nhdsWithin ?_
    refine mem_of_superset (inter_mem_nhdsWithin _ ((hUo.preimage continuous_snd).mem_nhds htU)) ?_
    rintro ⟨r, s⟩ ⟨⟨hr, hs⟩, hsU⟩
    exact ⟨hr, hs, hsub ⟨hs, hsU⟩⟩

private theorem paste_slab1d {S a δ : ℝ} (ha : 0 < a) (haS : a < S) (hδ : 0 < δ) (hSext : S < a + δ)
    {U₀ V₀ W₀ : ℝ → ℝ} {U V W U' V' W' : ℝ → ℝ → ℝ}
    (h₁ : Slab1D S U₀ V₀ W₀ U V W)
    (h₂ : Slab1D δ (U · a) (V · a) (W · a) U' V' W') :
    ∃ Un Vn Wn : ℝ → ℝ → ℝ, Slab1D (a + δ) U₀ V₀ W₀ Un Vn Wn := by
  have hS : 0 < S := ha.trans haS
  have hsh := shift_slab1d ha haS h₁
  have huniq := overlap_unique_1d (sub_pos.mpr haS) hδ hsh h₂
  have hmin : min (S - a) δ = S - a := min_eq_left (by linarith)
  -- Pasted functions
  let Un (q t : ℝ) := if t < S then U q t else U' q (t - a)
  let Vn (q t : ℝ) := if t < S then V q t else V' q (t - a)
  let Wn (q t : ℝ) := if t < S then W q t else W' q (t - a)
  have eqL : ∀ q ∈ Q1, ∀ t ∈ Ico 0 S, Un q t = U q t ∧ Vn q t = V q t ∧ Wn q t = W q t :=
    fun _ _ t ht => by simp [Un, Vn, Wn, ht.2]
  have eqR : ∀ q ∈ Q1, ∀ t ∈ Ioo a (a + δ),
      Un q t = U' q (t - a) ∧ Vn q t = V' q (t - a) ∧ Wn q t = W' q (t - a) := by
    intro q hq t ht
    by_cases hlt : t < S
    · have hτ : t - a ∈ Ico 0 (min (S - a) δ) := by rw [hmin]; exact ⟨by linarith [ht.1], by linarith⟩
      have hu := huniq q hq (t - a) hτ
      have hat : a + (t - a) = t := by ring
      rw [hat] at hu
      simp only [Un, Vn, Wn, if_pos hlt]
      exact hu
    · simp only [Un, Vn, Wn, if_neg hlt, and_self]
  -- Helper: agreement on open time interval transfers deriv
  have td_eq : ∀ {f g : ℝ → ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I),
      (∀ q ∈ Q1, ∀ t ∈ I, f q t = g q t) →
      ∀ q ∈ Q1, ∀ t ∈ I, deriv (f q) t = deriv (g q) t := fun hIo he q hq t ht =>
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hIo.mem_nhds ht) (fun s hs => he q hq s hs))
  have d1_eq : ∀ {f g : ℝ → ℝ},
      (∀ q ∈ Q1, f q = g q) → ∀ q ∈ Q1, dd1 f q = dd1 g q := fun he q hq =>
    derivWithin_congr (fun r hr => he r hr) (he q hq)
  have d2_eq : ∀ {f g : ℝ → ℝ},
      (∀ q ∈ Q1, f q = g q) → ∀ q ∈ Q1, dd2 f q = dd2 g q := fun he q hq =>
    derivWithin_congr (fun r hr => d1_eq he r hr) (d1_eq he q hq)
  -- Cover helpers for Ioo 0 (a + δ) = Ioo 0 S ∪ Ioo a (a + δ) and Ico 0 (a + δ) = Ico 0 S ∪ Ioo a (a + δ)
  have covI : Ioo (0 : ℝ) (a + δ) ⊆ Ioo 0 S ∪ Ioo a (a + δ) := fun t ht =>
    if h : t < S then Or.inl ⟨ht.1, h⟩ else Or.inr ⟨by linarith, ht.2⟩
  have covJ : Ico (0 : ℝ) (a + δ) ⊆ Ico 0 S ∪ Ioo a (a + δ) := fun t ht =>
    if h : t < S then Or.inl ⟨ht.1, h⟩ else Or.inr ⟨by linarith, ht.2⟩
  have opI1 : ∀ t ∈ Ioo 0 (a + δ) ∩ Ioo 0 S, ∃ U, IsOpen U ∧ t ∈ U ∧ Ioo 0 (a + δ) ∩ U ⊆ Ioo 0 S :=
    fun t ht => ⟨Ioo 0 S, isOpen_Ioo, ht.2, fun _ hs => hs.2⟩
  have opI2 : ∀ t ∈ Ioo 0 (a + δ) ∩ Ioo a (a + δ), ∃ U, IsOpen U ∧ t ∈ U ∧ Ioo 0 (a + δ) ∩ U ⊆ Ioo a (a + δ) :=
    fun t ht => ⟨Ioo a (a + δ), isOpen_Ioo, ht.2, fun _ hs => hs.2⟩
  have opJ1 : ∀ t ∈ Ico 0 (a + δ) ∩ Ico 0 S, ∃ U, IsOpen U ∧ t ∈ U ∧ Ico 0 (a + δ) ∩ U ⊆ Ico 0 S :=
    fun t ht => ⟨Iio S, isOpen_Iio, ht.2.2, fun _ hs => ⟨hs.1.1, hs.2⟩⟩
  have opJ2 : ∀ t ∈ Ico 0 (a + δ) ∩ Ioo a (a + δ), ∃ U, IsOpen U ∧ t ∈ U ∧ Ico 0 (a + δ) ∩ U ⊆ Ioo a (a + δ) :=
    fun t ht => ⟨Ioo a (a + δ), isOpen_Ioo, ht.2, fun _ hs => hs.2⟩
  have intI1 : Ioo (0 : ℝ) (a + δ) ∩ Ioo 0 S = Ioo 0 S :=
    inter_eq_right.mpr (Ioo_subset_Ioo_right hSext.le)
  have intI2 : Ioo (0 : ℝ) (a + δ) ∩ Ioo a (a + δ) = Ioo a (a + δ) :=
    inter_eq_right.mpr (Ioo_subset_Ioo_left ha.le)
  have intJ1 : Ico (0 : ℝ) (a + δ) ∩ Ico 0 S = Ico 0 S :=
    inter_eq_right.mpr (Ico_subset_Ico_right hSext.le)
  have intJ2 : Ico (0 : ℝ) (a + δ) ∩ Ioo a (a + δ) = Ioo a (a + δ) :=
    inter_eq_right.mpr (fun t ht => ⟨(ha.trans ht.1).le, ht.2⟩)
  have csub : Continuous (fun p : ℝ × ℝ => (p.1, p.2 - a)) := by fun_prop
  have mapR_I : MapsTo (fun p : ℝ × ℝ => (p.1, p.2 - a)) (Q1 ×ˢ Ioo a (a + δ)) (Q1 ×ˢ Ioo 0 δ) :=
    fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have mapR_J : MapsTo (fun p : ℝ × ℝ => (p.1, p.2 - a)) (Q1 ×ˢ Ioo a (a + δ)) (Q1 ×ˢ Ico 0 δ) :=
    fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have dsub : ∀ (f : ℝ → ℝ) (t : ℝ), deriv (fun s => f (s - a)) t = deriv f (t - a) :=
    fun f t => deriv_comp_sub_const f a t
  -- Glue C21_1D for a component (U or W)
  have glueC21 : ∀ {F F₁ F₂ : ℝ → ℝ → ℝ},
      (∀ q ∈ Q1, ∀ t ∈ Ico 0 S, F q t = F₁ q t) →
      (∀ q ∈ Q1, ∀ t ∈ Ioo a (a + δ), F q t = F₂ q (t - a)) →
      C21_1D (Ioo 0 S) (Ico 0 S) F₁ → C21_1D (Ioo 0 δ) (Ico 0 δ) F₂ →
      C21_1D (Ioo 0 (a + δ)) (Ico 0 (a + δ)) F := by
    intro F F₁ F₂ hL hR c₁ c₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine contOn_union_open_time covJ opJ1 opJ2 ?_ ?_
      · rw [intJ1]; exact c₁.1.congr (fun p hp => hL p.1 hp.1 p.2 hp.2)
      · rw [intJ2]; exact (c₂.1.comp csub.continuousOn mapR_J).congr (fun p hp => hR p.1 hp.1 p.2 hp.2)
    · intro t ht
      rcases covI ht with htL | htR
      · exact (c₁.2.1 t htL).congr (fun q hq => hL q hq t (Ioo_subset_Ico_self htL))
      · exact (c₂.2.1 (t - a) ⟨by linarith [htR.1], by linarith [htR.2]⟩).congr
          (fun q hq => hR q hq t htR)
    · refine contOn_union_open_time covI opI1 opI2 ?_ ?_
      · rw [intI1]; exact c₁.2.2.1.congr (fun p hp => d1_eq (fun q hq => hL q hq p.2 (Ioo_subset_Ico_self hp.2)) p.1 hp.1)
      · rw [intI2]; exact (c₂.2.2.1.comp csub.continuousOn mapR_I).congr
          (fun p hp => d1_eq (fun q hq => hR q hq p.2 hp.2) p.1 hp.1)
    · refine contOn_union_open_time covI opI1 opI2 ?_ ?_
      · rw [intI1]; exact c₁.2.2.2.1.congr (fun p hp => d2_eq (fun q hq => hL q hq p.2 (Ioo_subset_Ico_self hp.2)) p.1 hp.1)
      · rw [intI2]; exact (c₂.2.2.2.1.comp csub.continuousOn mapR_I).congr
          (fun p hp => d2_eq (fun q hq => hR q hq p.2 hp.2) p.1 hp.1)
    · intro q hq
      refine contDiffOn_of_locally_contDiffOn (fun t ht => ?_)
      rcases covI ht with htL | htR
      · refine ⟨Ioo 0 S, isOpen_Ioo, htL, ?_⟩
        rw [intI1]
        exact (c₁.2.2.2.2.1 q hq).congr (fun s hs => hL q hq s (Ioo_subset_Ico_self hs))
      · refine ⟨Ioo a (a + δ), isOpen_Ioo, htR, ?_⟩
        rw [intI2]
        exact ((c₂.2.2.2.2.1 q hq).comp (contDiffOn_id.sub contDiffOn_const)
          (fun s hs => ⟨by dsimp; linarith [hs.1], by dsimp; linarith [hs.2]⟩)).congr (fun s hs => hR q hq s hs)
    · refine contOn_union_open_time covI opI1 opI2 ?_ ?_
      · rw [intI1]; exact c₁.2.2.2.2.2.congr (fun p hp => td_eq isOpen_Ioo
          (fun r hr s hs => hL r hr s (Ioo_subset_Ico_self hs)) p.1 hp.1 p.2 hp.2)
      · rw [intI2]; exact (c₂.2.2.2.2.2.comp csub.continuousOn mapR_I).congr (fun p hp => by
          rw [td_eq isOpen_Ioo (fun r hr s hs => hR r hr s hs) p.1 hp.1 p.2 hp.2, dsub]; rfl)
  obtain ⟨hU1, hW1, cV1, cV1_1, cV1q, dV1t, cV1t, cW1_1, cW1q, hpos1, hpde1, hbc1, hini1⟩ := h₁
  obtain ⟨hU2, hW2, cV2, cV2_1, cV2q, dV2t, cV2t, cW2_1, cW2q, hpos2, hpde2, hbc2, _⟩ := h₂
  refine ⟨Un, Vn, Wn, glueC21 (fun q hq t ht => (eqL q hq t ht).1) (fun q hq t ht => (eqR q hq t ht).1) hU1 hU2,
    glueC21 (fun q hq t ht => (eqL q hq t ht).2.2) (fun q hq t ht => (eqR q hq t ht).2.2) hW1 hW2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContinuousOn Vn
    refine contOn_union_open_time covJ opJ1 opJ2 ?_ ?_
    · rw [intJ1]; exact cV1.congr (fun p hp => (eqL p.1 hp.1 p.2 hp.2).2.1)
    · rw [intJ2]; exact (cV2.comp csub.continuousOn mapR_J).congr (fun p hp => (eqR p.1 hp.1 p.2 hp.2).2.1)
  · -- ContDiffOn 1 (Vn · t)
    intro t ht
    rcases covI ht with htL | htR
    · exact (cV1_1 t htL).congr (fun q hq => (eqL q hq t (Ioo_subset_Ico_self htL)).2.1)
    · exact (cV2_1 (t - a) ⟨by linarith [htR.1], by linarith [htR.2]⟩).congr
        (fun q hq => (eqR q hq t htR).2.1)
  · -- ContinuousOn dd1 Vn
    refine contOn_union_open_time covI opI1 opI2 ?_ ?_
    · rw [intI1]; exact cV1q.congr (fun p hp => d1_eq (fun q hq => (eqL q hq p.2 (Ioo_subset_Ico_self hp.2)).2.1) p.1 hp.1)
    · rw [intI2]; exact (cV2q.comp csub.continuousOn mapR_I).congr
        (fun p hp => d1_eq (fun q hq => (eqR q hq p.2 hp.2).2.1) p.1 hp.1)
  · -- ContDiffOn 1 (Vn q) (Ico 0 (a + δ))
    intro q hq
    refine contDiffOn_of_locally_contDiffOn (fun t ht => ?_)
    rcases covJ ht with htL | htR
    · refine ⟨Iio S, isOpen_Iio, htL.2, ?_⟩
      have heq : Ico (0 : ℝ) (a + δ) ∩ Iio S = Ico 0 S := by
        ext x; simp only [mem_Ico, mem_inter_iff, mem_Iio]; constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hSext⟩, h2⟩
      rw [heq]
      exact (dV1t q hq).congr (fun s hs => (eqL q hq s hs).2.1)
    · refine ⟨Ioo a (a + δ), isOpen_Ioo, htR, ?_⟩
      rw [intJ2]
      exact ((dV2t q hq).comp (contDiffOn_id.sub contDiffOn_const)
        (fun s hs => ⟨by dsimp; linarith [hs.1], by dsimp; linarith [hs.2]⟩)).congr (fun s hs => (eqR q hq s hs).2.1)
  · -- ContinuousOn derivWithin (Vn p.1) (Ico 0 (a + δ))
    refine contOn_union_open_time covJ opJ1 opJ2 ?_ ?_
    · rw [intJ1]
      refine cV1t.congr ?_
      rintro ⟨q, t⟩ ⟨hq, ht⟩
      have hmem : Iio S ∈ 𝓝 t := isOpen_Iio.mem_nhds ht.2
      have heq : Ico (0 : ℝ) (a + δ) ∩ Iio S = Ico 0 S := by
        ext x; simp only [mem_Ico, mem_inter_iff, mem_Iio]; constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hSext⟩, h2⟩
      dsimp only
      rw [← derivWithin_inter hmem, heq]
      exact derivWithin_congr (fun s hs => (eqL q hq s hs).2.1) (eqL q hq t ht).2.1
    · rw [intJ2]
      refine (cV2t.comp csub.continuousOn mapR_J).congr ?_
      rintro ⟨q, t⟩ ⟨hq, ht⟩
      have hmem1 : Ico (0 : ℝ) (a + δ) ∈ 𝓝 t := Ico_mem_nhds (ha.trans ht.1) ht.2
      have hmem2 : Ico (0 : ℝ) δ ∈ 𝓝 (t - a) := Ico_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
      dsimp only [Function.comp_apply]
      rw [derivWithin_of_mem_nhds hmem1, derivWithin_of_mem_nhds hmem2]
      rw [td_eq isOpen_Ioo (fun r hr s hs => (eqR r hr s hs).2.1) q hq t ht, dsub]
  · -- ContDiffOn 1 (Wn · t) on J
    intro t ht
    rcases covJ ht with htL | htR
    · exact (cW1_1 t htL).congr (fun q hq => (eqL q hq t htL).2.2)
    · exact (cW2_1 (t - a) ⟨by linarith [htR.1], by linarith [htR.2]⟩).congr
        (fun q hq => (eqR q hq t htR).2.2)
  · -- ContinuousOn dd1 Wn on Q1 ×ˢ J
    refine contOn_union_open_time covJ opJ1 opJ2 ?_ ?_
    · rw [intJ1]; exact cW1q.congr (fun p hp => d1_eq (fun q hq => (eqL q hq p.2 hp.2).2.2) p.1 hp.1)
    · rw [intJ2]; exact (cW2q.comp csub.continuousOn mapR_J).congr
        (fun p hp => d1_eq (fun q hq => (eqR q hq p.2 hp.2).2.2) p.1 hp.1)
  · -- Positivity
    intro q hq t ht
    rcases covI ht with htL | htR
    · rw [(eqL q hq t (Ioo_subset_Ico_self htL)).1, (eqL q hq t (Ioo_subset_Ico_self htL)).2.1,
        (eqL q hq t (Ioo_subset_Ico_self htL)).2.2]
      exact hpos1 q hq t htL
    · rw [(eqR q hq t htR).1, (eqR q hq t htR).2.1, (eqR q hq t htR).2.2]
      exact hpos2 q hq (t - a) ⟨by linarith [htR.1], by linarith [htR.2]⟩
  · -- PDE
    intro q hq t ht
    have hqQ : q ∈ Q1 := Ico_subset_Icc_self hq
    rcases covI ht with htL | htR
    · have htJ := Ioo_subset_Ico_self htL
      rw [td_eq isOpen_Ioo (fun r hr s hs => (eqL r hr s (Ioo_subset_Ico_self hs)).1) q hqQ t htL,
        td_eq isOpen_Ioo (fun r hr s hs => (eqL r hr s (Ioo_subset_Ico_self hs)).2.1) q hqQ t htL,
        td_eq isOpen_Ioo (fun r hr s hs => (eqL r hr s (Ioo_subset_Ico_self hs)).2.2) q hqQ t htL,
        (eqL q hqQ t htJ).1, (eqL q hqQ t htJ).2.1, (eqL q hqQ t htJ).2.2,
        d1_eq (fun r hr => (eqL r hr t htJ).1) q hqQ, d2_eq (fun r hr => (eqL r hr t htJ).1) q hqQ,
        d1_eq (fun r hr => (eqL r hr t htJ).2.2) q hqQ, d2_eq (fun r hr => (eqL r hr t htJ).2.2) q hqQ]
      exact hpde1 q hq t htL
    · rw [td_eq isOpen_Ioo (fun r hr s hs => (eqR r hr s hs).1) q hqQ t htR, dsub,
        td_eq isOpen_Ioo (fun r hr s hs => (eqR r hr s hs).2.1) q hqQ t htR, dsub,
        td_eq isOpen_Ioo (fun r hr s hs => (eqR r hr s hs).2.2) q hqQ t htR, dsub,
        (eqR q hqQ t htR).1, (eqR q hqQ t htR).2.1, (eqR q hqQ t htR).2.2,
        d1_eq (fun r hr => (eqR r hr t htR).1) q hqQ, d2_eq (fun r hr => (eqR r hr t htR).1) q hqQ,
        d1_eq (fun r hr => (eqR r hr t htR).2.2) q hqQ, d2_eq (fun r hr => (eqR r hr t htR).2.2) q hqQ]
      exact hpde2 q hq (t - a) ⟨by linarith [htR.1], by linarith [htR.2]⟩
  · -- Neumann BC
    intro t ht
    have h1Q : (1 : ℝ) ∈ Q1 := ⟨by norm_num, le_rfl⟩
    rcases covI ht with htL | htR
    · have htJ := Ioo_subset_Ico_self htL
      rw [d1_eq (fun r hr => (eqL r hr t htJ).1) 1 h1Q, d1_eq (fun r hr => (eqL r hr t htJ).2.2) 1 h1Q]
      exact hbc1 t htL
    · rw [d1_eq (fun r hr => (eqR r hr t htR).1) 1 h1Q, d1_eq (fun r hr => (eqR r hr t htR).2.2) 1 h1Q]
      exact hbc2 (t - a) ⟨by linarith [htR.1], by linarith [htR.2]⟩
  · -- Initial data
    intro q hq
    have hqQ : q ∈ Q1 := Ico_subset_Icc_self hq
    have h0J : (0 : ℝ) ∈ Ico 0 S := ⟨le_rfl, hS⟩
    rw [(eqL q hqQ 0 h0J).1, (eqL q hqQ 0 h0J).2.1, (eqL q hqQ 0 h0J).2.2]
    exact hini1 q hq

private theorem glue_1d {U₀ V₀ W₀ : ℝ → ℝ}
    (hE : ∀ T : ℝ, 0 < T → ∃ U V W, Slab1D T U₀ V₀ W₀ U V W) :
    ∃ U V W, Global1D U₀ V₀ W₀ U V W := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  choose uu vv ww hsol using fun n : ℕ => hE ((n : ℝ) + 1) (hpos n)
  let U (q t : ℝ) := uu ⌊t⌋₊ q t
  let V (q t : ℝ) := vv ⌊t⌋₊ q t
  let W (q t : ℝ) := ww ⌊t⌋₊ q t
  have agree : ∀ n : ℕ, ∀ q ∈ Q1, ∀ t ∈ Ico (0 : ℝ) ((n : ℝ) + 1),
      U q t = uu n q t ∧ V q t = vv n q t ∧ W q t = ww n q t := fun n q hq t ht =>
    overlap_unique_1d (hpos _) (hpos n) (hsol ⌊t⌋₊) (hsol n) q hq t
      ⟨ht.1, lt_min (Nat.lt_floor_add_one t) ht.2⟩
  have cont_slabs : ∀ {f : ℝ × ℝ → ℝ} {J : Set ℝ},
      (∀ n : ℕ, ContinuousOn f (Q1 ×ˢ (J ∩ Iio ((n : ℝ) + 1)))) → ContinuousOn f (Q1 ×ˢ J) := by
    intro f J h ⟨q, t⟩ ⟨hq, ht⟩
    have hc := h ⌊t⌋₊ (q, t) ⟨hq, ht, Nat.lt_floor_add_one t⟩
    refine hc.mono_of_mem_nhdsWithin ?_
    refine mem_of_superset
      (inter_mem_nhdsWithin _ ((isOpen_Iio.preimage continuous_snd).mem_nhds (Nat.lt_floor_add_one t))) ?_
    rintro ⟨r, s⟩ ⟨⟨hr, hs⟩, hs'⟩
    exact ⟨hr, hs, hs'⟩
  have cd_slabs : ∀ {f : ℝ → ℝ} {J : Set ℝ},
      (∀ n : ℕ, ContDiffOn ℝ 1 f (J ∩ Iio ((n : ℝ) + 1))) → ContDiffOn ℝ 1 f J := fun h =>
    contDiffOn_of_locally_contDiffOn (fun t _ => ⟨Iio ((⌊t⌋₊ : ℝ) + 1), isOpen_Iio, Nat.lt_floor_add_one t, h _⟩)
  have d1_eq : ∀ {f g : ℝ → ℝ},
      (∀ q ∈ Q1, f q = g q) → ∀ q ∈ Q1, dd1 f q = dd1 g q := fun he q hq =>
    derivWithin_congr (fun r hr => he r hr) (he q hq)
  have d2_eq : ∀ {f g : ℝ → ℝ},
      (∀ q ∈ Q1, f q = g q) → ∀ q ∈ Q1, dd2 f q = dd2 g q := fun he q hq =>
    derivWithin_congr (fun r hr => d1_eq he r hr) (d1_eq he q hq)
  have td_eq : ∀ {f g : ℝ → ℝ → ℝ} {n : ℕ},
      (∀ q ∈ Q1, ∀ t ∈ Ioo (0 : ℝ) ((n : ℝ) + 1), f q t = g q t) →
      ∀ q ∈ Q1, ∀ t ∈ Ioo (0 : ℝ) ((n : ℝ) + 1), deriv (f q) t = deriv (g q) t := fun he q hq t ht =>
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) (fun s hs => he q hq s hs))
  have glueC21_g : ∀ {F : ℝ → ℝ → ℝ} {Fn : ℕ → ℝ → ℝ → ℝ},
      (∀ n : ℕ, ∀ q ∈ Q1, ∀ t ∈ Ico (0 : ℝ) ((n : ℝ) + 1), F q t = Fn n q t) →
      (∀ n : ℕ, C21_1D (Ioo 0 ((n : ℝ) + 1)) (Ico 0 ((n : ℝ) + 1)) (Fn n)) →
      C21_1D (Ioi 0) (Ici 0) F := by
    intro F Fn hag hc
    refine ⟨cont_slabs (fun n => by rw [Ici_inter_Iio]; exact (hc n).1.congr (fun p hp => hag n p.1 hp.1 p.2 hp.2)),
      fun t ht => ((hc ⌊t⌋₊).2.1 t ⟨ht, Nat.lt_floor_add_one t⟩).congr
        (fun q hq => hag ⌊t⌋₊ q hq t ⟨ht.le, Nat.lt_floor_add_one t⟩),
      cont_slabs (fun n => by
        rw [Ioi_inter_Iio]
        exact (hc n).2.2.1.congr (fun p hp => d1_eq (fun q hq => hag n q hq p.2 (Ioo_subset_Ico_self hp.2)) p.1 hp.1)),
      cont_slabs (fun n => by
        rw [Ioi_inter_Iio]
        exact (hc n).2.2.2.1.congr (fun p hp => d2_eq (fun q hq => hag n q hq p.2 (Ioo_subset_Ico_self hp.2)) p.1 hp.1)),
      fun q hq => cd_slabs (fun n => by
        rw [Ioi_inter_Iio]
        exact ((hc n).2.2.2.2.1 q hq).congr (fun s hs => hag n q hq s (Ioo_subset_Ico_self hs))),
      cont_slabs (fun n => by
        rw [Ioi_inter_Iio]
        exact (hc n).2.2.2.2.2.congr (fun p hp => td_eq
          (fun r hr s hs => hag n r hr s (Ioo_subset_Ico_self hs)) p.1 hp.1 p.2 hp.2))⟩
  refine ⟨U, V, W,
    glueC21_g (fun n q hq t ht => (agree n q hq t ht).1) (fun n => (hsol n).1),
    glueC21_g (fun n q hq t ht => (agree n q hq t ht).2.2) (fun n => (hsol n).2.1),
    cont_slabs (fun n => by rw [Ici_inter_Iio]; exact (hsol n).2.2.1.congr (fun p hp => (agree n p.1 hp.1 p.2 hp.2).2.1)),
    fun t ht => ((hsol ⌊t⌋₊).2.2.2.1 t ⟨ht, Nat.lt_floor_add_one t⟩).congr
      (fun q hq => (agree ⌊t⌋₊ q hq t ⟨ht.le, Nat.lt_floor_add_one t⟩).2.1),
    cont_slabs (fun n => by
      rw [Ioi_inter_Iio]
      exact (hsol n).2.2.2.2.1.congr (fun p hp => d1_eq
        (fun q hq => (agree n q hq p.2 (Ioo_subset_Ico_self hp.2)).2.1) p.1 hp.1)),
    fun q hq => cd_slabs (fun n => by
      rw [Ici_inter_Iio]
      exact ((hsol n).2.2.2.2.2.1 q hq).congr (fun s hs => (agree n q hq s hs).2.1)),
    cont_slabs (fun n => by
      have c := (hsol n).2.2.2.2.2.2.1
      rw [← Ici_inter_Iio] at c
      refine c.congr ?_
      rintro ⟨q, t⟩ ⟨hq, ht, htc⟩
      dsimp only
      rw [← derivWithin_inter (isOpen_Iio.mem_nhds htc), Ici_inter_Iio]
      exact derivWithin_congr (fun s hs => (agree n q hq s hs).2.1) (agree n q hq t ⟨ht, htc⟩).2.1),
    fun t ht => ((hsol ⌊t⌋₊).2.2.2.2.2.2.2.1 t ⟨ht, Nat.lt_floor_add_one t⟩).congr
      (fun q hq => (agree ⌊t⌋₊ q hq t ⟨ht, Nat.lt_floor_add_one t⟩).2.2),
    cont_slabs (fun n => by
      rw [Ici_inter_Iio]
      exact (hsol n).2.2.2.2.2.2.2.2.1.congr (fun p hp => d1_eq (fun q hq => (agree n q hq p.2 hp.2).2.2) p.1 hp.1)),
    fun q hq t ht => by
      have hnt : t ∈ Ioo 0 ((⌊t⌋₊ : ℝ) + 1) := ⟨ht, Nat.lt_floor_add_one t⟩
      have hag := agree ⌊t⌋₊ q hq t (Ioo_subset_Ico_self hnt)
      rw [hag.1, hag.2.1, hag.2.2]; exact (hsol ⌊t⌋₊).2.2.2.2.2.2.2.2.2.1 q hq t hnt,
    fun q hq t ht => by
      have hqQ : q ∈ Q1 := Ico_subset_Icc_self hq
      have hnt : t ∈ Ioo 0 ((⌊t⌋₊ : ℝ) + 1) := ⟨ht, Nat.lt_floor_add_one t⟩
      have hntJ := Ioo_subset_Ico_self hnt
      rw [td_eq (fun r hr s hs => (agree ⌊t⌋₊ r hr s (Ioo_subset_Ico_self hs)).1) q hqQ t hnt,
        td_eq (fun r hr s hs => (agree ⌊t⌋₊ r hr s (Ioo_subset_Ico_self hs)).2.1) q hqQ t hnt,
        td_eq (fun r hr s hs => (agree ⌊t⌋₊ r hr s (Ioo_subset_Ico_self hs)).2.2) q hqQ t hnt,
        (agree ⌊t⌋₊ q hqQ t hntJ).1, (agree ⌊t⌋₊ q hqQ t hntJ).2.1, (agree ⌊t⌋₊ q hqQ t hntJ).2.2,
        d1_eq (fun r hr => (agree ⌊t⌋₊ r hr t hntJ).1) q hqQ,
        d2_eq (fun r hr => (agree ⌊t⌋₊ r hr t hntJ).1) q hqQ,
        d1_eq (fun r hr => (agree ⌊t⌋₊ r hr t hntJ).2.2) q hqQ,
        d2_eq (fun r hr => (agree ⌊t⌋₊ r hr t hntJ).2.2) q hqQ]
      exact (hsol ⌊t⌋₊).2.2.2.2.2.2.2.2.2.2.1 q hq t hnt,
    fun t ht => by
      have h1Q : (1 : ℝ) ∈ Q1 := ⟨by norm_num, le_rfl⟩
      have hnt : t ∈ Ioo 0 ((⌊t⌋₊ : ℝ) + 1) := ⟨ht, Nat.lt_floor_add_one t⟩
      have hntJ := Ioo_subset_Ico_self hnt
      rw [d1_eq (fun r hr => (agree ⌊t⌋₊ r hr t hntJ).1) 1 h1Q,
        d1_eq (fun r hr => (agree ⌊t⌋₊ r hr t hntJ).2.2) 1 h1Q]
      exact (hsol ⌊t⌋₊).2.2.2.2.2.2.2.2.2.2.2.1 t hnt,
    fun q hq => by
      have hqQ : q ∈ Q1 := Ico_subset_Icc_self hq
      have h0 : (0 : ℝ) ∈ Ico 0 ((0 : ℕ) + 1 : ℝ) := ⟨le_rfl, by norm_num⟩
      rw [(agree 0 q hqQ 0 h0).1, (agree 0 q hqQ 0 h0).2.1, (agree 0 q hqQ 0 h0).2.2]
      exact (hsol 0).2.2.2.2.2.2.2.2.2.2.2.2 q hq⟩

/-! ### Part 3: 1D-to-2D radial classical bridge (`q = ‖x‖²`) -/

private theorem sq_mem_Q1 {x : R2} (hx : x ∈ closedDisk 1) : ‖x‖ ^ 2 ∈ Q1 := by
  have h1 : ‖x‖ ≤ 1 := by simpa [closedDisk, mem_closedBall] using hx
  exact ⟨sq_nonneg _, by nlinarith [norm_nonneg x]⟩

private theorem sq_mem_Ico {x : R2} (hx : x ∈ disk 1) : ‖x‖ ^ 2 ∈ Ico (0 : ℝ) 1 := by
  have h1 : ‖x‖ < 1 := by simpa [disk, mem_ball] using hx
  exact ⟨sq_nonneg _, by nlinarith [norm_nonneg x]⟩

private theorem uniqueDiffOn_closedDisk1 : UniqueDiffOn ℝ (closedDisk 1) :=
  uniqueDiffOn_convex (convex_closedBall (0 : R2) 1)
    ⟨0, (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall)
      (mem_ball_self (by norm_num : (0 : ℝ) < 1))⟩

private def innerCLM : R2 →L[ℝ] (R2 →L[ℝ] ℝ) := innerSL ℝ

private theorem hasFDerivWithinAt_norm_sq_real (x : R2) :
    HasFDerivWithinAt (fun y : R2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) (closedDisk 1) x := by
  have h2 : (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x := by
    ext v
    simp [two_smul]
  rw [← h2]
  exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.hasFDerivWithinAt

private theorem fderivWithin_comp_sq {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Q1)
    {x : R2} (hx : x ∈ closedDisk 1) :
    fderivWithin ℝ (fun y : R2 => g (‖y‖ ^ 2)) (closedDisk 1) x =
      dd1 g (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x) := by
  have hsq := hasFDerivWithinAt_norm_sq_real x
  have hd : HasDerivWithinAt g (dd1 g (‖x‖ ^ 2)) Q1 (‖x‖ ^ 2) :=
    (hg.differentiableOn (by norm_num) (‖x‖ ^ 2) (sq_mem_Q1 hx)).hasDerivWithinAt
  have hcomp : HasFDerivWithinAt (fun y : R2 => g (‖y‖ ^ 2))
      (dd1 g (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) (closedDisk 1) x :=
    hd.comp_hasFDerivWithinAt x hsq (fun y hy => sq_mem_Q1 hy)
  exact hcomp.fderivWithin (uniqueDiffOn_closedDisk1 x hx)

private theorem fderivWithin2_comp_sq {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g Q1)
    {x : R2} (hx : x ∈ closedDisk 1) :
    fderivWithin ℝ (fun y : R2 => fderivWithin ℝ (fun z : R2 => g (‖z‖ ^ 2)) (closedDisk 1) y)
      (closedDisk 1) x =
      (dd2 g (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)).smulRight ((2 : ℝ) • innerSL ℝ x) +
      dd1 g (‖x‖ ^ 2) • ((2 : ℝ) • innerCLM) := by
  have hg1 : ContDiffOn ℝ 1 g Q1 := hg.of_le (by norm_num)
  have hgd1 : ContDiffOn ℝ 1 (dd1 g) Q1 :=
    hg.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) (by norm_num)
  have heq : EqOn (fun y : R2 => fderivWithin ℝ (fun z : R2 => g (‖z‖ ^ 2)) (closedDisk 1) y)
      (fun y : R2 => dd1 g (‖y‖ ^ 2) • ((2 : ℝ) • innerSL ℝ y)) (closedDisk 1) :=
    fun y hy => fderivWithin_comp_sq hg1 hy
  rw [fderivWithin_congr heq (heq hx)]
  have hsq := hasFDerivWithinAt_norm_sq_real x
  have hd1 : HasDerivWithinAt (dd1 g) (dd2 g (‖x‖ ^ 2)) Q1 (‖x‖ ^ 2) :=
    (hgd1.differentiableOn (by norm_num) (‖x‖ ^ 2) (sq_mem_Q1 hx)).hasDerivWithinAt
  have hA : HasFDerivWithinAt (fun y : R2 => dd1 g (‖y‖ ^ 2))
      (dd2 g (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) (closedDisk 1) x :=
    hd1.comp_hasFDerivWithinAt x hsq (fun y hy => sq_mem_Q1 hy)
  have hB : HasFDerivWithinAt (fun y : R2 => (2 : ℝ) • innerSL ℝ y)
      ((2 : ℝ) • innerCLM) (closedDisk 1) x :=
    (innerCLM.hasFDerivAt.const_smul (2 : ℝ)).hasFDerivWithinAt
  have hprod : HasFDerivWithinAt (fun y : R2 => dd1 g (‖y‖ ^ 2) • ((2 : ℝ) • innerSL ℝ y))
      (dd1 g (‖x‖ ^ 2) • ((2 : ℝ) • innerCLM) +
        (dd2 g (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)).smulRight ((2 : ℝ) • innerSL ℝ x))
      (closedDisk 1) x := hA.smul hB
  rw [hprod.fderivWithin (uniqueDiffOn_closedDisk1 x hx)]
  ext v w
  simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem partialDeriv_comp_sq {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Q1)
    {x : R2} (hx : x ∈ disk 1) (i : Fin 2) :
    partialDeriv i (fun y : R2 => g (‖y‖ ^ 2)) x = 2 * x i * dd1 g (‖x‖ ^ 2) := by
  have nh : closedDisk 1 ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  unfold partialDeriv
  rw [← fderivWithin_of_mem_nhds nh, fderivWithin_comp_sq hg (ball_subset_closedBall hx)]
  simp [basisVec, EuclideanSpace.inner_single_right]
  ring

private theorem laplacian_comp_sq {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g Q1)
    {x : R2} (hx : x ∈ disk 1) :
    laplacian (fun y : R2 => g (‖y‖ ^ 2)) x =
      4 * (‖x‖ ^ 2 * dd2 g (‖x‖ ^ 2) + dd1 g (‖x‖ ^ 2)) := by
  have hg1 : ContDiffOn ℝ 1 g Q1 := hg.of_le (by norm_num)
  have hgd1 : ContDiffOn ℝ 1 (dd1 g) Q1 :=
    hg.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) (by norm_num)
  have nh : closedDisk 1 ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hterm : ∀ i : Fin 2,
      partialDeriv i (partialDeriv i (fun y : R2 => g (‖y‖ ^ 2))) x =
        2 * dd1 g (‖x‖ ^ 2) + 4 * x i ^ 2 * dd2 g (‖x‖ ^ 2) := by
    intro i
    have hev : partialDeriv i (fun y : R2 => g (‖y‖ ^ 2)) =ᶠ[𝓝 x]
        fun y : R2 => 2 * y i * dd1 g (‖y‖ ^ 2) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact partialDeriv_comp_sq hg1 hy i
    change fderiv ℝ (partialDeriv i (fun y : R2 => g (‖y‖ ^ 2))) x (basisVec i) = _
    rw [hev.fderiv_eq]
    have hcoord : HasFDerivAt (fun y : R2 => (2 : ℝ) * y i)
        ((2 : ℝ) • (EuclideanSpace.proj i : R2 →L[ℝ] ℝ)) x :=
      ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt).const_mul 2
    have hdg : HasFDerivAt (fun y : R2 => dd1 g (‖y‖ ^ 2))
        (dd2 g (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x := by
      have hdw := ((hgd1.differentiableOn (by norm_num) (‖x‖ ^ 2)
        (sq_mem_Q1 (ball_subset_closedBall hx))).hasDerivWithinAt).comp_hasFDerivWithinAt x
        (hasFDerivWithinAt_norm_sq_real x) (fun y hy => sq_mem_Q1 hy)
      exact hdw.hasFDerivAt nh
    have hmul : HasFDerivAt (fun y : R2 => 2 * y i * dd1 g (‖y‖ ^ 2))
        ((2 * x i) • (dd2 g (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) +
          dd1 g (‖x‖ ^ 2) • ((2 : ℝ) • (EuclideanSpace.proj i : R2 →L[ℝ] ℝ))) x :=
      hcoord.mul hdg
    rw [hmul.fderiv]
    simp [basisVec, EuclideanSpace.inner_single_right]
    ring
  unfold laplacian
  simp_rw [hterm]
  have hnorm : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  rw [← hnorm]; ring

private theorem chemotaxisDiv_comp_sq {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g Q1) (hh : ContDiffOn ℝ 2 h Q1)
    {x : R2} (hx : x ∈ disk 1) :
    chemotaxisDiv (fun y : R2 => g (‖y‖ ^ 2)) (fun y : R2 => h (‖y‖ ^ 2)) x =
      4 * (‖x‖ ^ 2 * dd1 g (‖x‖ ^ 2) * dd1 h (‖x‖ ^ 2) +
        g (‖x‖ ^ 2) * (‖x‖ ^ 2 * dd2 h (‖x‖ ^ 2) + dd1 h (‖x‖ ^ 2))) := by
  have hg1 : ContDiffOn ℝ 1 g Q1 := hg.of_le (by norm_num)
  have hh1 : ContDiffOn ℝ 1 h Q1 := hh.of_le (by norm_num)
  have hhd1 : ContDiffOn ℝ 1 (dd1 h) Q1 :=
    hh.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) (by norm_num)
  have nh : closedDisk 1 ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hterm : ∀ i : Fin 2,
      partialDeriv i (fun y : R2 => g (‖y‖ ^ 2) * partialDeriv i (fun z : R2 => h (‖z‖ ^ 2)) y) x =
        4 * x i ^ 2 * dd1 g (‖x‖ ^ 2) * dd1 h (‖x‖ ^ 2) +
        g (‖x‖ ^ 2) * (2 * dd1 h (‖x‖ ^ 2) + 4 * x i ^ 2 * dd2 h (‖x‖ ^ 2)) := by
    intro i
    have hev : (fun y : R2 => g (‖y‖ ^ 2) * partialDeriv i (fun z : R2 => h (‖z‖ ^ 2)) y) =ᶠ[𝓝 x]
        fun y : R2 => g (‖y‖ ^ 2) * (2 * y i * dd1 h (‖y‖ ^ 2)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [partialDeriv_comp_sq hh1 hy i]
    change fderiv ℝ (fun y : R2 => g (‖y‖ ^ 2) * partialDeriv i (fun z : R2 => h (‖z‖ ^ 2)) y) x
      (basisVec i) = _
    rw [hev.fderiv_eq]
    have hdg : HasFDerivAt (fun y : R2 => g (‖y‖ ^ 2))
        (dd1 g (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x := by
      have hdw := ((hg1.differentiableOn (by norm_num) (‖x‖ ^ 2)
        (sq_mem_Q1 (ball_subset_closedBall hx))).hasDerivWithinAt).comp_hasFDerivWithinAt x
        (hasFDerivWithinAt_norm_sq_real x) (fun y hy => sq_mem_Q1 hy)
      exact hdw.hasFDerivAt nh
    have hcoord : HasFDerivAt (fun y : R2 => (2 : ℝ) * y i)
        ((2 : ℝ) • (EuclideanSpace.proj i : R2 →L[ℝ] ℝ)) x :=
      ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt).const_mul 2
    have hdh : HasFDerivAt (fun y : R2 => dd1 h (‖y‖ ^ 2))
        (dd2 h (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x := by
      have hdw := ((hhd1.differentiableOn (by norm_num) (‖x‖ ^ 2)
        (sq_mem_Q1 (ball_subset_closedBall hx))).hasDerivWithinAt).comp_hasFDerivWithinAt x
        (hasFDerivWithinAt_norm_sq_real x) (fun y hy => sq_mem_Q1 hy)
      exact hdw.hasFDerivAt nh
    have hmul : HasFDerivAt (fun y : R2 => g (‖y‖ ^ 2) * (2 * y i * dd1 h (‖y‖ ^ 2)))
        (g (‖x‖ ^ 2) • ((2 * x i) • (dd2 h (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) +
            dd1 h (‖x‖ ^ 2) • ((2 : ℝ) • (EuclideanSpace.proj i : R2 →L[ℝ] ℝ))) +
          (2 * x i * dd1 h (‖x‖ ^ 2)) • (dd1 g (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x))) x :=
      hdg.mul (hcoord.mul hdh)
    rw [hmul.fderiv]
    simp [basisVec, EuclideanSpace.inner_single_right]
    ring
  unfold chemotaxisDiv
  simp_rw [hterm]
  have hnorm : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  rw [← hnorm]; ring

private theorem global1D_to_2D {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ}
    (h : Global1D U₀ V₀ W₀ U V W) :
    IsRadialClassicalSolution 1 (fun x => U₀ (‖x‖ ^ 2)) (fun x => V₀ (‖x‖ ^ 2))
      (fun x => W₀ (‖x‖ ^ 2)) (fun x t => U (‖x‖ ^ 2) t) (fun x t => V (‖x‖ ^ 2) t)
      (fun x t => W (‖x‖ ^ 2) t) := by
  obtain ⟨hU, hW, cV, cV1, cVq, dVt, cVt, cW1, cWq, hpos, hpde, hbc, hini⟩ := h
  have csq : Continuous (fun p : R2 × ℝ => (‖p.1‖ ^ 2, p.2)) := by fun_prop
  have mapJ : MapsTo (fun p : R2 × ℝ => (‖p.1‖ ^ 2, p.2)) (closedDisk 1 ×ˢ Ici 0) (Q1 ×ˢ Ici 0) :=
    fun p hp => ⟨sq_mem_Q1 hp.1, hp.2⟩
  have mapI : MapsTo (fun p : R2 × ℝ => (‖p.1‖ ^ 2, p.2)) (closedDisk 1 ×ˢ Ioi 0) (Q1 ×ˢ Ioi 0) :=
    fun p hp => ⟨sq_mem_Q1 hp.1, hp.2⟩
  have cinner : Continuous (fun p : R2 × ℝ => (2 : ℝ) • innerSL ℝ p.1) :=
    (innerCLM.continuous.comp continuous_fst).const_smul (2 : ℝ)
  have mkC21 : ∀ {F : ℝ → ℝ → ℝ}, C21_1D (Ioi 0) (Ici 0) F → IsC21 1 (fun x t => F (‖x‖ ^ 2) t) := by
    intro F cF
    refine ⟨(cF.1.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)).comp csq.continuousOn mapI,
      fun t ht => (cF.2.1 t ht).comp (contDiff_norm_sq ℝ).contDiffOn (fun x hx => sq_mem_Q1 hx),
      ?_, ?_,
      fun x hx => cF.2.2.2.2.1 (‖x‖ ^ 2) (sq_mem_Q1 hx),
      cF.2.2.2.2.2.comp csq.continuousOn mapI⟩
    · refine ((cF.2.2.1.comp csq.continuousOn mapI).smul cinner.continuousOn).congr ?_
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact fderivWithin_comp_sq ((cF.2.1 t ht).of_le (by norm_num)) hx
    · have c1 := cF.2.2.1.comp csq.continuousOn mapI
      have c2 := cF.2.2.2.1.comp csq.continuousOn mapI
      have hterm1 : ContinuousOn
          (fun p : R2 × ℝ => (dd2 (F · p.2) (‖p.1‖ ^ 2) • ((2 : ℝ) • innerSL ℝ p.1)).smulRight
            ((2 : ℝ) • innerSL ℝ p.1)) (closedDisk 1 ×ˢ Ioi 0) := by
        have hsmul := c2.smul cinner.continuousOn
        have hcomp := (ContinuousLinearMap.smulRightL ℝ R2 (R2 →L[ℝ] ℝ)).continuous₂.comp_continuousOn
          (hsmul.prodMk cinner.continuousOn)
        exact hcomp
      have hterm2 : ContinuousOn
          (fun p : R2 × ℝ => dd1 (F · p.2) (‖p.1‖ ^ 2) •
            ((2 : ℝ) • innerCLM)) (closedDisk 1 ×ˢ Ioi 0) :=
        c1.smul continuousOn_const
      refine (hterm1.add hterm2).congr ?_
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact fderivWithin2_comp_sq (cF.2.1 t ht) hx
  refine ⟨mkC21 hU, hU.1.comp csq.continuousOn mapJ, ?_, cV.comp csq.continuousOn mapJ,
    fun x hx => dVt (‖x‖ ^ 2) (sq_mem_Q1 hx), cVt.comp csq.continuousOn mapJ,
    mkC21 hW, hW.1.comp csq.continuousOn mapJ,
    fun t ht => (cW1 t ht).comp (contDiff_norm_sq ℝ).contDiffOn (fun x hx => sq_mem_Q1 hx),
    ((cWq.comp csq.continuousOn mapJ).smul cinner.continuousOn).congr
      (fun p hp => fderivWithin_comp_sq (cW1 p.2 hp.2) hp.1),
    fun t _ => ⟨fun x _ y _ hxy => by simp [hxy], fun x _ y _ hxy => by simp [hxy],
      fun x _ y _ hxy => by simp [hxy]⟩,
    fun x hx t ht => hpos (‖x‖ ^ 2) (sq_mem_Q1 hx) t ht,
    ?_, ?_, fun x hx => hini (‖x‖ ^ 2) (sq_mem_Ico hx)⟩
  · -- IsC11 1 v
    refine ⟨(cV.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)).comp csq.continuousOn mapI,
      fun t ht => (cV1 t ht).comp (contDiff_norm_sq ℝ).contDiffOn (fun x hx => sq_mem_Q1 hx),
      ((cVq.comp csq.continuousOn mapI).smul cinner.continuousOn).congr
        (fun p hp => fderivWithin_comp_sq (cV1 p.2 hp.2) hp.1),
      fun x hx => (dVt (‖x‖ ^ 2) (sq_mem_Q1 hx)).mono Ioi_subset_Ici_self,
      (cVt.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)).comp csq.continuousOn mapI |>.congr
        (fun p hp => (derivWithin_of_mem_nhds (Ici_mem_nhds hp.2)).symm)⟩
  · -- 2D PDE on disk 1 × Ioi 0
    intro x hx t ht
    obtain ⟨pU, pV, pW⟩ := hpde (‖x‖ ^ 2) (sq_mem_Ico hx) t ht
    rw [laplacian_comp_sq (hU.2.1 t ht) hx, chemotaxisDiv_comp_sq (hU.2.1 t ht) (hW.2.1 t ht) hx,
      laplacian_comp_sq (hW.2.1 t ht) hx]
    exact ⟨by linarith only [pU], pV, pW⟩
  · -- 2D Neumann BC on boundaryCircle 1 × Ioi 0
    intro x hx t ht
    have hxn : ‖x‖ = 1 := by simpa [boundaryCircle, mem_sphere] using hx
    have hxc : x ∈ closedDisk 1 := sphere_subset_closedBall hx
    obtain ⟨bU, bW⟩ := hbc t ht
    unfold outwardNormalDeriv
    rw [fderivWithin_comp_sq ((hU.2.1 t ht).of_le (by norm_num)) hxc,
      fderivWithin_comp_sq ((hW.2.1 t ht).of_le (by norm_num)) hxc]
    simp [hxn, bU, bW]

/-! ### Part 4: Hypotheses and Main theorem (`H1 → H2 → OMA.R_arxiv_2502_13411_R1.H1`) -/

def H1 : Prop :=
  ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧
  let Q := Icc (0 : ℝ) 1; let I := Ioo (0 : ℝ) δ; let J := Ico (0 : ℝ) δ
  let d1 (g : ℝ → ℝ) := derivWithin g Q
  let d2 (g : ℝ → ℝ) := derivWithin (d1 g) Q
  let C21 (g : ℝ → ℝ → ℝ) : Prop :=
    ContinuousOn (uncurry g) (Q ×ˢ J) ∧ (∀ t ∈ I, ContDiffOn ℝ 2 (g · t) Q) ∧
    ContinuousOn (fun p : ℝ × ℝ => d1 (g · p.2) p.1) (Q ×ˢ I) ∧
    ContinuousOn (fun p : ℝ × ℝ => d2 (g · p.2) p.1) (Q ×ˢ I) ∧
    (∀ q ∈ Q, ContDiffOn ℝ 1 (g q) I) ∧ ContinuousOn (fun p : ℝ × ℝ => deriv (g p.1) p.2) (Q ×ˢ I)
  ∀ U₀ V₀ W₀ : ℝ → ℝ,
    ContDiffOn ℝ 2 U₀ Q → ContDiffOn ℝ 1 V₀ Q → ContDiffOn ℝ 2 W₀ Q →
    (∀ q ∈ Q, 0 < U₀ q ∧ 0 < V₀ q ∧ 0 < W₀ q) → d1 U₀ 1 = 0 → d1 W₀ 1 = 0 →
    (∀ q ∈ Q, U₀ q ≤ M ∧ |d1 U₀ q| ≤ M ∧ |d2 U₀ q| ≤ M ∧ V₀ q ≤ M ∧ |d1 V₀ q| ≤ M ∧
      W₀ q ≤ M ∧ |d1 W₀ q| ≤ M ∧ |d2 W₀ q| ≤ M) →
    ∃ U V W : ℝ → ℝ → ℝ,
      C21 U ∧ C21 W ∧ ContinuousOn (uncurry V) (Q ×ˢ J) ∧
      (∀ t ∈ I, ContDiffOn ℝ 1 (V · t) Q) ∧
      ContinuousOn (fun p : ℝ × ℝ => d1 (V · p.2) p.1) (Q ×ˢ I) ∧
      (∀ q ∈ Q, ContDiffOn ℝ 1 (V q) J) ∧
      ContinuousOn (fun p : ℝ × ℝ => derivWithin (V p.1) J p.2) (Q ×ˢ J) ∧
      (∀ t ∈ J, ContDiffOn ℝ 1 (W · t) Q) ∧
      ContinuousOn (fun p : ℝ × ℝ => d1 (W · p.2) p.1) (Q ×ˢ J) ∧
      (∀ q ∈ Q, ∀ t ∈ I, 0 < U q t ∧ 0 < V q t ∧ 0 < W q t) ∧
      (∀ q ∈ Ico (0 : ℝ) 1, ∀ t ∈ I,
        deriv (U q) t = 4 * (q * d2 (U · t) q + d1 (U · t) q - q * d1 (U · t) q * d1 (W · t) q -
          U q t * (q * d2 (W · t) q + d1 (W · t) q)) ∧
        deriv (V q) t = -V q t + U q t ∧
        deriv (W q) t = 4 * (q * d2 (W · t) q + d1 (W · t) q) - W q t + V q t) ∧
      (∀ t ∈ I, d1 (U · t) 1 = 0 ∧ d1 (W · t) 1 = 0) ∧
      (∀ q ∈ Ico (0 : ℝ) 1, U q 0 = U₀ q ∧ V q 0 = V₀ q ∧ W q 0 = W₀ q)

def H2 : Prop :=
  let d : ℝ := 1 / 1000000000000
  let k : ℝ := 20 * d / (1 + d) ^ 2
  let U₀ : ℝ → ℝ := fun q => 20 * (1 + d) * d / (q + d) ^ 2 + k * (1 - 4 * q + 3 * q ^ 2)
  let W₀ : ℝ → ℝ := fun q => 11 + 5 * (q - (1 + d) * Real.log (q + d)) + k * (1 - q) ^ 3 / 12
  let Q := Icc (0 : ℝ) 1
  let d1 (g : ℝ → ℝ) := derivWithin g Q
  let d2 (g : ℝ → ℝ) := derivWithin (d1 g) Q
  ∀ ε T : ℝ, 0 < ε → ε < T → ∃ M : ℝ, 0 < M ∧
  ∀ S : ℝ, ε < S → S ≤ T →
    let I := Ioo (0 : ℝ) S; let J := Ico (0 : ℝ) S
    let C21 (g : ℝ → ℝ → ℝ) : Prop :=
      ContinuousOn (uncurry g) (Q ×ˢ J) ∧ (∀ t ∈ I, ContDiffOn ℝ 2 (g · t) Q) ∧
      ContinuousOn (fun p : ℝ × ℝ => d1 (g · p.2) p.1) (Q ×ˢ I) ∧
      ContinuousOn (fun p : ℝ × ℝ => d2 (g · p.2) p.1) (Q ×ˢ I) ∧
      (∀ q ∈ Q, ContDiffOn ℝ 1 (g q) I) ∧ ContinuousOn (fun p : ℝ × ℝ => deriv (g p.1) p.2) (Q ×ˢ I)
    ∀ U V W : ℝ → ℝ → ℝ,
      C21 U → C21 W → ContinuousOn (uncurry V) (Q ×ˢ J) →
      (∀ t ∈ I, ContDiffOn ℝ 1 (V · t) Q) →
      ContinuousOn (fun p : ℝ × ℝ => d1 (V · p.2) p.1) (Q ×ˢ I) →
      (∀ q ∈ Q, ContDiffOn ℝ 1 (V q) J) →
      ContinuousOn (fun p : ℝ × ℝ => derivWithin (V p.1) J p.2) (Q ×ˢ J) →
      (∀ t ∈ J, ContDiffOn ℝ 1 (W · t) Q) →
      ContinuousOn (fun p : ℝ × ℝ => d1 (W · p.2) p.1) (Q ×ˢ J) →
      (∀ q ∈ Q, ∀ t ∈ I, 0 < U q t ∧ 0 < V q t ∧ 0 < W q t) →
      (∀ q ∈ Ico (0 : ℝ) 1, ∀ t ∈ I,
        deriv (U q) t = 4 * (q * d2 (U · t) q + d1 (U · t) q - q * d1 (U · t) q * d1 (W · t) q -
          U q t * (q * d2 (W · t) q + d1 (W · t) q)) ∧
        deriv (V q) t = -V q t + U q t ∧
        deriv (W q) t = 4 * (q * d2 (W · t) q + d1 (W · t) q) - W q t + V q t) →
      (∀ t ∈ I, d1 (U · t) 1 = 0 ∧ d1 (W · t) 1 = 0) →
      (∀ q ∈ Ico (0 : ℝ) 1, U q 0 = U₀ q ∧ V q 0 = U₀ q ∧ W q 0 = W₀ q) →
      ∀ t ∈ Ico ε S, ∀ q ∈ Q,
        U q t ≤ M ∧ |d1 (U · t) q| ≤ M ∧ |d2 (U · t) q| ≤ M ∧
        V q t ≤ M ∧ |d1 (V · t) q| ≤ M ∧
        W q t ≤ M ∧ |d1 (W · t) q| ≤ M ∧ |d2 (W · t) q| ≤ M

theorem main : H1 → H2 → OMA.R_arxiv_2502_13411_R1.H1 := by
  intro h1 h2
  let d : ℝ := 1 / 1000000000000
  let k : ℝ := 20 * d / (1 + d) ^ 2
  let U₀ : ℝ → ℝ := fun q => 20 * (1 + d) * d / (q + d) ^ 2 + k * (1 - 4 * q + 3 * q ^ 2)
  let W₀ : ℝ → ℝ := fun q => 11 + 5 * (q - (1 + d) * Real.log (q + d)) + k * (1 - q) ^ 3 / 12
  have hd : 0 < d := by dsimp only [d]; norm_num
  have hk : 0 < k := by dsimp only [k, d]; norm_num
  have hden : ∀ q ∈ Q1, q + d ≠ 0 := fun q hq => (add_pos_of_nonneg_of_pos hq.1 hd).ne'
  have hU₀_cd : ContDiffOn ℝ 2 U₀ Q1 := by
    have h1' : ContDiffOn ℝ 2 (fun q : ℝ => 20 * (1 + d) * d / (q + d) ^ 2) Q1 :=
      contDiffOn_const.div ((contDiffOn_id.add contDiffOn_const).pow 2)
        (fun q hq => pow_ne_zero 2 (hden q hq))
    have h2' : ContDiffOn ℝ 2 (fun q : ℝ => k * (1 - 4 * q + 3 * q ^ 2)) Q1 :=
      contDiffOn_const.mul ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).add
        (contDiffOn_const.mul (contDiffOn_id.pow 2)))
    exact h1'.add h2'
  have hW₀_cd : ContDiffOn ℝ 2 W₀ Q1 := by
    have hlog : ContDiffOn ℝ 2 (fun q : ℝ => Real.log (q + d)) Q1 :=
      (contDiffOn_id.add contDiffOn_const).log hden
    have h1' : ContDiffOn ℝ 2 (fun q : ℝ => 11 + 5 * (q - (1 + d) * Real.log (q + d))) Q1 :=
      contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub (contDiffOn_const.mul hlog)))
    have h2' : ContDiffOn ℝ 2 (fun q : ℝ => k * (1 - q) ^ 3 / 12) Q1 :=
      (contDiffOn_const.mul ((contDiffOn_const.sub contDiffOn_id).pow 3)).div_const 12
    exact h1'.add h2'
  have hU₀_pos : ∀ q ∈ Q1, 0 < U₀ q := by
    intro q hq
    have hp : 0 < q + d := add_pos_of_nonneg_of_pos hq.1 hd
    have hsq : (q + d) ^ 2 ≤ (1 + d) ^ 2 := by
      nlinarith [sq_le_sq' (by linarith [hq.1] : -(1 + d) ≤ q + d) (show q + d ≤ 1 + d by linarith [hq.2])]
    have hbase : k ≤ 20 * (1 + d) * d / (q + d) ^ 2 := by
      dsimp only [k]
      calc 20 * d / (1 + d) ^ 2
          ≤ 20 * d / (q + d) ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp) hsq
        _ ≤ 20 * (1 + d) * d / (q + d) ^ 2 :=
            (div_le_div_iff_of_pos_right (sq_pos_of_pos hp)).mpr (by nlinarith [sq_nonneg d])
    dsimp only [U₀]
    nlinarith only [hbase, hk, mul_nonneg hk.le (sq_nonneg (3 * q - 2))]
  have hW₀_pos : ∀ q ∈ Q1, 0 < W₀ q := by
    intro q hq
    have hp : 0 < q + d := add_pos_of_nonneg_of_pos hq.1 hd
    have hl := Real.log_le_sub_one_of_pos hp
    have hlog_le : Real.log (q + d) ≤ 1 := by dsimp only [d] at hl ⊢; linarith [hq.2]
    have hmain : 0 < 11 + 5 * (q - (1 + d) * Real.log (q + d)) := by
      have hb := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 1 + d by linarith)
      dsimp only [d] at hb ⊢
      nlinarith [hq.1]
    have hpert : 0 ≤ k * (1 - q) ^ 3 / 12 := by
      have h1q : 0 ≤ 1 - q := by linarith [hq.2]
      positivity
    dsimp only [W₀]
    exact add_pos_of_pos_of_nonneg hmain hpert
  have hU₀_bc : dd1 U₀ 1 = 0 := by
    have h1Q : (1 : ℝ) ∈ Q1 := ⟨by norm_num, le_rfl⟩
    have hi := hasDerivAt_id (1 : ℝ)
    have hp : (1 + d) ^ 2 ≠ 0 := by positivity
    have hA := (hasDerivAt_const (1 : ℝ) (20 * (1 + d) * d)).div ((hi.add_const d).pow 2) hp
    have hB := (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hi.const_mul 4)).add
      ((hi.pow 2).const_mul 3)).const_mul k
    have hd1 : HasDerivAt U₀ 0 1 := by
      refine (hA.add hB).congr_deriv ?_
      dsimp only [k, d]; norm_num
    exact hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 h1Q)
  have hW₀_bc : dd1 W₀ 1 = 0 := by
    have h1Q : (1 : ℝ) ∈ Q1 := ⟨by norm_num, le_rfl⟩
    have hi := hasDerivAt_id (1 : ℝ)
    have hp : 1 + d ≠ 0 := by positivity
    have hA := (hasDerivAt_const (1 : ℝ) (11 : ℝ)).add
      ((hi.sub (((hi.add_const d).log hp).const_mul (1 + d))).const_mul 5)
    have hB := ((((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hi).pow 3).const_mul k).div_const 12
    have hd1 : HasDerivAt W₀ 0 1 := by
      refine (hA.add hB).congr_deriv ?_
      dsimp only [k, d]; norm_num
    exact hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 h1Q)
  -- Compactness bound M₀ on initial data (U₀, U₀, W₀)
  have hU₀_d1cd : ContDiffOn ℝ 1 (dd1 U₀) Q1 :=
    hU₀_cd.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) (by norm_num)
  have hU₀_d1c : ContinuousOn (dd1 U₀) Q1 := hU₀_d1cd.continuousOn
  have hU₀_d2c : ContinuousOn (dd2 U₀) Q1 :=
    (show ContDiffOn ℝ 0 (dd2 U₀) Q1 from
      hU₀_d1cd.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) (by norm_num)).continuousOn
  have hW₀_d1cd : ContDiffOn ℝ 1 (dd1 W₀) Q1 :=
    hW₀_cd.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) (by norm_num)
  have hW₀_d1c : ContinuousOn (dd1 W₀) Q1 := hW₀_d1cd.continuousOn
  have hW₀_d2c : ContinuousOn (dd2 W₀) Q1 :=
    (show ContDiffOn ℝ 0 (dd2 W₀) Q1 from
      hW₀_d1cd.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) (by norm_num)).continuousOn
  obtain ⟨c1, hc1⟩ := isCompact_Icc.exists_bound_of_continuousOn hU₀_cd.continuousOn
  obtain ⟨c2, hc2⟩ := isCompact_Icc.exists_bound_of_continuousOn hU₀_d1c
  obtain ⟨c3, hc3⟩ := isCompact_Icc.exists_bound_of_continuousOn hU₀_d2c
  obtain ⟨c4, hc4⟩ := isCompact_Icc.exists_bound_of_continuousOn hW₀_cd.continuousOn
  obtain ⟨c5, hc5⟩ := isCompact_Icc.exists_bound_of_continuousOn hW₀_d1c
  obtain ⟨c6, hc6⟩ := isCompact_Icc.exists_bound_of_continuousOn hW₀_d2c
  let M₀ : ℝ := max (max (max c1 c2) (max c3 c4)) (max c5 c6) + 1
  have hM₀ : 0 < M₀ := by
    have h0 : 0 ≤ c1 := le_trans (norm_nonneg _) (hc1 0 ⟨le_rfl, by norm_num⟩)
    dsimp only [M₀]
    linarith [le_max_left (max (max c1 c2) (max c3 c4)) (max c5 c6),
      le_max_left (max c1 c2) (max c3 c4), le_max_left c1 c2]
  have hbd0 : ∀ q ∈ Q1, U₀ q ≤ M₀ ∧ |dd1 U₀ q| ≤ M₀ ∧ |dd2 U₀ q| ≤ M₀ ∧
      U₀ q ≤ M₀ ∧ |dd1 U₀ q| ≤ M₀ ∧ W₀ q ≤ M₀ ∧ |dd1 W₀ q| ≤ M₀ ∧ |dd2 W₀ q| ≤ M₀ := by
    intro q hq
    have b1 : U₀ q ≤ c1 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hc1 q hq)
    have b2 : |dd1 U₀ q| ≤ c2 := by simpa [Real.norm_eq_abs] using hc2 q hq
    have b3 : |dd2 U₀ q| ≤ c3 := by simpa [Real.norm_eq_abs] using hc3 q hq
    have b4 : W₀ q ≤ c4 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hc4 q hq)
    have b5 : |dd1 W₀ q| ≤ c5 := by simpa [Real.norm_eq_abs] using hc5 q hq
    have b6 : |dd2 W₀ q| ≤ c6 := by simpa [Real.norm_eq_abs] using hc6 q hq
    have m1 : c1 ≤ M₀ := by dsimp only [M₀]; linarith [le_max_left (max (max c1 c2) (max c3 c4)) (max c5 c6), le_max_left (max c1 c2) (max c3 c4), le_max_left c1 c2]
    have m2 : c2 ≤ M₀ := by dsimp only [M₀]; linarith [le_max_left (max (max c1 c2) (max c3 c4)) (max c5 c6), le_max_left (max c1 c2) (max c3 c4), le_max_right c1 c2]
    have m3 : c3 ≤ M₀ := by dsimp only [M₀]; linarith [le_max_left (max (max c1 c2) (max c3 c4)) (max c5 c6), le_max_right (max c1 c2) (max c3 c4), le_max_left c3 c4]
    have m4 : c4 ≤ M₀ := by dsimp only [M₀]; linarith [le_max_left (max (max c1 c2) (max c3 c4)) (max c5 c6), le_max_right (max c1 c2) (max c3 c4), le_max_right c3 c4]
    have m5 : c5 ≤ M₀ := by dsimp only [M₀]; linarith [le_max_right (max (max c1 c2) (max c3 c4)) (max c5 c6), le_max_left c5 c6]
    have m6 : c6 ≤ M₀ := by dsimp only [M₀]; linarith [le_max_right (max (max c1 c2) (max c3 c4)) (max c5 c6), le_max_right c5 c6]
    exact ⟨b1.trans m1, b2.trans m2, b3.trans m3, b1.trans m1, b2.trans m2, b4.trans m4, b5.trans m5, b6.trans m6⟩
  -- Initial local slab on [0, δ₀)
  obtain ⟨δ₀, hδ₀, hloc0⟩ := h1 M₀ hM₀
  obtain ⟨Uinit, Vinit, Winit, hinit⟩ := hloc0 U₀ U₀ W₀ hU₀_cd (hU₀_cd.of_le (by norm_num)) hW₀_cd
    (fun q hq => ⟨hU₀_pos q hq, hU₀_pos q hq, hW₀_pos q hq⟩) hU₀_bc hW₀_bc hbd0
  -- Finite-time 1D existence for every T > 0 by step-wise continuation
  have hfin : ∀ T : ℝ, 0 < T → ∃ U V W, Slab1D T U₀ U₀ W₀ U V W := by
    intro T hT
    by_cases hle : T ≤ δ₀
    · exact ⟨Uinit, Vinit, Winit, restrict_slab1d hT hle hinit⟩
    · push Not at hle
      let ε : ℝ := δ₀ / 2
      have hε : 0 < ε := half_pos hδ₀
      have hεT : ε < T := by dsimp only [ε]; linarith
      obtain ⟨M₁, hM₁, hap⟩ := h2 ε T hε hεT
      obtain ⟨δ₁, hδ₁, hloc1⟩ := h1 M₁ hM₁
      let step : ℝ := min (δ₀ / 2) (δ₁ / 2)
      have hstep : 0 < step := lt_min (half_pos hδ₀) (half_pos hδ₁)
      have hind : ∀ n : ℕ, ∃ U V W, Slab1D (min T (δ₀ + (n : ℝ) * step)) U₀ U₀ W₀ U V W := by
        intro n
        induction n with
        | zero =>
          have hmin0 : min T (δ₀ + ((0 : ℕ) : ℝ) * step) = δ₀ := by simp [hle.le]
          rw [hmin0]; exact ⟨Uinit, Vinit, Winit, hinit⟩
        | succ n ih =>
          obtain ⟨U, V, W, hS⟩ := ih
          set Sn := min T (δ₀ + (n : ℝ) * step)
          by_cases hdone : T ≤ δ₀ + (n : ℝ) * step
          · have h1' : min T (δ₀ + ((n + 1 : ℕ) : ℝ) * step) = T :=
              min_eq_left (by push_cast; linarith)
            have h2' : Sn = T := min_eq_left hdone
            rw [h1']; rw [h2'] at hS; exact ⟨U, V, W, hS⟩
          · push Not at hdone
            have hSn_eq : Sn = δ₀ + (n : ℝ) * step := min_eq_right hdone.le
            have hSn_le : Sn ≤ T := min_le_left _ _
            have hSn_gt : ε < Sn := by
              rw [hSn_eq]; dsimp only [ε]
              have : 0 ≤ (n : ℝ) * step := by positivity
              linarith
            let a : ℝ := Sn - step
            have ha_ge : ε ≤ a := by
              dsimp only [a, ε]; rw [hSn_eq]
              have : step ≤ δ₀ / 2 := min_le_left _ _
              have : 0 ≤ (n : ℝ) * step := by positivity
              linarith
            have ha_pos : 0 < a := lt_of_lt_of_le hε ha_ge
            have ha_lt : a < Sn := by dsimp only [a]; linarith
            have ha_Ioo : a ∈ Ioo 0 Sn := ⟨ha_pos, ha_lt⟩
            have hbd_a := hap Sn hSn_gt hSn_le U V W
              hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1
              hS.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.1
              hS.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2
              a ⟨ha_ge, ha_lt⟩
            obtain ⟨U', V', W', hnext⟩ := hloc1 (U · a) (V · a) (W · a)
              (hS.1.2.1 a ha_Ioo) (hS.2.2.2.1 a ha_Ioo) (hS.2.1.2.1 a ha_Ioo)
              (fun q hq => hS.2.2.2.2.2.2.2.2.2.1 q hq a ha_Ioo)
              (hS.2.2.2.2.2.2.2.2.2.2.2.1 a ha_Ioo).1
              (hS.2.2.2.2.2.2.2.2.2.2.2.1 a ha_Ioo).2 hbd_a
            have hext : Sn < a + δ₁ := by
              dsimp only [a]
              have : step ≤ δ₁ / 2 := min_le_right _ _
              linarith
            obtain ⟨Un, Vn, Wn, hpasted⟩ := paste_slab1d ha_pos ha_lt hδ₁ hext hS hnext
            have hgoal_le : min T (δ₀ + ((n + 1 : ℕ) : ℝ) * step) ≤ a + δ₁ := by
              refine (min_le_right _ _).trans ?_
              dsimp only [a]; rw [hSn_eq]
              have : step ≤ δ₁ / 2 := min_le_right _ _
              push_cast; linarith
            have hgoal_pos : 0 < min T (δ₀ + ((n + 1 : ℕ) : ℝ) * step) :=
              lt_min hT (by positivity)
            exact ⟨Un, Vn, Wn, restrict_slab1d hgoal_pos hgoal_le hpasted⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (T / step)
      have hNT : T ≤ δ₀ + (N : ℝ) * step := by
        have hmul := (div_lt_iff₀ hstep).mp hN
        linarith
      obtain ⟨U, V, W, hTsol⟩ := hind N
      rw [min_eq_left hNT] at hTsol
      exact ⟨U, V, W, hTsol⟩
  obtain ⟨U, V, W, hglob⟩ := glue_1d hfin
  exact ⟨fun x t => U (‖x‖ ^ 2) t, fun x t => V (‖x‖ ^ 2) t, fun x t => W (‖x‖ ^ 2) t,
    global1D_to_2D hglob⟩

end

end OMA.R_arxiv_2502_13411_R1_H1_R1
