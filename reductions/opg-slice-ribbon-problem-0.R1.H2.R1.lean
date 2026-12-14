import OMAReductions.R_opg_slice_ribbon_problem_0_R1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Morse Finiteness, Strict Negative-Definiteness, and Inductive Maximum-Count Reduction for Slice–Ribbon

This reduction develops the analytic Morse structure of the radial height `h(x) = ‖f₀ x‖²` on a
Morse slice disk `f₀ : ℝ² → ℝ⁴` and reduces the elimination of interior radial maxima
(`opg-slice-ribbon-problem-0.R1.H2`) by strong induction on the finite number of interior local
maxima:

1. **Isolation and finiteness of critical points**: using the boundary transversality condition
   `fderiv ℝ (radialHeight f₀) x ≠ 0` on `BoundaryCircle` together with injectivity of the Hessian
   at every interior critical point, every critical point is isolated and the full interior
   critical set `Crit(f₀)` is a compact discrete subset of `UnitDisk`, hence finite.
2. **Strict negative-definiteness and subharmonic closure**: at every interior local maximum `x`
   of a Morse slice disk, symmetry and injectivity of the Hessian force strict negative-definiteness
   `D²h(x)(v, v) < 0` for all `v ≠ 0`, hence strictly negative Laplacian
   `D²h(x)(e₀, e₀) + D²h(x)(e₁, e₁) < 0` and strictly positive interior critical value
   `0 < ‖f₀ x‖² < 1`. In particular, every Morse slice disk with no interior local maxima (including
   every disk with nonnegative radial Laplacian at interior critical points) is unconditionally in
   ribbon position.
3. **Strong induction on the finite count of interior local maxima**: reduces arbitrary Morse slice
   disks to two modular subproblems:
   * `H1`: cancelling a single interior local maximum (`ncard = 1`, with verified `0 < h(x₀) < 1`
     and negative radial Laplacian).
   * `H2`: strictly decreasing the finite cardinality of interior local maxima whenever `2 ≤ ncard`.
-/

open Set Metric Filter
open scoped ContDiff Topology

namespace OMA.R_opg_slice_ribbon_problem_0_R1_H2_R1

open OMA.S_opg_slice_ribbon_problem_0

noncomputable section

private def IsMorseSliceDisk (f : Euclidean 2 → Euclidean 4) : Prop :=
  IsSliceDisk f ∧
    ∀ x ∈ Metric.ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f) x = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)

private def critSet (f : Euclidean 2 → Euclidean 4) : Set (Euclidean 2) :=
  {x ∈ Metric.ball (0 : Euclidean 2) 1 | fderiv ℝ (radialHeight f) x = 0}

private def maxSet (f : Euclidean 2 → Euclidean 4) : Set (Euclidean 2) :=
  {x ∈ Metric.ball (0 : Euclidean 2) 1 |
    fderiv ℝ (radialHeight f) x = 0 ∧ IsLocalMax (radialHeight f) x}

private lemma contDiff_radialHeight {f : Euclidean 2 → Euclidean 4} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialHeight f) := by
  have heq : radialHeight f = fun x => @inner ℝ (Euclidean 4) _ (f x) (f x) := by
    funext x
    simp [radialHeight]
  rw [heq]
  exact hf.inner ℝ hf

private lemma exists_pos_lower_bound_of_injective
    {L : Euclidean 2 →L[ℝ] (Euclidean 2 →L[ℝ] ℝ)} (hL : Function.Injective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Euclidean 2, c * ‖v‖ ≤ ‖L v‖ := by
  have hcomp : IsCompact (Metric.sphere (0 : Euclidean 2) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Euclidean 2) 1).Nonempty := by
    refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_⟩
    simp
  have hcont : ContinuousOn (fun v : Euclidean 2 => ‖L v‖) (Metric.sphere (0 : Euclidean 2) 1) :=
    (continuous_norm.comp L.continuous).continuousOn
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hcomp.exists_isMinOn hne hcont
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀_mem
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hLv₀_ne : L v₀ ≠ 0 := by
    intro h0
    have : L v₀ = L 0 := by rw [h0, map_zero]
    exact hv₀_ne (hL this)
  have hc_pos : 0 < ‖L v₀‖ := norm_pos_iff.mpr hLv₀_ne
  refine ⟨‖L v₀‖, hc_pos, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Euclidean 2 := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Metric.sphere (0 : Euclidean 2) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnv_pos.ne']
    have hle : ‖L v₀‖ ≤ ‖L u‖ := hv₀_min hu_mem
    have hLu : ‖L u‖ = ‖v‖⁻¹ * ‖L v‖ := by
      simp [u, map_smul, norm_smul]
    rw [hLu] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hnv_pos.le
    calc ‖L v₀‖ * ‖v‖ ≤ ‖v‖⁻¹ * ‖L v‖ * ‖v‖ := hmul
      _ = ‖L v‖ * (‖v‖⁻¹ * ‖v‖) := by ring
      _ = ‖L v‖ := by rw [inv_mul_cancel₀ hnv_pos.ne', mul_one]

private lemma isolated_crit_point {f : Euclidean 2 → Euclidean 4} (hf : ContDiff ℝ ∞ f)
    {x : Euclidean 2} (hcrit : fderiv ℝ (radialHeight f) x = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)) :
    ∃ U : Set (Euclidean 2), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ≠ x → fderiv ℝ (radialHeight f) y ≠ 0 := by
  let g : Euclidean 2 → (Euclidean 2 →L[ℝ] ℝ) := fderiv ℝ (radialHeight f)
  have hg_smooth : ContDiff ℝ ∞ g :=
    (contDiff_radialHeight hf).fderiv_right (by simp)
  have hfd : HasFDerivAt g (fderiv ℝ g x) x :=
    (hg_smooth.differentiable (by simp) x).hasFDerivAt
  obtain ⟨c, hc_pos, hcb⟩ := exists_pos_lower_bound_of_injective hinj
  have ho := hfd.isLittleO
  have hev := Asymptotics.IsLittleO.bound ho (half_pos hc_pos)
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hev
  refine ⟨U, hU_open, hxU, fun y hy hyx hgy => ?_⟩
  have hbd : ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ c / 2 * ‖y - x‖ := hU_sub hy
  have hsub : g y - g x - fderiv ℝ g x (y - x) = -fderiv ℝ g x (y - x) := by
    simp [g, hgy, hcrit]
  rw [hsub, norm_neg] at hbd
  have hlo : c * ‖y - x‖ ≤ ‖fderiv ℝ g x (y - x)‖ := hcb (y - x)
  have hnyx : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  nlinarith

private lemma critSet_eq_closedBall {f : Euclidean 2 → Euclidean 4} (hf : IsSliceDisk f) :
    critSet f = {x ∈ UnitDisk | fderiv ℝ (radialHeight f) x = 0} := by
  ext x
  simp only [critSet, Set.mem_ofPred_eq, UnitDisk]
  constructor
  · rintro ⟨hx, h0⟩
    exact ⟨Metric.ball_subset_closedBall hx, h0⟩
  · rintro ⟨hx, h0⟩
    refine ⟨?_, h0⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact hlt
    · exfalso
      have hbdry : x ∈ BoundaryCircle := by
        simpa [BoundaryCircle, Metric.mem_sphere, dist_zero_right] using heq
      exact (hf.2.2 x (by simpa [UnitDisk, Metric.mem_closedBall, dist_zero_right] using hx)).2.2.2
        hbdry h0

private lemma critSet_finite {f : Euclidean 2 → Euclidean 4} (hf : IsMorseSliceDisk f) :
    (critSet f).Finite := by
  have hg_smooth : ContDiff ℝ ∞ (fderiv ℝ (radialHeight f)) :=
    (contDiff_radialHeight hf.1.1).fderiv_right (by simp)
  have hg_cont : Continuous (fderiv ℝ (radialHeight f)) := hg_smooth.continuous
  have hclosed : IsClosed (critSet f) := by
    rw [critSet_eq_closedBall hf.1]
    exact Metric.isClosed_closedBall.inter (isClosed_singleton.preimage hg_cont)
  have hcomp : IsCompact (critSet f) :=
    (isCompact_closedBall (0 : Euclidean 2) 1).of_isClosed_subset hclosed
      (fun x hx => Metric.ball_subset_closedBall hx.1)
  have hisol : ∀ x ∈ critSet f, ∃ U : Set (Euclidean 2), IsOpen U ∧ x ∈ U ∧
      U ∩ critSet f ⊆ {x} := by
    intro x hx
    obtain ⟨U, hU_open, hxU, hU_ne⟩ :=
      isolated_crit_point hf.1.1 hx.2 (hf.2 x hx.1 hx.2)
    refine ⟨U, hU_open, hxU, fun y hy => ?_⟩
    by_contra hyx
    exact hU_ne y hy.1 hyx hy.2.2
  choose U hU_open hxU hU_sub using hisol
  let fam : critSet f → Set (Euclidean 2) := fun x => U x.1 x.2
  have hcover : critSet f ⊆ ⋃ x : critSet f, fam x := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover fam (fun x => hU_open x.1 x.2) hcover
  have hsub : critSet f ⊆ (t.image (fun x : critSet f => x.1) : Set (Euclidean 2)) := by
    intro y hy
    have hyu := ht hy
    simp only [Set.mem_iUnion] at hyu
    rcases hyu with ⟨x, hxt, hyfam⟩
    have hyx : y = x.1 := Set.mem_singleton_iff.mp (hU_sub x.1 x.2 ⟨hyfam, hy⟩)
    rw [hyx]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxt)
  exact (Finset.finite_toSet _).subset hsub

private lemma maxSet_finite {f : Euclidean 2 → Euclidean 4} (hf : IsMorseSliceDisk f) :
    (maxSet f).Finite :=
  (critSet_finite hf).subset (fun _ hx => ⟨hx.1, hx.2.1⟩)

private lemma hasDerivAt_comp_line {f : Euclidean 2 → Euclidean 4} (hf : ContDiff ℝ ∞ f)
    (x v : Euclidean 2) :
    let h := radialHeight f
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => h (x + s • v)) (fderiv ℝ h (x + t • v) v) t) ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ h (x + s • v) v) (fderiv ℝ (fderiv ℝ h) x v v) 0 := by
  intro h
  have hh : ContDiff ℝ ∞ h := contDiff_radialHeight hf
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := fun t => by
    have h1 := (hasDerivAt_id t).smul_const v
    simpa using h1.const_add x
  refine ⟨fun t => ?_, ?_⟩
  · have hfd : HasFDerivAt h (fderiv ℝ h (x + t • v)) (x + t • v) :=
      (hh.differentiable (by simp) (x + t • v)).hasFDerivAt
    exact hfd.comp_hasDerivAt t (hline t)
  · have hg : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
    have hfd2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) x) (x + (0 : ℝ) • v) := by
      simpa using (hg.differentiable (by simp) x).hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ h (x + s • v))
        (fderiv ℝ (fderiv ℝ h) x v) (0 : ℝ) :=
      hfd2.comp_hasDerivAt (0 : ℝ) (hline 0)
    have hev : HasFDerivAt (fun L : Euclidean 2 →L[ℝ] ℝ => L v)
        (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ h (x + (0 : ℝ) • v)) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt
    exact hev.comp_hasDerivAt (0 : ℝ) hcomp

private lemma hessian_nonpos_of_isLocalMax {f : Euclidean 2 → Euclidean 4} (hf : ContDiff ℝ ∞ f)
    {x : Euclidean 2} (hcrit : fderiv ℝ (radialHeight f) x = 0)
    (hmax : IsLocalMax (radialHeight f) x) (v : Euclidean 2) :
    fderiv ℝ (fderiv ℝ (radialHeight f)) x v v ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨hd1, hd2⟩ := hasDerivAt_comp_line hf x v
  let φ : ℝ → ℝ := fun s => radialHeight f (x + s • v)
  let ψ : ℝ → ℝ := fun s => fderiv ℝ (radialHeight f) (x + s • v) v
  have hψ0 : ψ 0 = 0 := by simp [ψ, hcrit]
  have hline_cont : Continuous (fun s : ℝ => x + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmax_φ : IsLocalMax φ 0 := by
    have h0 : x + (0 : ℝ) • v = x := by simp
    have hmax' : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • v), radialHeight f y ≤ radialHeight f x := by
      rw [h0]; exact hmax
    have hpre : ∀ᶠ s in 𝓝 (0 : ℝ), radialHeight f (x + s • v) ≤ radialHeight f x :=
      (hline_cont.continuousAt (x := (0 : ℝ))).eventually hmax'
    simpa [IsLocalMax, IsMaxFilter, φ, h0] using hpre
  have hslope : Tendsto (fun s : ℝ => s⁻¹ * (ψ s - ψ 0)) (𝓝[≠] (0 : ℝ))
      (𝓝 (fderiv ℝ (fderiv ℝ (radialHeight f)) x v v)) := by
    simpa [ψ, slope_def_field, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd2
  have hev_pos : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < s⁻¹ * (ψ s - ψ 0) :=
    hslope.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hmax_φ
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hφ_cont : ContinuousOn φ (Icc 0 δ) :=
    ((contDiff_radialHeight hf).continuous.comp hline_cont).continuousOn
  have hφ_deriv : ∀ t ∈ Ioo 0 δ, HasDerivAt φ (ψ t) t := fun t _ => hd1 t
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ ψ hδ_pos hφ_cont hφ_deriv
  have hc_pos : 0 < c := hc_mem.1
  have hc_dist : dist c 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]
    have hc_lt : c < min δ₁ δ₂ / 2 := hc_mem.2
    have hmin : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    linarith
  have hψc_pos : 0 < ψ c := by
    have h1 := hδ₁ hc_dist hc_pos.ne'
    rw [hψ0, sub_zero] at h1
    have hmul := mul_pos hc_pos h1
    rwa [mul_inv_cancel_left₀ hc_pos.ne'] at hmul
  have hφ_le : φ δ ≤ φ 0 := by
    apply hδ₂
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    have hmin : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    dsimp [δ]
    linarith
  have hslope_nonpos : (φ δ - φ 0) / (δ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφ_le) (by linarith)
  linarith

private lemma hessian_neg_of_isLocalMax {f : Euclidean 2 → Euclidean 4} (hf : ContDiff ℝ ∞ f)
    {x : Euclidean 2} (hcrit : fderiv ℝ (radialHeight f) x = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x))
    (hmax : IsLocalMax (radialHeight f) x) {v : Euclidean 2} (hv : v ≠ 0) :
    fderiv ℝ (fderiv ℝ (radialHeight f)) x v v < 0 := by
  have hle : fderiv ℝ (fderiv ℝ (radialHeight f)) x v v ≤ 0 :=
    hessian_nonpos_of_isLocalMax hf hcrit hmax v
  refine lt_of_le_of_ne hle fun heq => hv ?_
  have hsymm : ∀ a b : Euclidean 2,
      fderiv ℝ (fderiv ℝ (radialHeight f)) x a b = fderiv ℝ (fderiv ℝ (radialHeight f)) x b a := by
    have hcd : ContDiffAt ℝ ∞ (radialHeight f) x := (contDiff_radialHeight hf).contDiffAt
    have h2 : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact fun a b => hcd.isSymmSndFDerivAt (by simpa using h2) a b
  have hzero : fderiv ℝ (fderiv ℝ (radialHeight f)) x v = 0 := by
    ext u
    simp only [zero_apply]
    by_contra hne
    let B : Euclidean 2 → Euclidean 2 → ℝ := fun a b =>
      fderiv ℝ (fderiv ℝ (radialHeight f)) x a b
    have hB_nonpos : ∀ t : ℝ, B (u + t • v) (u + t • v) ≤ 0 := fun t =>
      hessian_nonpos_of_isLocalMax hf hcrit hmax (u + t • v)
    have hB_expand : ∀ t : ℝ, B (u + t • v) (u + t • v) = B u u + 2 * t * B v u := by
      intro t
      have h1 : B (u + t • v) (u + t • v) =
          B u u + t * B u v + t * B v u + t * t * B v v := by
        dsimp [B]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        ring
      have huv : B u v = B v u := hsymm u v
      have hvv : B v v = 0 := heq
      rw [h1, huv, hvv]
      ring
    have hBvu_ne : B v u ≠ 0 := hne
    let t₀ : ℝ := (1 - B u u) / (2 * B v u)
    have hval := hB_nonpos t₀
    rw [hB_expand t₀] at hval
    have hcalc : B u u + 2 * t₀ * B v u = 1 := by
      dsimp [t₀]
      field_simp [hBvu_ne]
      ring
    linarith
  exact hinj (hzero.trans (map_zero _).symm)

private lemma radial_laplacian_neg_of_isLocalMax {f : Euclidean 2 → Euclidean 4}
    (hf : IsMorseSliceDisk f) {x : Euclidean 2} (hx : x ∈ maxSet f) :
    fderiv ℝ (fderiv ℝ (radialHeight f)) x
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      fderiv ℝ (fderiv ℝ (radialHeight f)) x
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) < 0 := by
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun v : Euclidean 2 => v 0) h
    simp at this
  have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun v : Euclidean 2 => v 1) h
    simp at this
  have hinj := hf.2 x hx.1 hx.2.1
  have h0 := hessian_neg_of_isLocalMax hf.1.1 hx.2.1 hinj hx.2.2 he0
  have h1 := hessian_neg_of_isLocalMax hf.1.1 hx.2.1 hinj hx.2.2 he1
  linarith

private lemma radialHeight_bounds_of_isLocalMax {f : Euclidean 2 → Euclidean 4}
    (hf : IsMorseSliceDisk f) {x : Euclidean 2} (hx : x ∈ maxSet f) :
    0 < radialHeight f x ∧ radialHeight f x < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have h0 : radialHeight f x = 0 := le_antisymm hle (sq_nonneg _)
    have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
      intro h
      have := congrArg (fun v : Euclidean 2 => v 0) h
      simp at this
    have hinj := hf.2 x hx.1 hx.2.1
    have hneg := hessian_neg_of_isLocalMax hf.1.1 hx.2.1 hinj hx.2.2 he0
    -- On the line x + s • e0, radialHeight is nonnegative with value 0 at s = 0, so it is a local min
    have hmin : IsLocalMin (radialHeight f) x := by
      refine Filter.Eventually.of_forall fun y => ?_
      rw [h0]
      exact sq_nonneg _
    have hlocal_const : radialHeight f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hx.2.2, hmin] with y hy_max hy_min
      have h1 : radialHeight f y ≤ 0 := by simpa [h0] using hy_max
      have h2 : 0 ≤ radialHeight f y := by simpa [h0] using hy_min
      exact le_antisymm h1 h2
    have hfd_ev : fderiv ℝ (radialHeight f) =ᶠ[𝓝 x] fun _ => (0 : Euclidean 2 →L[ℝ] ℝ) := by
      filter_upwards [hlocal_const.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq, fderiv_const_apply]
    have hfd2_zero : fderiv ℝ (fderiv ℝ (radialHeight f)) x = 0 := by
      rw [hfd_ev.fderiv_eq, fderiv_const_apply]
    rw [hfd2_zero] at hneg
    simp at hneg
  · have hx_disk : x ∈ UnitDisk := Metric.ball_subset_closedBall hx.1
    have hx_not_bdry : x ∉ BoundaryCircle := by
      intro hb
      have h1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
      have h2 : ‖x‖ = 1 := by simpa [BoundaryCircle, Metric.mem_sphere, dist_zero_right] using hb
      linarith
    have hle1 : ‖f x‖ ≤ 1 := (hf.1.2.2 x hx_disk).2.1
    have hne1 : ‖f x‖ ≠ 1 := fun heq => hx_not_bdry ((hf.1.2.2 x hx_disk).2.2.1.mp heq)
    have hlt1 : ‖f x‖ < 1 := lt_of_le_of_ne hle1 hne1
    have hnn : 0 ≤ ‖f x‖ := norm_nonneg _
    dsimp [radialHeight]
    nlinarith

private lemma isRibbonPosition_of_maxSet_empty {f : Euclidean 2 → Euclidean 4}
    (hf : IsMorseSliceDisk f) (hempty : maxSet f = ∅) : IsRibbonPosition f := by
  intro x hx hcrit
  refine ⟨hf.2 x hx hcrit, fun hmax => ?_⟩
  have : x ∈ maxSet f := ⟨hx, hcrit, hmax⟩
  rw [hempty] at this
  exact this

end

/-- Single-maximum cancellation: every non-equatorial knot bounding a Morse slice disk with
exactly one interior local maximum (at radial height in `(0, 1)` with strictly negative radial
Laplacian) bounds a slice disk in ribbon position. -/
def H1 : Prop :=
  ∀ K : Set (Euclidean 4),
    (¬ ∃ ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4, (fun x => ι x) '' BoundaryCircle = K) →
    (∃ f₀ : Euclidean 2 → Euclidean 4, IsSliceDisk f₀ ∧ f₀ '' BoundaryCircle = K ∧
      (∀ x ∈ Metric.ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f₀) x = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f₀)) x)) ∧
      ∃! x₀ : Euclidean 2, x₀ ∈ Metric.ball (0 : Euclidean 2) 1 ∧
        fderiv ℝ (radialHeight f₀) x₀ = 0 ∧ IsLocalMax (radialHeight f₀) x₀ ∧
        0 < radialHeight f₀ x₀ ∧ radialHeight f₀ x₀ < 1 ∧
        fderiv ℝ (fderiv ℝ (radialHeight f₀)) x₀
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          fderiv ℝ (fderiv ℝ (radialHeight f₀)) x₀
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) < 0) →
    ∃ g : Euclidean 2 → Euclidean 4,
      IsSliceDisk g ∧ g '' BoundaryCircle = K ∧ IsRibbonPosition g

/-- Multi-maximum reduction step: every non-equatorial knot bounding a Morse slice disk with at
least two interior local maxima bounds a Morse slice disk with strictly fewer interior local
maxima. -/
def H2 : Prop :=
  ∀ K : Set (Euclidean 4),
    (¬ ∃ ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4, (fun x => ι x) '' BoundaryCircle = K) →
    ∀ f₀ : Euclidean 2 → Euclidean 4,
      IsSliceDisk f₀ → f₀ '' BoundaryCircle = K →
      (∀ x ∈ Metric.ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f₀) x = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f₀)) x)) →
      2 ≤ {x ∈ Metric.ball (0 : Euclidean 2) 1 |
        fderiv ℝ (radialHeight f₀) x = 0 ∧ IsLocalMax (radialHeight f₀) x}.ncard →
      ∃ f₁ : Euclidean 2 → Euclidean 4,
        IsSliceDisk f₁ ∧ f₁ '' BoundaryCircle = K ∧
        (∀ x ∈ Metric.ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f₁) x = 0 →
          Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f₁)) x)) ∧
        {x ∈ Metric.ball (0 : Euclidean 2) 1 |
          fderiv ℝ (radialHeight f₁) x = 0 ∧ IsLocalMax (radialHeight f₁) x}.ncard <
        {x ∈ Metric.ball (0 : Euclidean 2) 1 |
          fderiv ℝ (radialHeight f₀) x = 0 ∧ IsLocalMax (radialHeight f₀) x}.ncard

theorem main : H1 → H2 → OMA.R_opg_slice_ribbon_problem_0_R1.H2 := by
  intro hsingle hstep K hneq hf0_ex
  have hind : ∀ n : ℕ, ∀ f : Euclidean 2 → Euclidean 4,
      IsMorseSliceDisk f → f '' BoundaryCircle = K → (maxSet f).ncard = n →
      ∃ g : Euclidean 2 → Euclidean 4,
        IsSliceDisk g ∧ g '' BoundaryCircle = K ∧ IsRibbonPosition g := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro m ih f hf hbdry hm
    have hfin : (maxSet f).Finite := maxSet_finite hf
    match m with
    | 0 =>
      have hempty : maxSet f = ∅ := (Set.ncard_eq_zero hfin).mp hm
      exact ⟨f, hf.1, hbdry, isRibbonPosition_of_maxSet_empty hf hempty⟩
    | 1 =>
      obtain ⟨x₀, hx₀_eq⟩ := Set.ncard_eq_one.mp hm
      have hx₀_mem : x₀ ∈ maxSet f := by rw [hx₀_eq]; exact Set.mem_singleton x₀
      obtain ⟨hpos, hlt1⟩ := radialHeight_bounds_of_isLocalMax hf hx₀_mem
      have hlap := radial_laplacian_neg_of_isLocalMax hf hx₀_mem
      refine hsingle K hneq ⟨f, hf.1, hbdry, hf.2, x₀, ?_, ?_⟩
      · exact ⟨hx₀_mem.1, hx₀_mem.2.1, hx₀_mem.2.2, hpos, hlt1, hlap⟩
      · intro y hy
        have hymem : y ∈ maxSet f := ⟨hy.1, hy.2.1, hy.2.2.1⟩
        rw [hx₀_eq] at hymem
        exact Set.mem_singleton_iff.mp hymem
    | k + 2 =>
      have hge2 : 2 ≤ (maxSet f).ncard := by omega
      obtain ⟨f₁, hf₁_slice, hf₁_bdry, hf₁_morse, hlt⟩ :=
        hstep K hneq f hf.1 hbdry hf.2 hge2
      have hlt' : (maxSet f₁).ncard < k + 2 := by
        rw [← hm]
        exact hlt
      exact ih (maxSet f₁).ncard hlt' f₁ ⟨hf₁_slice, hf₁_morse⟩ hf₁_bdry rfl
  obtain ⟨f₀, hf₀_slice, hf₀_bdry, hf₀_morse⟩ := hf0_ex
  exact hind (maxSet f₀).ncard f₀ ⟨hf₀_slice, hf₀_morse⟩ hf₀_bdry rfl

end OMA.R_opg_slice_ribbon_problem_0_R1_H2_R1
