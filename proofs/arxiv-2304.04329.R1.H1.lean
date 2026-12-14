import OMAReductions.R_arxiv_2304_04329_R1
import Mathlib

/-!
# Proof of step H1 of reduction R1 for arXiv:2304.04329 (Parabolic scale invariance)

Proves exact parabolic scale invariance `(x, t) |-> (x / sqrt T, t / T)` for the
two-species competing-population cross-diffusion system `IsWeakSolutionFull`:

1. Rescaling `Omega' = (sqrt T • ·)⁻¹' Omega` preserves boundedness, openness,
   nonemptiness, connectedness, and the local Lipschitz boundary graph property
   (with identical Lipschitz constant `K` under `(u, z) |-> (s • u, s * z)`).
2. Rescaling `f'(y) = c * f(sqrt T • y)` (`c = (sqrt T)^(N+1) * T > 0`) preserves
   nonnegativity and `L^1` integrability of `f'` and `f' * log f'` (`HasFiniteEntropy`)
   via additive Haar measure scaling and `(c a) log (c a) = c (a log a) + (c log c) a`.
3. Lifting a unit-time weak solution `(rho', mu', g_rho', g_mu')` on `Omega' x (0, 1)` via
   `rho(x, t) = rho'(s⁻¹ • x, T⁻¹ * t)` and `g_rho(x, t) = s⁻¹ * g_rho'(s⁻¹ • x, T⁻¹ * t)`
   with `s = sqrt T` (so `T * s⁻² = 1`) yields a full weak solution on `Omega x (0, T)`.
-/

namespace OMA.P_arxiv_2304_04329_R1_H1

open OMA.S_arxiv_2304_04329 MeasureTheory
open scoped BigOperators

private noncomputable def spaceHomeo (N : ℕ) (s : ℝ) (hs : s ≠ 0) :
    E (N + 1) ≃ₜ E (N + 1) :=
  Homeomorph.smul (Units.mk0 s hs)

private noncomputable def timeHomeo (T : ℝ) (hT : T ≠ 0) : ℝ ≃ₜ ℝ :=
  Homeomorph.smul (Units.mk0 T hT)

private noncomputable def stHomeo (N : ℕ) (s T : ℝ) (hs : s ≠ 0) (hT : T ≠ 0) :
    (E (N + 1) × ℝ) ≃ₜ (E (N + 1) × ℝ) :=
  Homeomorph.prodCongr (spaceHomeo N s hs) (timeHomeo T hT)

private noncomputable def stCLM (N : ℕ) (s T : ℝ) :
    (E (N + 1) × ℝ) →L[ℝ] (E (N + 1) × ℝ) :=
  ContinuousLinearMap.prodMap
    (s • ContinuousLinearMap.id ℝ (E (N + 1)))
    (T • ContinuousLinearMap.id ℝ ℝ)

private lemma timeHomeo_apply (T : ℝ) (hT : T ≠ 0) (τ : ℝ) :
    timeHomeo T hT τ = T * τ := by
  change (Units.mk0 T hT) • τ = T * τ
  simp [Units.smul_def, smul_eq_mul]

private lemma stHomeo_apply (N : ℕ) (s T : ℝ) (hs : s ≠ 0) (hT : T ≠ 0)
    (q : E (N + 1) × ℝ) :
    stHomeo N s T hs hT q = (s • q.1, T * q.2) := by
  rcases q with ⟨y, τ⟩
  exact Prod.ext rfl (timeHomeo_apply T hT τ)

private lemma stCLM_apply (N : ℕ) (s T : ℝ) (q : E (N + 1) × ℝ) :
    stCLM N s T q = (s • q.1, T * q.2) := by
  rcases q with ⟨y, τ⟩
  simp [stCLM, smul_eq_mul]

private lemma initCoord_smul {N : ℕ} (s : ℝ) (v : E (N + 1)) :
    initCoord (s • v) = s • initCoord v := by
  ext i
  simp [initCoord]

private lemma lastCoord_smul {N : ℕ} (s : ℝ) (v : E (N + 1)) :
    lastCoord (s • v) = s * lastCoord v := by
  simp [lastCoord]

private lemma dist_smul_pos {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {s : ℝ} (hs : 0 < s) (u v : V) :
    dist (s • u) (s • v) = s * dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]

private lemma preimage_smul_eq_image_inv {N : ℕ} {s : ℝ} (hs : s ≠ 0) (Ω : Set (E (N + 1))) :
    (fun y : E (N + 1) => s • y) ⁻¹' Ω = (fun x : E (N + 1) => s⁻¹ • x) '' Ω := by
  ext y
  constructor
  · intro hy
    exact ⟨s • y, hy, inv_smul_smul₀ hs y⟩
  · rintro ⟨x, hx, rfl⟩
    simpa [smul_inv_smul₀ hs] using hx

private lemma isBoundedLipschitzDomain_preimage_smul {N : ℕ} {Ω : Set (E (N + 1))}
    {s : ℝ} (hΩ : IsBoundedLipschitzDomain Ω) (hs : 0 < s) :
    IsBoundedLipschitzDomain ((fun y : E (N + 1) => s • y) ⁻¹' Ω) := by
  rcases hΩ with ⟨hopen, hne, hbdd, hconn, hlip⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hopen.preimage (continuous_const_smul s)
  · rcases hne with ⟨x, hx⟩
    exact ⟨s⁻¹ • x, by simpa [smul_inv_smul₀ hs.ne'] using hx⟩
  · rw [Metric.isBounded_iff] at hbdd ⊢
    rcases hbdd with ⟨C, hC⟩
    refine ⟨s⁻¹ * C, fun x hx y hy => ?_⟩
    have h1 : dist (s • x) (s • y) ≤ C := hC hx hy
    rw [dist_smul_pos hs] at h1
    calc
      dist x y = s⁻¹ * (s * dist x y) := by
        rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      _ ≤ s⁻¹ * C := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs.le)
  · rw [preimage_smul_eq_image_inv hs.ne']
    exact hconn.image (fun x => s⁻¹ • x) (continuous_const_smul s⁻¹).continuousOn
  · intro y₀ hy₀
    have hfront :
        frontier ((spaceHomeo N s hs.ne') ⁻¹' Ω) = (spaceHomeo N s hs.ne') ⁻¹' frontier Ω :=
      ((spaceHomeo N s hs.ne').preimage_frontier Ω).symm
    have hx₀ : s • y₀ ∈ frontier Ω := by
      have : y₀ ∈ (spaceHomeo N s hs.ne') ⁻¹' frontier Ω := by
        rw [← hfront]
        exact hy₀
      exact this
    rcases hlip (s • y₀) hx₀ with ⟨r, Q, γ, K, hr, hγ, hball⟩
    refine ⟨r / s, Q, fun u => s⁻¹ * γ (s • u), K, div_pos hr hs, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul] at hγ ⊢
      intro u v
      have hdist : dist (s⁻¹ * γ (s • u)) (s⁻¹ * γ (s • v)) =
          s⁻¹ * dist (γ (s • u)) (γ (s • v)) := by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs)]
      rw [hdist]
      calc
        s⁻¹ * dist (γ (s • u)) (γ (s • v))
            ≤ s⁻¹ * ((K : ℝ) * dist (s • u) (s • v)) :=
          mul_le_mul_of_nonneg_left (hγ (s • u) (s • v)) (inv_nonneg.mpr hs.le)
        _ = s⁻¹ * ((K : ℝ) * (s * dist u v)) := by rw [dist_smul_pos hs]
        _ = (K : ℝ) * dist u v := by
          have hs0 : s ≠ 0 := hs.ne'
          field_simp [hs0]
    · intro y hy
      have hsy_ball : s • y ∈ Metric.ball (s • y₀) r := by
        rw [Metric.mem_ball] at hy ⊢
        rw [dist_smul_pos hs]
        have hmul := mul_lt_mul_of_pos_left hy hs
        rwa [mul_div_cancel₀ _ hs.ne'] at hmul
      have hiff := hball (s • y) hsy_ball
      have hQsub : Q (s • y - s • y₀) = s • Q (y - y₀) := by
        rw [← smul_sub, map_smul]
      rw [hQsub, initCoord_smul, lastCoord_smul] at hiff
      change s • y ∈ Ω ↔ s⁻¹ * γ (s • initCoord (Q (y - y₀))) < lastCoord (Q (y - y₀))
      rw [hiff]
      constructor
      · intro hlt
        have h1 := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hs)
        simpa [← mul_assoc, inv_mul_cancel₀ hs.ne'] using h1
      · intro hlt
        have h1 := mul_lt_mul_of_pos_left hlt hs
        simpa [← mul_assoc, mul_inv_cancel₀ hs.ne'] using h1

private lemma map_spaceHomeo_volume (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Measure.map (spaceHomeo N s hs.ne').toMeasurableEquiv (volume : Measure (E (N + 1))) =
      ENNReal.ofReal ((s ^ (N + 1))⁻¹) • (volume : Measure (E (N + 1))) := by
  have hmap := Measure.map_addHaar_smul (volume : Measure (E (N + 1))) hs.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hs (N + 1)))] at hmap
  exact hmap

private lemma map_timeHomeo_volume {T : ℝ} (hT : 0 < T) :
    Measure.map (timeHomeo T hT.ne').toMeasurableEquiv (volume : Measure ℝ) =
      ENNReal.ofReal T⁻¹ • (volume : Measure ℝ) := by
  have hmap := Measure.map_addHaar_smul (volume : Measure ℝ) hT.ne'
  rw [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hT)] at hmap
  exact hmap

private lemma map_stHomeo_volume (N : ℕ) {s T : ℝ} (hs : 0 < s) (hT : 0 < T) :
    Measure.map (stHomeo N s T hs.ne' hT.ne').toMeasurableEquiv
        (volume : Measure (E (N + 1) × ℝ)) =
      ENNReal.ofReal ((s ^ (N + 1) * T)⁻¹) • (volume : Measure (E (N + 1) × ℝ)) := by
  have hmeas_s : Measurable (spaceHomeo N s hs.ne').toMeasurableEquiv :=
    (spaceHomeo N s hs.ne').toMeasurableEquiv.measurable
  have hmeas_T : Measurable (timeHomeo T hT.ne').toMeasurableEquiv :=
    (timeHomeo T hT.ne').toMeasurableEquiv.measurable
  have hprod :
      (volume : Measure (E (N + 1) × ℝ)) =
        (volume : Measure (E (N + 1))).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod _ _
  rw [hprod]
  have hcoe :
      ((stHomeo N s T hs.ne' hT.ne').toMeasurableEquiv :
          E (N + 1) × ℝ → E (N + 1) × ℝ) =
        Prod.map (spaceHomeo N s hs.ne').toMeasurableEquiv
          (timeHomeo T hT.ne').toMeasurableEquiv := rfl
  rw [hcoe, ← Measure.map_prod_map volume volume hmeas_s hmeas_T]
  rw [map_spaceHomeo_volume N hs, map_timeHomeo_volume hT]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hs.le (N + 1))), ← mul_inv,
    mul_comm (s ^ (N + 1)) T]

private lemma integrableOn_smul_measure_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {S : Set α} {c : ENNReal} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    IntegrableOn f S (c • μ) ↔ IntegrableOn f S μ := by
  unfold IntegrableOn
  rw [Measure.restrict_smul]
  exact integrable_smul_measure hc0 hctop

private lemma integrableOn_comp_space_iff {N : ℕ} {s : ℝ} (hs : 0 < s)
    (Ω : Set (E (N + 1))) (f : E (N + 1) → ℝ) :
    IntegrableOn f Ω volume ↔
      IntegrableOn (fun y => f (s • y)) ((fun y => s • y) ⁻¹' Ω) volume := by
  let e : E (N + 1) ≃ᵐ E (N + 1) := (spaceHomeo N s hs.ne').toMeasurableEquiv
  have h1 := integrableOn_map_equiv e (f := f) (μ := (volume : Measure (E (N + 1)))) (s := Ω)
  rw [map_spaceHomeo_volume N hs] at h1
  have hc0 : ENNReal.ofReal ((s ^ (N + 1))⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hs (N + 1)))).ne'
  rw [integrableOn_smul_measure_iff hc0 ENNReal.ofReal_ne_top] at h1
  exact h1

private lemma setIntegral_comp_space {N : ℕ} {s : ℝ} (hs : 0 < s)
    (Ω : Set (E (N + 1))) (f : E (N + 1) → ℝ) :
    ∫ x in Ω, f x = s ^ (N + 1) * ∫ y in (fun y => s • y) ⁻¹' Ω, f (s • y) := by
  let e : E (N + 1) ≃ᵐ E (N + 1) := (spaceHomeo N s hs.ne').toMeasurableEquiv
  have h1 := setIntegral_map_equiv (μ := (volume : Measure (E (N + 1)))) e f Ω
  rw [map_spaceHomeo_volume N hs, Measure.restrict_smul, integral_smul_measure] at h1
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hs.le (N + 1))), smul_eq_mul] at h1
  have hs_pow : s ^ (N + 1) ≠ 0 := (pow_pos hs (N + 1)).ne'
  calc
    ∫ x in Ω, f x = s ^ (N + 1) * ((s ^ (N + 1))⁻¹ * ∫ x in Ω, f x) := by
      rw [← mul_assoc, mul_inv_cancel₀ hs_pow, one_mul]
    _ = s ^ (N + 1) * ∫ y in (fun y => s • y) ⁻¹' Ω, f (s • y) := by
      rw [h1]
      rfl

private lemma stHomeo_preimage_spaceTime {N : ℕ} {s T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (Ω : Set (E (N + 1))) :
    (stHomeo N s T hs.ne' hT.ne') ⁻¹' spaceTime Ω T =
      spaceTime ((fun y : E (N + 1) => s • y) ⁻¹' Ω) 1 := by
  ext ⟨y, τ⟩
  simp only [Set.mem_preimage, stHomeo_apply, spaceTime, Set.mem_prod, Set.mem_Ioo]
  constructor
  · rintro ⟨hy, h0, h1⟩
    refine ⟨hy, ?_, ?_⟩
    · exact pos_of_mul_pos_right h0 hT.le
    · nlinarith
  · rintro ⟨hy, h0, h1⟩
    refine ⟨hy, mul_pos hT h0, ?_⟩
    nlinarith

private lemma integrableOn_comp_st_iff {N : ℕ} {s T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (Ω : Set (E (N + 1))) (F : E (N + 1) × ℝ → ℝ) :
    IntegrableOn F (spaceTime Ω T) volume ↔
      IntegrableOn (fun q => F (s • q.1, T * q.2))
        (spaceTime ((fun y : E (N + 1) => s • y) ⁻¹' Ω) 1) volume := by
  let e : (E (N + 1) × ℝ) ≃ᵐ (E (N + 1) × ℝ) :=
    (stHomeo N s T hs.ne' hT.ne').toMeasurableEquiv
  have h1 := integrableOn_map_equiv e (f := F)
    (μ := (volume : Measure (E (N + 1) × ℝ))) (s := spaceTime Ω T)
  rw [map_stHomeo_volume N hs hT] at h1
  have hc0 : ENNReal.ofReal ((s ^ (N + 1) * T)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (mul_pos (pow_pos hs (N + 1)) hT))).ne'
  rw [integrableOn_smul_measure_iff hc0 ENNReal.ofReal_ne_top] at h1
  have hpre : (e ⁻¹' spaceTime Ω T) = spaceTime ((fun y : E (N + 1) => s • y) ⁻¹' Ω) 1 :=
    stHomeo_preimage_spaceTime hs hT Ω
  rw [hpre] at h1
  have hcomp : F ∘ e = fun q => F (s • q.1, T * q.2) := by
    funext q
    exact congrArg F (stHomeo_apply N s T hs.ne' hT.ne' q)
  rw [hcomp] at h1
  exact h1

private lemma setIntegral_comp_st {N : ℕ} {s T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (Ω : Set (E (N + 1))) (F : E (N + 1) × ℝ → ℝ) :
    ∫ p in spaceTime Ω T, F p =
      (s ^ (N + 1) * T) *
        ∫ q in spaceTime ((fun y : E (N + 1) => s • y) ⁻¹' Ω) 1, F (s • q.1, T * q.2) := by
  let e : (E (N + 1) × ℝ) ≃ᵐ (E (N + 1) × ℝ) :=
    (stHomeo N s T hs.ne' hT.ne').toMeasurableEquiv
  have h1 := setIntegral_map_equiv (μ := (volume : Measure (E (N + 1) × ℝ))) e F (spaceTime Ω T)
  rw [map_stHomeo_volume N hs hT, Measure.restrict_smul, integral_smul_measure] at h1
  have hpos : 0 < s ^ (N + 1) * T := mul_pos (pow_pos hs (N + 1)) hT
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul] at h1
  have hpre : (e ⁻¹' spaceTime Ω T) = spaceTime ((fun y : E (N + 1) => s • y) ⁻¹' Ω) 1 :=
    stHomeo_preimage_spaceTime hs hT Ω
  rw [hpre] at h1
  have hfun : (fun q => F (e q)) = (fun q => F (s • q.1, T * q.2)) := by
    funext q
    exact congrArg F (stHomeo_apply N s T hs.ne' hT.ne' q)
  rw [hfun] at h1
  calc
    ∫ p in spaceTime Ω T, F p =
        (s ^ (N + 1) * T) * ((s ^ (N + 1) * T)⁻¹ * ∫ p in spaceTime Ω T, F p) := by
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ = (s ^ (N + 1) * T) *
          ∫ q in spaceTime ((fun y : E (N + 1) => s • y) ⁻¹' Ω) 1, F (s • q.1, T * q.2) := by
      rw [h1]

private lemma ae_Ioo_rescaled {T : ℝ} (hT : 0 < T) {P : ℝ → Prop}
    (hP : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 1)), P τ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), P (T⁻¹ * t) := by
  let e : ℝ ≃ᵐ ℝ := (timeHomeo T⁻¹ (inv_ne_zero hT.ne')).toMeasurableEquiv
  have hpre : e ⁻¹' Set.Ioo 0 1 = Set.Ioo 0 T := by
    ext t
    change 0 < T⁻¹ * t ∧ T⁻¹ * t < 1 ↔ 0 < t ∧ t < T
    have hTinv : 0 < T⁻¹ := inv_pos.mpr hT
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨pos_of_mul_pos_right h0 hTinv.le, ?_⟩
      have hmul := mul_lt_mul_of_pos_left h1 hT
      simpa [← mul_assoc, mul_inv_cancel₀ hT.ne'] using hmul
    · rintro ⟨h0, h1⟩
      refine ⟨mul_pos hTinv h0, ?_⟩
      have hmul := mul_lt_mul_of_pos_left h1 hTinv
      simpa [inv_mul_cancel₀ hT.ne'] using hmul
  have hmap_rest :
      Measure.map e (volume.restrict (Set.Ioo 0 T)) =
        ENNReal.ofReal (T⁻¹)⁻¹ • (volume.restrict (Set.Ioo 0 1)) := by
    rw [← hpre, ← e.restrict_map, map_timeHomeo_volume (inv_pos.mpr hT), Measure.restrict_smul]
  have hqmp : Measure.QuasiMeasurePreserving e
      (volume.restrict (Set.Ioo 0 T)) (volume.restrict (Set.Ioo 0 1)) := by
    refine ⟨e.measurable, ?_⟩
    rw [hmap_rest]
    exact Measure.smul_absolutelyContinuous
  exact hqmp.ae hP

private lemma mul_log_mul_pos {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    c * a * Real.log (c * a) = c * (a * Real.log a) + (c * Real.log c) * a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · rw [Real.log_mul hc.ne' ha_pos.ne']
    ring

private lemma hasFiniteEntropy_preimage_smul_mul {N : ℕ} {Ω : Set (E (N + 1))} {s c : ℝ}
    {f : E (N + 1) → ℝ} (hΩ_open : IsOpen Ω) (hs : 0 < s) (hc : 0 < c) (hf : HasFiniteEntropy Ω f) :
    HasFiniteEntropy ((fun y : E (N + 1) => s • y) ⁻¹' Ω) (fun y => c * f (s • y)) := by
  rcases hf with ⟨hnonneg, hint, hent⟩
  have hint' : IntegrableOn (fun y => f (s • y)) ((fun y => s • y) ⁻¹' Ω) volume :=
    (integrableOn_comp_space_iff hs Ω f).mp hint
  have hent' :
      IntegrableOn (fun y => f (s • y) * Real.log (f (s • y)))
        ((fun y => s • y) ⁻¹' Ω) volume :=
    (integrableOn_comp_space_iff hs Ω (fun x => f x * Real.log (f x))).mp hent
  refine ⟨fun y hy => mul_nonneg hc.le (hnonneg (s • y) hy), hint'.const_mul c, ?_⟩
  have hlin :
      IntegrableOn
        (fun y => c * (f (s • y) * Real.log (f (s • y))) + (c * Real.log c) * f (s • y))
        ((fun y => s • y) ⁻¹' Ω) volume :=
    (hent'.const_mul c).add (hint'.const_mul (c * Real.log c))
  refine hlin.congr_fun (fun y hy => ?_) (hΩ_open.preimage (continuous_const_smul s)).measurableSet
  exact (mul_log_mul_pos hc (hnonneg (s • y) hy)).symm

private lemma hasLinfL1Entropy_lift {N : ℕ} {Ω : Set (E (N + 1))} {T : ℝ}
    (hT : 0 < T) {u' : E (N + 1) × ℝ → ℝ}
    (hu' : HasLinfL1Entropy ((fun y : E (N + 1) => Real.sqrt T • y) ⁻¹' Ω) 1 u') :
    HasLinfL1Entropy Ω T
      (fun p => u' ((Real.sqrt T)⁻¹ • p.1, T⁻¹ * p.2)) := by
  set s := Real.sqrt T
  have hs : 0 < s := Real.sqrt_pos.mpr hT
  rcases hu' with ⟨M, hM⟩
  refine ⟨s ^ (N + 1) * M, ?_⟩
  have hM_rescaled := ae_Ioo_rescaled hT hM
  filter_upwards [hM_rescaled] with t ht
  rcases ht with ⟨hint, hbound⟩
  have hcomp_eq :
      (fun y : E (N + 1) =>
          u' (s⁻¹ • (s • y), T⁻¹ * t) * Real.log (u' (s⁻¹ • (s • y), T⁻¹ * t))) =
        (fun y : E (N + 1) =>
          u' (y, T⁻¹ * t) * Real.log (u' (y, T⁻¹ * t))) := by
    funext y
    rw [inv_smul_smul₀ hs.ne']
  constructor
  · rw [integrableOn_comp_space_iff hs Ω]
    simpa only [hcomp_eq] using hint
  · rw [setIntegral_comp_space hs Ω]
    have habs_eq :
        (fun y : E (N + 1) =>
            |u' (s⁻¹ • (s • y), T⁻¹ * t) * Real.log (u' (s⁻¹ • (s • y), T⁻¹ * t))|) =
          (fun y : E (N + 1) =>
            |u' (y, T⁻¹ * t) * Real.log (u' (y, T⁻¹ * t))|) := by
      funext y
      rw [inv_smul_smul₀ hs.ne']
    rw [habs_eq]
    exact mul_le_mul_of_nonneg_left hbound (pow_nonneg hs.le (N + 1))

private lemma partialT_comp_stCLM {N : ℕ} {s T : ℝ}
    {φ : E (N + 1) × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (q : E (N + 1) × ℝ) :
    partialT (fun r => φ (s • r.1, T * r.2)) q = T * partialT φ (s • q.1, T * q.2) := by
  have hfun : (fun r : E (N + 1) × ℝ => φ (s • r.1, T * r.2)) = φ ∘ stCLM N s T := by
    funext r
    simp [stCLM_apply]
  have hdiff : DifferentiableAt ℝ φ (stCLM N s T q) := hφ.differentiable one_ne_zero (stCLM N s T q)
  have hfderiv : fderiv ℝ (φ ∘ stCLM N s T) q = (fderiv ℝ φ (stCLM N s T q)).comp (stCLM N s T) :=
    (hdiff.hasFDerivAt.comp q (stCLM N s T).hasFDerivAt).fderiv
  unfold partialT
  rw [hfun, hfderiv, ContinuousLinearMap.comp_apply]
  have hvec : stCLM N s T (0, 1) = T • ((0 : E (N + 1)), (1 : ℝ)) := by
    ext <;> simp [stCLM_apply]
  rw [hvec, map_smul, smul_eq_mul, stCLM_apply]

private lemma partialX_comp_stCLM {N : ℕ} {s T : ℝ}
    {φ : E (N + 1) × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (q : E (N + 1) × ℝ) (i : Fin (N + 1)) :
    partialX (fun r => φ (s • r.1, T * r.2)) q i = s * partialX φ (s • q.1, T * q.2) i := by
  have hfun : (fun r : E (N + 1) × ℝ => φ (s • r.1, T * r.2)) = φ ∘ stCLM N s T := by
    funext r
    simp [stCLM_apply]
  have hdiff : DifferentiableAt ℝ φ (stCLM N s T q) := hφ.differentiable one_ne_zero (stCLM N s T q)
  have hfderiv : fderiv ℝ (φ ∘ stCLM N s T) q = (fderiv ℝ φ (stCLM N s T q)).comp (stCLM N s T) :=
    (hdiff.hasFDerivAt.comp q (stCLM N s T).hasFDerivAt).fderiv
  unfold partialX
  rw [hfun, hfderiv, ContinuousLinearMap.comp_apply]
  have hvec :
      stCLM N s T (EuclideanSpace.single i (1 : ℝ), 0) =
        s • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) := by
    ext <;> simp [stCLM_apply]
  rw [hvec, map_smul, smul_eq_mul, stCLM_apply]

private lemma hasWeakSpatialGrad_lift {N : ℕ} {Ω : Set (E (N + 1))} {T : ℝ}
    (hT : 0 < T) {u' : E (N + 1) × ℝ → ℝ} {g' : E (N + 1) × ℝ → Fin (N + 1) → ℝ}
    (hwg : HasWeakSpatialGrad ((fun y : E (N + 1) => Real.sqrt T • y) ⁻¹' Ω) 1 u' g') :
    HasWeakSpatialGrad Ω T
      (fun p => u' ((Real.sqrt T)⁻¹ • p.1, T⁻¹ * p.2))
      (fun p i => (Real.sqrt T)⁻¹ * g' ((Real.sqrt T)⁻¹ • p.1, T⁻¹ * p.2) i) := by
  set s := Real.sqrt T
  have hs : 0 < s := Real.sqrt_pos.mpr hT
  rcases hwg with ⟨hu'_int, hg'_int, hibp⟩
  have hcancel : ∀ q : E (N + 1) × ℝ, (s⁻¹ • (s • q.1), T⁻¹ * (T * q.2)) = q := by
    intro ⟨y, τ⟩
    exact Prod.ext (inv_smul_smul₀ hs.ne' y) (by rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul])
  refine ⟨?_, ?_, ?_⟩
  · rw [integrableOn_comp_st_iff hs hT Ω]
    simpa only [hcancel] using hu'_int
  · intro i
    rw [integrableOn_comp_st_iff hs hT Ω]
    have hfun :
        (fun q : E (N + 1) × ℝ => s⁻¹ * g' (s⁻¹ • (s • q.1), T⁻¹ * (T * q.2)) i) =
          (fun q : E (N + 1) × ℝ => s⁻¹ * g' q i) := by
      funext q
      rw [hcancel q]
    rw [hfun]
    exact (hg'_int i).const_mul s⁻¹
  · intro i ψ hψ_diff hψ_supp hψ_tsupp
    let ψ' : E (N + 1) × ℝ → ℝ := fun q => ψ (s • q.1, T * q.2)
    have hψ'_eq_clm : ψ' = ψ ∘ stCLM N s T := by
      funext q
      simp [ψ', stCLM_apply]
    have hψ'_eq_homeo : ψ' = ψ ∘ stHomeo N s T hs.ne' hT.ne' := by
      funext q
      simp [ψ', stHomeo_apply]
    have hψ'_diff : ContDiff ℝ 1 ψ' := by
      rw [hψ'_eq_clm]
      exact hψ_diff.comp (stCLM N s T).contDiff
    have hψ'_supp : HasCompactSupport ψ' := by
      rw [hψ'_eq_homeo]
      exact hψ_supp.comp_homeomorph (stHomeo N s T hs.ne' hT.ne')
    have hψ'_tsupp : tsupport ψ' ⊆ spaceTime ((fun y : E (N + 1) => s • y) ⁻¹' Ω) 1 := by
      rw [hψ'_eq_homeo, ← stHomeo_preimage_spaceTime hs hT Ω]
      have hts : tsupport (ψ ∘ stHomeo N s T hs.ne' hT.ne') =
          (stHomeo N s T hs.ne' hT.ne') ⁻¹' tsupport ψ := by
        unfold tsupport
        have hsupp : Function.support (ψ ∘ stHomeo N s T hs.ne' hT.ne') =
            (stHomeo N s T hs.ne' hT.ne') ⁻¹' Function.support ψ := by
          ext q
          simp [Function.mem_support]
        rw [hsupp, (stHomeo N s T hs.ne' hT.ne').preimage_closure]
      rw [hts]
      exact Set.preimage_mono hψ_tsupp
    have hibp' := hibp i ψ' hψ'_diff hψ'_supp hψ'_tsupp
    rw [setIntegral_comp_st hs hT Ω, setIntegral_comp_st hs hT Ω]
    have hlhs :
        (fun q : E (N + 1) × ℝ =>
            u' (s⁻¹ • (s • q.1), T⁻¹ * (T * q.2)) * partialX ψ (s • q.1, T * q.2) i) =
          (fun q : E (N + 1) × ℝ => s⁻¹ * (u' q * partialX ψ' q i)) := by
      funext q
      rw [hcancel q, partialX_comp_stCLM hψ_diff q i]
      have hs0 : s ≠ 0 := hs.ne'
      field_simp [hs0]
    have hrhs :
        (fun q : E (N + 1) × ℝ =>
            s⁻¹ * g' (s⁻¹ • (s • q.1), T⁻¹ * (T * q.2)) i * ψ (s • q.1, T * q.2)) =
          (fun q : E (N + 1) × ℝ => s⁻¹ * (g' q i * ψ' q)) := by
      funext q
      rw [hcancel q]
      simp only [ψ', mul_assoc]
    rw [hlhs, hrhs, integral_const_mul, integral_const_mul, hibp']
    ring

lemma h1_proof : OMA.R_arxiv_2304_04329_R1.H1 := by
  intro N Ω T ρ₀ μ₀ hΩ hT hρ₀ hμ₀
  set s := Real.sqrt T
  have hs : 0 < s := Real.sqrt_pos.mpr hT
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT.le
  set c := s ^ (N + 1) * T
  have hc : 0 < c := mul_pos (pow_pos hs (N + 1)) hT
  set Ω' : Set (E (N + 1)) := (fun y : E (N + 1) => s • y) ⁻¹' Ω
  set ρ₀' : E (N + 1) → ℝ := fun y => c * ρ₀ (s • y)
  set μ₀' : E (N + 1) → ℝ := fun y => c * μ₀ (s • y)
  have hΩ' : IsBoundedLipschitzDomain Ω' := isBoundedLipschitzDomain_preimage_smul hΩ hs
  refine ⟨hΩ',
    hasFiniteEntropy_preimage_smul_mul hΩ.1 hs hc hρ₀,
    hasFiniteEntropy_preimage_smul_mul hΩ.1 hs hc hμ₀, ?_⟩
  rintro ⟨ρ', μ', gρ', gμ', hnonneg', hentρ', hentμ', hwgρ', hwgμ', hfluxρ', hfluxμ', hpde'⟩
  let ρ : E (N + 1) × ℝ → ℝ := fun p => ρ' (s⁻¹ • p.1, T⁻¹ * p.2)
  let μ : E (N + 1) × ℝ → ℝ := fun p => μ' (s⁻¹ • p.1, T⁻¹ * p.2)
  let gρ : E (N + 1) × ℝ → Fin (N + 1) → ℝ := fun p i => s⁻¹ * gρ' (s⁻¹ • p.1, T⁻¹ * p.2) i
  let gμ : E (N + 1) × ℝ → Fin (N + 1) → ℝ := fun p i => s⁻¹ * gμ' (s⁻¹ • p.1, T⁻¹ * p.2) i
  have hcancel : ∀ q : E (N + 1) × ℝ, (s⁻¹ • (s • q.1), T⁻¹ * (T * q.2)) = q := by
    intro ⟨y, τ⟩
    exact Prod.ext (inv_smul_smul₀ hs.ne' y) (by rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul])
  refine ⟨ρ, μ, gρ, gμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩ ⟨hx, ht0, ht1⟩
    have hmem : (s⁻¹ • x, T⁻¹ * t) ∈ spaceTime Ω' 1 := by
      refine ⟨?_, mul_pos (inv_pos.mpr hT) ht0, ?_⟩
      · change s • (s⁻¹ • x) ∈ Ω
        rwa [smul_inv_smul₀ hs.ne']
      · calc
          T⁻¹ * t < T⁻¹ * T := mul_lt_mul_of_pos_left ht1 (inv_pos.mpr hT)
          _ = 1 := inv_mul_cancel₀ hT.ne'
    exact hnonneg' (s⁻¹ • x, T⁻¹ * t) hmem
  · exact hasLinfL1Entropy_lift hT hentρ'
  · exact hasLinfL1Entropy_lift hT hentμ'
  · exact hasWeakSpatialGrad_lift hT hwgρ'
  · exact hasWeakSpatialGrad_lift hT hwgμ'
  · intro i
    rw [integrableOn_comp_st_iff hs hT Ω]
    have hfun :
        (fun q : E (N + 1) × ℝ => gρ (s • q.1, T * q.2) i +
            ρ (s • q.1, T * q.2) * gμ (s • q.1, T * q.2) i) =
          (fun q : E (N + 1) × ℝ => s⁻¹ * (gρ' q i + ρ' q * gμ' q i)) := by
      funext q
      simp only [ρ, gρ, gμ, hcancel q]
      ring
    rw [hfun]
    exact (hfluxρ' i).const_mul s⁻¹
  · intro i
    rw [integrableOn_comp_st_iff hs hT Ω]
    have hfun :
        (fun q : E (N + 1) × ℝ => gμ (s • q.1, T * q.2) i +
            μ (s • q.1, T * q.2) * gρ (s • q.1, T * q.2) i) =
          (fun q : E (N + 1) × ℝ => s⁻¹ * (gμ' q i + μ' q * gρ' q i)) := by
      funext q
      simp only [μ, gρ, gμ, hcancel q]
      ring
    rw [hfun]
    exact (hfluxμ' i).const_mul s⁻¹
  · intro φ₁ φ₂ hφ₁ hφ₂ hterm
    let φ₁' : E (N + 1) × ℝ → ℝ := fun q => φ₁ (s • q.1, T * q.2)
    let φ₂' : E (N + 1) × ℝ → ℝ := fun q => φ₂ (s • q.1, T * q.2)
    have hφ₁' : ContDiff ℝ 1 φ₁' := by
      have h : φ₁' = φ₁ ∘ stCLM N s T := by funext q; simp [φ₁', stCLM_apply]
      rw [h]
      exact hφ₁.comp (stCLM N s T).contDiff
    have hφ₂' : ContDiff ℝ 1 φ₂' := by
      have h : φ₂' = φ₂ ∘ stCLM N s T := by funext q; simp [φ₂', stCLM_apply]
      rw [h]
      exact hφ₂.comp (stCLM N s T).contDiff
    have hterm' : ∀ y ∈ Ω', φ₁' (y, 1) = 0 ∧ φ₂' (y, 1) = 0 := by
      intro y hy
      simpa [φ₁', φ₂', mul_one] using hterm (s • y) hy
    rcases hpde' φ₁' φ₂' hφ₁' hφ₂' hterm' with ⟨hpde1, hpde2⟩
    constructor
    · rw [setIntegral_comp_st hs hT Ω, setIntegral_comp_st hs hT Ω]
      have hdt :
          (fun q : E (N + 1) × ℝ => ρ (s • q.1, T * q.2) * partialT φ₁ (s • q.1, T * q.2)) =
            (fun q : E (N + 1) × ℝ => T⁻¹ * (ρ' q * partialT φ₁' q)) := by
        funext q
        simp only [ρ, hcancel q]
        rw [partialT_comp_stCLM hφ₁ q]
        have hT0 : T ≠ 0 := hT.ne'
        field_simp [hT0]
      have hinit1 :
          ∫ x in Ω, ρ₀ x * φ₁ (x, 0) =
            T⁻¹ * ∫ y in Ω', ρ₀' y * φ₁' (y, 0) := by
        rw [setIntegral_comp_space hs Ω]
        have hfun :
            (fun y : E (N + 1) => ρ₀' y * φ₁' (y, 0)) =
              (fun y : E (N + 1) => c * (ρ₀ (s • y) * φ₁ (s • y, 0))) := by
          funext y
          simp only [ρ₀', φ₁', mul_zero, mul_assoc]
        rw [hfun, integral_const_mul]
        have hT0 : T ≠ 0 := hT.ne'
        simp only [c, Ω']
        field_simp [hT0]
      have hrhs :
          (fun q : E (N + 1) × ℝ =>
              (∑ i : Fin (N + 1),
                (gρ (s • q.1, T * q.2) i + ρ (s • q.1, T * q.2) * gμ (s • q.1, T * q.2) i) *
                  partialX φ₁ (s • q.1, T * q.2) i) -
              ∫ x in Ω, ρ₀ x * φ₁ (x, 0)) =
            (fun q : E (N + 1) × ℝ =>
              T⁻¹ * ((∑ i : Fin (N + 1),
                (gρ' q i + ρ' q * gμ' q i) * partialX φ₁' q i) -
                ∫ y in Ω', ρ₀' y * φ₁' (y, 0))) := by
        funext q
        rw [hinit1, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ρ, gρ, gμ, hcancel q]
        rw [partialX_comp_stCLM hφ₁ q i]
        have hs0 : s ≠ 0 := hs.ne'
        rw [← hs2]
        field_simp [hs0]
      rw [hdt, hrhs, integral_const_mul, integral_const_mul, hpde1]
    · rw [setIntegral_comp_st hs hT Ω, setIntegral_comp_st hs hT Ω]
      have hdt :
          (fun q : E (N + 1) × ℝ => μ (s • q.1, T * q.2) * partialT φ₂ (s • q.1, T * q.2)) =
            (fun q : E (N + 1) × ℝ => T⁻¹ * (μ' q * partialT φ₂' q)) := by
        funext q
        simp only [μ, hcancel q]
        rw [partialT_comp_stCLM hφ₂ q]
        have hT0 : T ≠ 0 := hT.ne'
        field_simp [hT0]
      have hinit2 :
          ∫ x in Ω, μ₀ x * φ₂ (x, 0) =
            T⁻¹ * ∫ y in Ω', μ₀' y * φ₂' (y, 0) := by
        rw [setIntegral_comp_space hs Ω]
        have hfun :
            (fun y : E (N + 1) => μ₀' y * φ₂' (y, 0)) =
              (fun y : E (N + 1) => c * (μ₀ (s • y) * φ₂ (s • y, 0))) := by
          funext y
          simp only [μ₀', φ₂', mul_zero, mul_assoc]
        rw [hfun, integral_const_mul]
        have hT0 : T ≠ 0 := hT.ne'
        simp only [c, Ω']
        field_simp [hT0]
      have hrhs :
          (fun q : E (N + 1) × ℝ =>
              (∑ i : Fin (N + 1),
                (gμ (s • q.1, T * q.2) i + μ (s • q.1, T * q.2) * gρ (s • q.1, T * q.2) i) *
                  partialX φ₂ (s • q.1, T * q.2) i) -
              ∫ x in Ω, μ₀ x * φ₂ (x, 0)) =
            (fun q : E (N + 1) × ℝ =>
              T⁻¹ * ((∑ i : Fin (N + 1),
                (gμ' q i + μ' q * gρ' q i) * partialX φ₂' q i) -
                ∫ y in Ω', μ₀' y * φ₂' (y, 0))) := by
        funext q
        rw [hinit2, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [μ, gρ, gμ, hcancel q]
        rw [partialX_comp_stCLM hφ₂ q i]
        have hs0 : s ≠ 0 := hs.ne'
        rw [← hs2]
        field_simp [hs0]
      rw [hdt, hrhs, integral_const_mul, integral_const_mul, hpde2]

end OMA.P_arxiv_2304_04329_R1_H1

theorem OMA.solution : OMA.R_arxiv_2304_04329_R1.H1 :=
  OMA.P_arxiv_2304_04329_R1_H1.h1_proof
