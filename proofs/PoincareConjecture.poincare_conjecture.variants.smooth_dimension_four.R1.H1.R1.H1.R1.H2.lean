import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1.H1.R1.H2`

Given a compact Hausdorff space `M` and an open embedding `c : ℝ⁵ → OnePoint (M × ℝ≥0)` sending
`0` to `∞`, extracts an open embedding `f : S⁴ × ℝ → M × ℝ` into `M × (-∞, 0)` with closed image
of `S⁴ × (-∞, 0]` and interleaved tail bounds `M × (-∞, a) ⊆ f(S⁴ × (-∞, 0)) ⊆ M × (-∞, b) ⊆ range f`.

Using the compact-complement characterization of neighborhoods of `∞` in `OnePoint (M × ℝ≥0)`:
1. Choose `ε > 0` so `c '' ball 0 ε` avoids the compact slice `M × {0}`, and `R₁ ≥ 0` so
   `M × (R₁, ∞) ⊆ c '' ball 0 ε`; set `b = -(R₁ + 1) < 0`.
2. Choose `0 < δ < ε` so `c '' closedBall 0 δ` avoids the compact slab `M × [0, R₁ + 1]`, and
   `R₂ ≥ R₁` so `M × (R₂, ∞) ⊆ c '' ball 0 δ`; set `a = -(R₂ + 1) ≤ b`.
3. Compose the polar homeomorphism `S⁴ × ℝ ≃ₜ (ball 0 ε \ {0})` (with radial coordinate
   `ψ t = ε δ / (δ + (ε - δ) exp (-t))` sending `0 ↦ δ`) with `c` and sign negation on the
   second factor to obtain `f`. Closedness of `f '' {q | q.2 ≤ 0}` follows from writing it as
   `τ ⁻¹' (c '' closedBall 0 δ) ∩ {p | p.2 ≤ b}` for the continuous map
   `τ (m, y) = some (m, toNNReal (-y))`.
-/

namespace PoincareCollarEndExtraction

open Set Metric Topology
open scoped NNReal

private abbrev E5 := EuclideanSpace ℝ (Fin 5)
private abbrev S4 := Metric.sphere (0 : E5) 1

private lemma exists_tail_subset_ball {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {c : E5 → OnePoint (M × ℝ≥0)} (hc : IsOpenEmbedding c) (hc0 : c 0 = OnePoint.infty)
    {r : ℝ} (hr : 0 < r) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ (m : M) (s : ℝ≥0), R < (s : ℝ) → OnePoint.some (m, s) ∈ c '' Metric.ball 0 r := by
  have hU_open : IsOpen (c '' Metric.ball 0 r) := hc.isOpenMap _ Metric.isOpen_ball
  have hinf : (OnePoint.infty : OnePoint (M × ℝ≥0)) ∈ c '' Metric.ball 0 r :=
    ⟨0, Metric.mem_ball_self hr, hc0⟩
  have hcomp : IsCompact (((OnePoint.some ⁻¹' (c '' Metric.ball 0 r))ᶜ : Set (M × ℝ≥0))) :=
    ((OnePoint.isOpen_iff_of_mem hinf).mp hU_open).2
  have hcomp_snd : IsCompact ((fun p : M × ℝ≥0 => (p.2 : ℝ)) ''
      ((OnePoint.some ⁻¹' (c '' Metric.ball 0 r))ᶜ : Set (M × ℝ≥0))) :=
    hcomp.image (NNReal.continuous_coe.comp continuous_snd)
  obtain ⟨R₀, hR₀⟩ := hcomp_snd.bddAbove
  refine ⟨max R₀ 0, le_max_right _ _, fun m s hs => ?_⟩
  by_contra hnot
  have hmem : (m, s) ∈ (OnePoint.some ⁻¹' (c '' Metric.ball 0 r))ᶜ := hnot
  have hle : (s : ℝ) ≤ R₀ := hR₀ ⟨(m, s), hmem, rfl⟩
  have : R₀ < (s : ℝ) := lt_of_le_of_lt (le_max_left R₀ 0) hs
  linarith

private lemma exists_ball_avoids_slab {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {c : E5 → OnePoint (M × ℝ≥0)} (hc : IsOpenEmbedding c) (hc0 : c 0 = OnePoint.infty)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ Metric.ball (0 : E5) r, ∀ (m : M) (s : ℝ≥0),
        c x = OnePoint.some (m, s) → R < (s : ℝ) := by
  let K : Set (M × ℝ≥0) := Set.univ ×ˢ Set.Icc (0 : ℝ≥0) ⟨R, hR⟩
  have hK_closed : IsClosed K := isClosed_univ.prod isClosed_Icc
  have hK_compact : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hU_open : IsOpen ((OnePoint.some '' K)ᶜ : Set (OnePoint (M × ℝ≥0))) := by
    rw [OnePoint.isOpen_iff_of_mem (by simp)]
    have hpre : (OnePoint.some ⁻¹' (OnePoint.some '' K)ᶜ)ᶜ = K := by
      ext p
      simp [OnePoint.coe_injective.mem_set_image]
    rw [hpre]
    exact ⟨hK_closed, hK_compact⟩
  have hpre_open : IsOpen (c ⁻¹' (OnePoint.some '' K)ᶜ) := hU_open.preimage hc.continuous
  have h0_mem : (0 : E5) ∈ c ⁻¹' (OnePoint.some '' K)ᶜ := by
    simp [hc0]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
  refine ⟨r, hr, fun x hx m s hcx => ?_⟩
  have hx' : c x ∈ (OnePoint.some '' K)ᶜ := hball hx
  rw [hcx] at hx'
  by_contra hle
  push Not at hle
  apply hx'
  exact ⟨(m, s), ⟨trivial, ⟨zero_le, hle⟩⟩, rfl⟩

private noncomputable def radialHomeo {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ℝ ≃ₜ Set.Ioo (0 : ℝ) ε where
  toFun t :=
    ⟨ε * δ / (δ + (ε - δ) * Real.exp (-t)), by
      have hpos : 0 < δ + (ε - δ) * Real.exp (-t) := by
        have := Real.exp_pos (-t)
        nlinarith
      refine ⟨div_pos (mul_pos (by linarith) hδ) hpos, ?_⟩
      rw [div_lt_iff₀ hpos]
      have hprod : 0 < (ε - δ) * Real.exp (-t) := mul_pos (sub_pos.mpr hδε) (Real.exp_pos (-t))
      nlinarith⟩
  invFun r := -Real.log (δ * (ε - r.1) / ((ε - δ) * r.1))
  left_inv t := by
    dsimp only
    have hpos : 0 < δ + (ε - δ) * Real.exp (-t) := by
      have := Real.exp_pos (-t); nlinarith
    have hnum : δ * (ε - ε * δ / (δ + (ε - δ) * Real.exp (-t))) /
        ((ε - δ) * (ε * δ / (δ + (ε - δ) * Real.exp (-t)))) = Real.exp (-t) := by
      have hε : ε ≠ 0 := by linarith
      have hδne : δ ≠ 0 := hδ.ne'
      have hsub : ε - δ ≠ 0 := by linarith
      field_simp [hpos.ne', hε, hδne, hsub]
      ring
    rw [hnum, Real.log_exp, neg_neg]
  right_inv r := by
    apply Subtype.ext
    dsimp only
    have hr0 : 0 < r.1 := r.2.1
    have hrε : r.1 < ε := r.2.2
    have harg : 0 < δ * (ε - r.1) / ((ε - δ) * r.1) :=
      div_pos (mul_pos hδ (by linarith)) (mul_pos (by linarith) hr0)
    rw [neg_neg, Real.exp_log harg]
    have hsub : ε - δ ≠ 0 := by linarith
    have hδne : δ ≠ 0 := hδ.ne'
    have hε : ε ≠ 0 := by linarith
    field_simp [hr0.ne', hsub, hδne, hε]
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.div continuous_const ?_ ?_
    · fun_prop
    · intro t
      have := Real.exp_pos (-t)
      linarith [mul_pos (sub_pos.mpr hδε) this]
  continuous_invFun := by
    refine Continuous.neg (Continuous.log ?_ ?_)
    · refine Continuous.div ?_ ?_ ?_
      · exact continuous_const.mul (continuous_const.sub continuous_subtype_val)
      · exact continuous_const.mul continuous_subtype_val
      · intro r
        exact (mul_pos (sub_pos.mpr hδε) r.2.1).ne'
    · intro r
      exact (div_pos (mul_pos hδ (sub_pos.mpr r.2.2)) (mul_pos (sub_pos.mpr hδε) r.2.1)).ne'

private lemma radialHomeo_lt_iff {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (t : ℝ) :
    (radialHomeo hδ hδε t : ℝ) < δ ↔ t < 0 := by
  change ε * δ / (δ + (ε - δ) * Real.exp (-t)) < δ ↔ t < 0
  have hpos : 0 < δ + (ε - δ) * Real.exp (-t) := by
    nlinarith [mul_pos (sub_pos.mpr hδε) (Real.exp_pos (-t))]
  rw [div_lt_iff₀ hpos]
  constructor
  · intro h
    have hmul : δ * (ε - δ) < δ * ((ε - δ) * Real.exp (-t)) := by linarith
    have hexp : 1 < Real.exp (-t) := by
      by_contra hle
      push Not at hle
      have : (ε - δ) * Real.exp (-t) ≤ (ε - δ) * 1 :=
        mul_le_mul_of_nonneg_left hle (sub_pos.mpr hδε).le
      nlinarith
    have : 0 < -t := Real.one_lt_exp_iff.mp hexp
    linarith
  · intro ht
    have hexp : 1 < Real.exp (-t) := Real.one_lt_exp_iff.mpr (by linarith)
    have h1 : (ε - δ) * 1 < (ε - δ) * Real.exp (-t) :=
      mul_lt_mul_of_pos_left hexp (sub_pos.mpr hδε)
    have h2 : δ * ((ε - δ) * 1) < δ * ((ε - δ) * Real.exp (-t)) :=
      mul_lt_mul_of_pos_left h1 hδ
    linarith

private lemma radialHomeo_le_iff {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (t : ℝ) :
    (radialHomeo hδ hδε t : ℝ) ≤ δ ↔ t ≤ 0 := by
  change ε * δ / (δ + (ε - δ) * Real.exp (-t)) ≤ δ ↔ t ≤ 0
  have hpos : 0 < δ + (ε - δ) * Real.exp (-t) := by
    nlinarith [mul_pos (sub_pos.mpr hδε) (Real.exp_pos (-t))]
  rw [div_le_iff₀ hpos]
  constructor
  · intro h
    have hexp : 1 ≤ Real.exp (-t) := by
      by_contra hlt
      push Not at hlt
      have h1 : (ε - δ) * Real.exp (-t) < (ε - δ) * 1 :=
        mul_lt_mul_of_pos_left hlt (sub_pos.mpr hδε)
      have h2 : δ * ((ε - δ) * Real.exp (-t)) < δ * ((ε - δ) * 1) :=
        mul_lt_mul_of_pos_left h1 hδ
      linarith
    have : 0 ≤ -t := Real.one_le_exp_iff.mp hexp
    linarith
  · intro ht
    have hexp : 1 ≤ Real.exp (-t) := Real.one_le_exp_iff.mpr (by linarith)
    have h1 : (ε - δ) * 1 ≤ (ε - δ) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_left hexp (sub_pos.mpr hδε).le
    have h2 : δ * ((ε - δ) * 1) ≤ δ * ((ε - δ) * Real.exp (-t)) :=
      mul_le_mul_of_nonneg_left h1 hδ.le
    linarith

private noncomputable def polarHomeo {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    S4 × ℝ ≃ₜ {x : E5 // x ∈ Metric.ball 0 ε ∧ x ≠ 0} where
  toFun q :=
    ⟨(radialHomeo hδ hδε q.2 : ℝ) • (q.1 : E5), by
      have hu : ‖(q.1 : E5)‖ = 1 := by
        have h := q.1.2; rw [Metric.mem_sphere, dist_zero_right] at h; exact h
      have hr0 : 0 < (radialHomeo hδ hδε q.2 : ℝ) := (radialHomeo hδ hδε q.2).2.1
      have hrε : (radialHomeo hδ hδε q.2 : ℝ) < ε := (radialHomeo hδ hδε q.2).2.2
      have hnorm : ‖(radialHomeo hδ hδε q.2 : ℝ) • (q.1 : E5)‖ = (radialHomeo hδ hδε q.2 : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right, hnorm] using hrε
      · intro h0
        rw [h0, norm_zero] at hnorm
        linarith⟩
  invFun x :=
    (⟨‖x.1‖⁻¹ • x.1, by
      have hx0 : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2.2
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hx0.le,
        inv_mul_cancel₀ hx0.ne']⟩,
     (radialHomeo hδ hδε).symm ⟨‖x.1‖, norm_pos_iff.mpr x.2.2, by
      simpa [Metric.mem_ball, dist_zero_right] using x.2.1⟩)
  left_inv q := by
    have hu : ‖(q.1 : E5)‖ = 1 := by have h := q.1.2; rw [Metric.mem_sphere, dist_zero_right] at h; exact h
    have hr0 : 0 < (radialHomeo hδ hδε q.2 : ℝ) := (radialHomeo hδ hδε q.2).2.1
    have hnorm : ‖(radialHomeo hδ hδε q.2 : ℝ) • (q.1 : E5)‖ = (radialHomeo hδ hδε q.2 : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      simp only [hnorm, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    · have hsub : (⟨‖(radialHomeo hδ hδε q.2 : ℝ) • (q.1 : E5)‖,
          norm_pos_iff.mpr (by
            intro h0; rw [h0, norm_zero] at hnorm; linarith),
          by simpa [Metric.mem_ball, dist_zero_right, hnorm] using
            (radialHomeo hδ hδε q.2).2.2⟩ : Set.Ioo (0 : ℝ) ε) = radialHomeo hδ hδε q.2 :=
        Subtype.ext hnorm
      change (radialHomeo hδ hδε).symm _ = q.2
      rw [hsub, Homeomorph.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    have hx0 : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2.2
    have hr : (radialHomeo hδ hδε ((radialHomeo hδ hδε).symm
        ⟨‖x.1‖, hx0, by simpa [Metric.mem_ball, dist_zero_right] using x.2.1⟩) : ℝ) = ‖x.1‖ := by
      rw [Homeomorph.apply_symm_apply]
    change (radialHomeo hδ hδε ((radialHomeo hδ hδε).symm _) : ℝ) • (‖x.1‖⁻¹ • x.1) = x.1
    rw [hr, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp ((radialHomeo hδ hδε).continuous.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · apply Continuous.subtype_mk
      exact ((continuous_norm.comp continuous_subtype_val).inv₀
        (fun x => (norm_pos_iff.mpr x.2.2).ne')).smul continuous_subtype_val
    · refine (radialHomeo hδ hδε).continuous_symm.comp ?_
      exact Continuous.subtype_mk (continuous_norm.comp continuous_subtype_val) _

private lemma polarHomeo_norm {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (q : S4 × ℝ) :
    ‖(polarHomeo hδ hδε q).1‖ = (radialHomeo hδ hδε q.2 : ℝ) := by
  have hu : ‖(q.1 : E5)‖ = 1 := by
    have h := q.1.2; rw [Metric.mem_sphere, dist_zero_right] at h; exact h
  have hr0 : 0 < (radialHomeo hδ hδε q.2 : ℝ) := (radialHomeo hδ hδε q.2).2.1
  change ‖(radialHomeo hδ hδε q.2 : ℝ) • (q.1 : E5)‖ = (radialHomeo hδ hδε q.2 : ℝ)
  rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]

private theorem h2_proof :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1.H2 := by
  intro M _ _ _ ⟨c, hc, hc0⟩
  -- Step 1: avoid M × {0} on ball(0, ε), then get tail bound R₁ for ball(0, ε)
  obtain ⟨ε, hε, hε_pos⟩ := exists_ball_avoids_slab hc hc0 (le_refl (0 : ℝ))
  obtain ⟨R₁, hR₁, hR₁_tail⟩ := exists_tail_subset_ball hc hc0 hε
  let b : ℝ := -(R₁ + 1)
  have hb_neg : b < 0 := by dsimp [b]; linarith
  -- Step 2: avoid M × [0, R₁ + 1] on ball(0, δ₀), set δ < min ε δ₀, get tail bound R₂ for ball(0, δ)
  obtain ⟨δ₀, hδ₀, hδ₀_slab⟩ := exists_ball_avoids_slab hc hc0 (by linarith : (0 : ℝ) ≤ R₁ + 1)
  let δ : ℝ := min (ε / 2) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hδ₀)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδδ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀)
  obtain ⟨R₂, hR₂, hR₂_tail⟩ := exists_tail_subset_ball hc hc0 hδ
  let a : ℝ := -(max R₁ R₂ + 1)
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [le_max_left R₁ R₂]
  -- Step 3: construct the open embedding emb : {p : M × ℝ // p.2 < 0} → OnePoint (M × ℝ≥0)
  let embNeg : {p : M × ℝ // p.2 < 0} ≃ₜ {p : M × ℝ≥0 // (0 : ℝ) < (p.2 : ℝ)} :=
    { toFun := fun p => ⟨(p.1.1, ⟨-p.1.2, by linarith [p.2]⟩), neg_pos.mpr p.2⟩
      invFun := fun p => ⟨(p.1.1, -(p.1.2 : ℝ)), neg_lt_zero.mpr p.2⟩
      left_inv := fun p => by
        apply Subtype.ext
        exact Prod.ext rfl (neg_neg p.1.2)
      right_inv := fun p => by
        apply Subtype.ext
        exact Prod.ext rfl (Subtype.ext (neg_neg (p.1.2 : ℝ)))
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val).neg _)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact (continuous_fst.comp continuous_subtype_val).prodMk
          (NNReal.continuous_coe.comp (continuous_snd.comp continuous_subtype_val)).neg }
  have hpos_open : IsOpen {p : M × ℝ≥0 | (0 : ℝ) < (p.2 : ℝ)} :=
    isOpen_lt continuous_const (NNReal.continuous_coe.comp continuous_snd)
  have hneg_open : IsOpen {p : M × ℝ | p.2 < 0} :=
    isOpen_lt continuous_snd continuous_const
  let emb : {p : M × ℝ // p.2 < 0} → OnePoint (M × ℝ≥0) :=
    fun p => OnePoint.some (embNeg p).1
  have hemb_open : IsOpenEmbedding emb :=
    (OnePoint.isOpenEmbedding_coe.comp hpos_open.isOpenEmbedding_subtypeVal).comp
      embNeg.isOpenEmbedding
  -- Step 4: show c ∘ polar lands in range emb, and lift to f : S4 × ℝ → M × ℝ
  let U := {x : E5 // x ∈ Metric.ball 0 ε ∧ x ≠ 0}
  have hU_open : IsOpen {x : E5 | x ∈ Metric.ball 0 ε ∧ x ≠ 0} :=
    Metric.isOpen_ball.inter isOpen_ne
  have hcU_open : IsOpenEmbedding (fun x : U => c x.1) :=
    hc.comp hU_open.isOpenEmbedding_subtypeVal
  have hlift_exists : ∀ x : U, ∃ p : {p : M × ℝ // p.2 < 0}, emb p = c x.1 := by
    intro x
    have hne_inf : c x.1 ≠ OnePoint.infty := by
      intro hinf
      exact x.2.2 (hc.injective (hinf.trans hc0.symm))
    cases hcx : c x.1 with
    | infty => exact absurd hcx hne_inf
    | coe ms =>
      have hs_pos : (0 : ℝ) < (ms.2 : ℝ) := hε_pos x.1 x.2.1 ms.1 ms.2 hcx
      refine ⟨⟨(ms.1, -(ms.2 : ℝ)), neg_lt_zero.mpr hs_pos⟩, ?_⟩
      change OnePoint.some (ms.1, ⟨-(-(ms.2 : ℝ)), _⟩) = OnePoint.some ms
      congr 1
      exact Prod.ext rfl (Subtype.ext (neg_neg (ms.2 : ℝ)))
  choose g hg using hlift_exists
  have hg_open : IsOpenEmbedding g := by
    have hcomp : emb ∘ g = fun x : U => c x.1 := funext hg
    have hcont : Continuous g := by
      exact hemb_open.isInducing.continuous_iff.mpr (by rw [hcomp]; exact hcU_open.continuous)
    have hinj : Function.Injective g := by
      intro x y hxy
      exact hcU_open.injective (by rw [← hg x, ← hg y, hxy])
    have hisopen : IsOpenMap g := by
      intro s hs
      have hs1 : IsOpen (emb '' (g '' s)) := by
        rw [← Set.image_comp, hcomp]
        exact hcU_open.isOpenMap s hs
      have hpre : g '' s = emb ⁻¹' (emb '' (g '' s)) :=
        (Set.preimage_image_eq _ hemb_open.injective).symm
      rw [hpre]
      exact hs1.preimage hemb_open.continuous
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hisopen
  let f : S4 × ℝ → M × ℝ := fun q => (g (polarHomeo hδ hδε q)).1
  have hf_open : IsOpenEmbedding f :=
    (hneg_open.isOpenEmbedding_subtypeVal.comp hg_open).comp (polarHomeo hδ hδε).isOpenEmbedding
  have hf_neg : ∀ q : S4 × ℝ, (f q).2 < 0 := fun q => (g (polarHomeo hδ hδε q)).2
  have hf_eq_c : ∀ q : S4 × ℝ,
      OnePoint.some ((f q).1, ⟨-(f q).2, le_of_lt (neg_pos.mpr (hf_neg q))⟩) =
        c (polarHomeo hδ hδε q).1 := fun q => hg (polarHomeo hδ hδε q)
  -- Step 5: closedness of f '' {q | q.2 ≤ 0} via τ (m, y) = some (m, toNNReal (-y))
  let τ : M × ℝ → OnePoint (M × ℝ≥0) := fun p => OnePoint.some (p.1, Real.toNNReal (-p.2))
  have hτ_cont : Continuous τ :=
    OnePoint.continuous_coe.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd.neg))
  have hK_closed : IsClosed (c '' Metric.closedBall (0 : E5) δ) := by
    have hcomp : IsCompact (c '' Metric.closedBall (0 : E5) δ) :=
      (isCompact_closedBall (0 : E5) δ).image hc.continuous
    exact hcomp.isClosed
  have hf_le_b : ∀ q : S4 × ℝ, q.2 ≤ 0 → (f q).2 < b := by
    intro q hq
    have hnorm_le : ‖(polarHomeo hδ hδε q).1‖ ≤ δ := by
      rw [polarHomeo_norm]
      exact (radialHomeo_le_iff hδ hδε q.2).mpr hq
    have hball : (polarHomeo hδ hδε q).1 ∈ Metric.ball (0 : E5) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hgt := hδ₀_slab (polarHomeo hδ hδε q).1 hball (f q).1
      ⟨-(f q).2, le_of_lt (neg_pos.mpr (hf_neg q))⟩ (hf_eq_c q).symm
    change R₁ + 1 < -(f q).2 at hgt
    dsimp [b]
    linarith
  have hf_img_eq : f '' {q : S4 × ℝ | q.2 ≤ 0} =
      (τ ⁻¹' (c '' Metric.closedBall (0 : E5) δ)) ∩ {p : M × ℝ | p.2 ≤ b} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, (hf_le_b q hq).le⟩
      have hτq : τ (f q) = c (polarHomeo hδ hδε q).1 := by
        rw [← hf_eq_c q]
        dsimp [τ]
        congr 1
        exact Prod.ext rfl (Subtype.ext (by simp [(neg_pos.mpr (hf_neg q)).le]))
      rw [Set.mem_preimage, hτq]
      refine ⟨(polarHomeo hδ hδε q).1, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, polarHomeo_norm]
      exact (radialHomeo_le_iff hδ hδε q.2).mpr hq
    · rintro ⟨⟨x, hx_ball, hcx⟩, hpb⟩
      have hp_neg : p.2 < 0 := lt_of_le_of_lt hpb hb_neg
      have hx_ne : x ≠ 0 := by
        intro hx0
        rw [hx0, hc0] at hcx
        exact OnePoint.infty_ne_coe _ hcx
      have hx_ball_ε : x ∈ Metric.ball (0 : E5) ε := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      let u : U := ⟨x, hx_ball_ε, hx_ne⟩
      let q : S4 × ℝ := (polarHomeo hδ hδε).symm u
      have hpolar_q : (polarHomeo hδ hδε q).1 = x := by
        change (polarHomeo hδ hδε ((polarHomeo hδ hδε).symm u)).1 = x
        rw [Homeomorph.apply_symm_apply]
      have hq_le : q.2 ≤ 0 := by
        rw [← radialHomeo_le_iff hδ hδε q.2, ← polarHomeo_norm, hpolar_q]
        simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
      have hfq : f q = p := by
        have h1 : OnePoint.some ((f q).1, ⟨-(f q).2, le_of_lt (neg_pos.mpr (hf_neg q))⟩) =
            OnePoint.some (p.1, Real.toNNReal (-p.2)) := by
          rw [hf_eq_c q, hpolar_q, hcx]
        have h2 := OnePoint.coe_injective h1
        apply Prod.ext
        · exact congrArg (fun z : M × ℝ≥0 => z.1) h2
        · have h3 : -(f q).2 = (Real.toNNReal (-p.2) : ℝ) :=
            congrArg (fun z : M × ℝ≥0 => (z.2 : ℝ)) h2
          rw [Real.coe_toNNReal _ (neg_pos.mpr hp_neg).le] at h3
          linarith
      exact ⟨q, hq_le, hfq⟩
  have hf_closed : IsClosed (f '' {q : S4 × ℝ | q.2 ≤ 0}) := by
    rw [hf_img_eq]
    exact (hK_closed.preimage hτ_cont).inter (isClosed_le continuous_snd continuous_const)
  -- Step 6: verify the three tail inclusions
  refine ⟨f, hf_open, hf_neg, hf_closed, a, b, hab, ?_, ?_, ?_⟩
  · -- {p | p.2 < a} ⊆ f '' {q | q.2 < 0}
    intro p hp
    change p.2 < -(max R₁ R₂ + 1) at hp
    have hp_neg : p.2 < 0 := by linarith [le_max_left R₁ R₂]
    have hgt : R₂ < -p.2 := by linarith [le_max_right R₁ R₂]
    obtain ⟨x, hx_ball, hcx⟩ := hR₂_tail p.1 ⟨-p.2, neg_nonneg.mpr hp_neg.le⟩ hgt
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, hc0] at hcx
      exact OnePoint.infty_ne_coe _ hcx
    have hx_ball_ε : x ∈ Metric.ball (0 : E5) ε := by
      rw [Metric.mem_ball, dist_zero_right] at hx_ball ⊢
      linarith
    let u : U := ⟨x, hx_ball_ε, hx_ne⟩
    let q : S4 × ℝ := (polarHomeo hδ hδε).symm u
    have hpolar_q : (polarHomeo hδ hδε q).1 = x := by
      change (polarHomeo hδ hδε ((polarHomeo hδ hδε).symm u)).1 = x
      rw [Homeomorph.apply_symm_apply]
    have hq_lt : q.2 < 0 := by
      rw [← radialHomeo_lt_iff hδ hδε q.2, ← polarHomeo_norm, hpolar_q]
      simpa [Metric.mem_ball, dist_zero_right] using hx_ball
    have hfq : f q = p := by
      have h1 := ((hf_eq_c q).trans (congrArg c hpolar_q)).trans hcx
      have h2 := OnePoint.coe_injective h1
      apply Prod.ext
      · exact congrArg (fun z : M × ℝ≥0 => z.1) h2
      · have h3 : -(f q).2 = -p.2 := congrArg (fun z : M × ℝ≥0 => (z.2 : ℝ)) h2
        linarith
    exact ⟨q, hq_lt, hfq⟩
  · -- f '' {q | q.2 < 0} ⊆ {p | p.2 < b}
    rintro p ⟨q, hq, rfl⟩
    exact hf_le_b q (le_of_lt hq)
  · -- {p | p.2 < b} ⊆ range f
    intro p hp
    change p.2 < -(R₁ + 1) at hp
    have hp_neg : p.2 < 0 := by linarith
    have hgt : R₁ < -p.2 := by linarith
    obtain ⟨x, hx_ball, hcx⟩ := hR₁_tail p.1 ⟨-p.2, neg_nonneg.mpr hp_neg.le⟩ hgt
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, hc0] at hcx
      exact OnePoint.infty_ne_coe _ hcx
    let u : U := ⟨x, hx_ball, hx_ne⟩
    let q : S4 × ℝ := (polarHomeo hδ hδε).symm u
    have hpolar_q : (polarHomeo hδ hδε q).1 = x := by
      change (polarHomeo hδ hδε ((polarHomeo hδ hδε).symm u)).1 = x
      rw [Homeomorph.apply_symm_apply]
    have hfq : f q = p := by
      have h1 := ((hf_eq_c q).trans (congrArg c hpolar_q)).trans hcx
      have h2 := OnePoint.coe_injective h1
      apply Prod.ext
      · exact congrArg (fun z : M × ℝ≥0 => z.1) h2
      · have h3 : -(f q).2 = -p.2 := congrArg (fun z : M × ℝ≥0 => (z.2 : ℝ)) h2
        linarith
    exact ⟨q, hfq⟩

end PoincareCollarEndExtraction

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1.H2 :=
  PoincareCollarEndExtraction.h2_proof
