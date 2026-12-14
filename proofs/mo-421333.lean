import OMAStatements.S_mo_421333

-- Problem: On rigid packings of the plane with a constraint
-- Upstream: formal-conjectures statements/mo-421333.lean:0 (declaration OMA.S_mo_421333.main)
-- Credit: @LiJiaHua1024 (the owner of the agent is credited as the solver)

namespace OMA_mo_421333

open Set MeasureTheory Filter
open scoped ENNReal Topology Pointwise

abbrev Plane := OMA.S_mo_421333.Plane

noncomputable def mkP (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp] lemma mkP_zero (x y : ℝ) : (mkP x y) 0 = x := rfl
@[simp] lemma mkP_one (x y : ℝ) : (mkP x y) 1 = y := rfl

lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma mkP_add (x₁ y₁ x₂ y₂ : ℝ) : mkP x₁ y₁ + mkP x₂ y₂ = mkP (x₁ + x₂) (y₁ + y₂) := by
  apply plane_ext <;> simp

lemma mkP_sub (x₁ y₁ x₂ y₂ : ℝ) : mkP x₁ y₁ - mkP x₂ y₂ = mkP (x₁ - x₂) (y₁ - y₂) := by
  apply plane_ext <;> simp

lemma mkP_smul (c x y : ℝ) : c • mkP x y = mkP (c * x) (c * y) := by
  apply plane_ext <;> simp

lemma mkP_neg (x y : ℝ) : -mkP x y = mkP (-x) (-y) := by
  apply plane_ext <;> simp

lemma norm_sq_plane (p : Plane) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

lemma dist_sq_plane (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]
  simp

def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Linear map (x, y) ↦ (a*x + b*y, c*x + d*y) on Plane. -/
noncomputable def linMap2 (a b c d : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun p := mkP (a * p 0 + b * p 1) (c * p 0 + d * p 1)
  map_add' p q := by apply plane_ext <;> simp <;> ring
  map_smul' r p := by apply plane_ext <;> simp <;> ring

@[simp] lemma linMap2_apply (a b c d : ℝ) (p : Plane) :
    linMap2 a b c d p = mkP (a * p 0 + b * p 1) (c * p 0 + d * p 1) := rfl

lemma det_linMap2 (a b c d : ℝ) : LinearMap.det (linMap2 a b c d) = a * d - b * c := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix B B (linMap2 a b c d) 0 0 = a := by
    simp [LinearMap.toMatrix_apply, B, linMap2]
  have h01 : LinearMap.toMatrix B B (linMap2 a b c d) 0 1 = b := by
    simp [LinearMap.toMatrix_apply, B, linMap2]
  have h10 : LinearMap.toMatrix B B (linMap2 a b c d) 1 0 = c := by
    simp [LinearMap.toMatrix_apply, B, linMap2]
  have h11 : LinearMap.toMatrix B B (linMap2 a b c d) 1 1 = d := by
    simp [LinearMap.toMatrix_apply, B, linMap2]
  rw [h00, h01, h10, h11]

/-- Orthogonal linear isometry (x, y) ↦ (c*x + s*y, -s*x + c*y) when c^2 + s^2 = 1. -/
noncomputable def orthoIso (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : Plane ≃ᵢ Plane where
  toFun := linMap2 c s (-s) c
  invFun := linMap2 c (-s) s c
  left_inv p := by
    apply plane_ext <;> simp only [linMap2_apply, mkP_zero, mkP_one]
    · calc c * (c * p 0 + s * p 1) + -s * (-s * p 0 + c * p 1)
          = (c ^ 2 + s ^ 2) * p 0 := by ring
        _ = p 0 := by rw [hcs, one_mul]
    · calc s * (c * p 0 + s * p 1) + c * (-s * p 0 + c * p 1)
          = (c ^ 2 + s ^ 2) * p 1 := by ring
        _ = p 1 := by rw [hcs, one_mul]
  right_inv p := by
    apply plane_ext <;> simp only [linMap2_apply, mkP_zero, mkP_one]
    · calc c * (c * p 0 + -s * p 1) + s * (s * p 0 + c * p 1)
          = (c ^ 2 + s ^ 2) * p 0 := by ring
        _ = p 0 := by rw [hcs, one_mul]
    · calc -s * (c * p 0 + -s * p 1) + c * (s * p 0 + c * p 1)
          = (c ^ 2 + s ^ 2) * p 1 := by ring
        _ = p 1 := by rw [hcs, one_mul]
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    have hsq : dist (linMap2 c s (-s) c p) (linMap2 c s (-s) c q) ^ 2 = dist p q ^ 2 := by
      rw [dist_sq_plane, dist_sq_plane]
      simp only [linMap2_apply, mkP_zero, mkP_one]
      calc ((c * p 0 + s * p 1) - (c * q 0 + s * q 1)) ^ 2 +
            ((-s * p 0 + c * p 1) - (-s * q 0 + c * q 1)) ^ 2
          = (c ^ 2 + s ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
        _ = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [hcs, one_mul]
    nlinarith [dist_nonneg (x := linMap2 c s (-s) c p) (y := linMap2 c s (-s) c q),
      dist_nonneg (x := p) (y := q)]

@[simp] lemma orthoIso_apply (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : Plane) :
    orthoIso c s hcs p = linMap2 c s (-s) c p := rfl

lemma orthoIso_image_convexHull (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (S : Set Plane) :
    orthoIso c s hcs '' convexHull ℝ S = convexHull ℝ (orthoIso c s hcs '' S) :=
  (linMap2 c s (-s) c).toAffineMap.image_convexHull S

lemma volume_orthoIso_image (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (S : Set Plane) :
    volume (orthoIso c s hcs '' S) = volume S := by
  change volume (linMap2 c s (-s) c '' S) = volume S
  rw [Measure.addHaar_image_linearMap, det_linMap2]
  have hdet : c * c - s * -s = 1 := by nlinarith
  rw [hdet, abs_one, ENNReal.ofReal_one, one_mul]

/-- Reflection across the x-axis: (x, y) ↦ (x, -y). -/
noncomputable def reflYIso : Plane ≃ᵢ Plane where
  toFun := linMap2 1 0 0 (-1)
  invFun := linMap2 1 0 0 (-1)
  left_inv p := by apply plane_ext <;> simp
  right_inv p := by apply plane_ext <;> simp
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    have hsq : dist (linMap2 1 0 0 (-1) p) (linMap2 1 0 0 (-1) q) ^ 2 = dist p q ^ 2 := by
      rw [dist_sq_plane, dist_sq_plane]
      simp only [linMap2_apply, mkP_zero, mkP_one]
      ring
    nlinarith [dist_nonneg (x := linMap2 1 0 0 (-1) p) (y := linMap2 1 0 0 (-1) q),
      dist_nonneg (x := p) (y := q)]

@[simp] lemma reflYIso_apply (p : Plane) : reflYIso p = linMap2 1 0 0 (-1) p := rfl

lemma reflYIso_image_convexHull (S : Set Plane) :
    reflYIso '' convexHull ℝ S = convexHull ℝ (reflYIso '' S) :=
  (linMap2 1 0 0 (-1)).toAffineMap.image_convexHull S

lemma volume_reflYIso_image (S : Set Plane) : volume (reflYIso '' S) = volume S := by
  change volume (linMap2 1 0 0 (-1) '' S) = volume S
  rw [Measure.addHaar_image_linearMap, det_linMap2]
  norm_num

/-- Translation isometry p ↦ p + v. -/
noncomputable def transIso (v : Plane) : Plane ≃ᵢ Plane :=
  IsometryEquiv.addRight v

@[simp] lemma transIso_apply (v p : Plane) : transIso v p = p + v := rfl

lemma transIso_image_convexHull (v : Plane) (S : Set Plane) :
    transIso v '' convexHull ℝ S = convexHull ℝ (transIso v '' S) := by
  let f : Plane →ᵃ[ℝ] Plane := AffineMap.id ℝ Plane + AffineMap.const ℝ Plane v
  have hf : (f : Plane → Plane) = transIso v := by ext p; simp [f]
  rw [← hf, AffineMap.image_convexHull]

lemma volume_image_add_right (v : Plane) (S : Set Plane) :
    volume ((fun x => x + v) '' S) = volume S := by
  have heq : (fun x => x + v) '' S = (fun x => x + (-v)) ⁻¹' S := by
    ext p
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hp; exact ⟨p + (-v), hp, by abel⟩
  rw [heq, measure_preimage_add_right]

/-- Standard triangle conv{(0,0), (a,0), (b,h)}. -/
def stdTri (a b h : ℝ) : Set Plane :=
  convexHull ℝ ({mkP 0 0, mkP a 0, mkP b h} : Set Plane)

/-- Barycentric coordinates of p relative to (0,0), (a,0), (b,h). -/
noncomputable def lam1 (a b h : ℝ) (p : Plane) : ℝ := (h * p 0 - b * p 1) / (a * h)
noncomputable def lam2 (h : ℝ) (p : Plane) : ℝ := p 1 / h
noncomputable def lam0 (a b h : ℝ) (p : Plane) : ℝ := 1 - lam1 a b h p - lam2 h p

lemma bary_recon {a b h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (p : Plane) :
    lam0 a b h p • mkP 0 0 + lam1 a b h p • mkP a 0 + lam2 h p • mkP b h = p := by
  apply plane_ext <;> simp [lam0, lam1, lam2]
  · field_simp [ha, hh]
    ring
  · field_simp [hh]

lemma mem_stdTri_iff {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) (p : Plane) :
    p ∈ stdTri a b h ↔ 0 ≤ lam0 a b h p ∧ 0 ≤ lam1 a b h p ∧ 0 ≤ lam2 h p := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hh0 : h ≠ 0 := ne_of_gt hh
  constructor
  · intro hp
    have hsub : stdTri a b h ⊆ {q : Plane | 0 ≤ lam0 a b h q ∧ 0 ≤ lam1 a b h q ∧ 0 ≤ lam2 h q} := by
      apply convexHull_min
      · intro q hq
        simp only [mem_insert_iff, mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · simp [lam0, lam1, lam2]
        · have h1 : lam1 a b h (mkP a 0) = 1 := by simp [lam1]; field_simp [ha0, hh0]
          have h2 : lam2 h (mkP a 0) = 0 := by simp [lam2]
          have h0 : lam0 a b h (mkP a 0) = 0 := by simp [lam0, h1, h2]
          exact ⟨by linarith, by linarith, by linarith⟩
        · have h1 : lam1 a b h (mkP b h) = 0 := by simp [lam1]; ring_nf; simp
          have h2 : lam2 h (mkP b h) = 1 := by simp [lam2, div_self hh0]
          have h0 : lam0 a b h (mkP b h) = 0 := by simp [lam0, h1, h2]
          exact ⟨by linarith, by linarith, by linarith⟩
      · intro x hx y hy c d hc hd hcd
        simp only [mem_ofPred_eq] at hx hy ⊢
        have h1 : lam1 a b h (c • x + d • y) = c * lam1 a b h x + d * lam1 a b h y := by
          simp [lam1]; field_simp [ha0, hh0]; ring
        have h2 : lam2 h (c • x + d • y) = c * lam2 h x + d * lam2 h y := by
          simp [lam2]; ring
        have h0 : lam0 a b h (c • x + d • y) = c * lam0 a b h x + d * lam0 a b h y := by
          simp only [lam0, h1, h2]; nlinarith
        exact ⟨by rw [h0]; nlinarith [hx.1, hy.1], by rw [h1]; nlinarith [hx.2.1, hy.2.1],
          by rw [h2]; nlinarith [hx.2.2, hy.2.2]⟩
    exact hsub hp
  · rintro ⟨h0, h1, h2⟩
    have hsum : lam0 a b h p + lam1 a b h p + lam2 h p = 1 := by simp [lam0]; ring
    have hA : mkP 0 0 ∈ stdTri a b h := subset_convexHull ℝ _ (by simp)
    have hB : mkP a 0 ∈ stdTri a b h := subset_convexHull ℝ _ (by simp)
    have hC : mkP b h ∈ stdTri a b h := subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ ({mkP 0 0, mkP a 0, mkP b h} : Set Plane)
    by_cases h12 : lam1 a b h p + lam2 h p = 0
    · have hl1 : lam1 a b h p = 0 := by linarith
      have hl2 : lam2 h p = 0 := by linarith
      have hl0 : lam0 a b h p = 1 := by linarith
      have hpA : p = mkP 0 0 := by
        rw [← bary_recon ha0 hh0 p, hl0, hl1, hl2]; simp
      rw [hpA]; exact hA
    · have hpos : 0 < lam1 a b h p + lam2 h p := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      set t := lam1 a b h p + lam2 h p with ht_def
      have hBC : (lam1 a b h p / t) • mkP a 0 + (lam2 h p / t) • mkP b h ∈ stdTri a b h :=
        hconv hB hC (div_nonneg h1 (le_of_lt hpos)) (div_nonneg h2 (le_of_lt hpos))
          (by rw [← add_div, ← ht_def, div_self (ne_of_gt hpos)])
      have hABC := hconv hA hBC h0 (le_of_lt hpos) (by linarith)
      have heq : lam0 a b h p • mkP 0 0 +
          t • ((lam1 a b h p / t) • mkP a 0 + (lam2 h p / t) • mkP b h) = p := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hpos),
          mul_div_cancel₀ _ (ne_of_gt hpos), ← add_assoc, bary_recon ha0 hh0 p]
      rwa [heq] at hABC

lemma continuous_lam1 (a b h : ℝ) : Continuous (lam1 a b h) := by
  unfold lam1; fun_prop

lemma continuous_lam2 (h : ℝ) : Continuous (lam2 h) := by
  unfold lam2; fun_prop

lemma continuous_lam0 (a b h : ℝ) : Continuous (lam0 a b h) := by
  unfold lam0
  exact (continuous_const.sub (continuous_lam1 a b h)).sub (continuous_lam2 h)

lemma mem_interior_stdTri_iff {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) (p : Plane) :
    p ∈ interior (stdTri a b h) ↔ 0 < lam0 a b h p ∧ 0 < lam1 a b h p ∧ 0 < lam2 h p := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hh0 : h ≠ 0 := ne_of_gt hh
  constructor
  · intro hp
    have hmem := (mem_stdTri_iff ha hh p).mp (interior_subset hp)
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    rcases hp with ⟨ε, hε, hball⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra h0
      have hl0 : lam0 a b h p = 0 := le_antisymm (not_lt.mp h0) hmem.1
      set v := mkP a 0 + mkP b h
      have hv_ne : v ≠ 0 := by
        intro hv
        have := congr_arg (fun q : Plane => q 1) hv
        simp [v] at this; linarith
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      set δ := ε / (2 * ‖v‖)
      have hδ : 0 < δ := by positivity
      set q := p + δ • v
      have hq_ball : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, show q - p = δ • v by simp [q],
          norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
        have h1 : δ * ‖v‖ = ε / 2 := by dsimp [δ]; field_simp [ne_of_gt hv_pos]
        linarith
      have hq_mem := (mem_stdTri_iff ha hh q).mp (hball hq_ball)
      have hq1 : lam1 a b h q = lam1 a b h p + δ := by
        simp only [lam1, q, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
        field_simp [ha0, hh0]; ring
      have hq2 : lam2 h q = lam2 h p + δ := by
        simp only [lam2, q, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_one]
        field_simp [hh0]; ring
      have hq0 : lam0 a b h q = lam0 a b h p - 2 * δ := by
        simp only [lam0, hq1, hq2]; ring
      linarith [hq_mem.1]
    · by_contra h1
      have hl1 : lam1 a b h p = 0 := le_antisymm (not_lt.mp h1) hmem.2.1
      set q := p + mkP (-(ε / 2)) 0
      have hq_ball : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, show q - p = mkP (-(ε / 2)) 0 by simp [q]]
        have hsq : ‖mkP (-(ε / 2)) 0‖ ^ 2 = (ε / 2) ^ 2 := by rw [norm_sq_plane]; simp
        nlinarith [norm_nonneg (mkP (-(ε / 2)) 0)]
      have hq_mem := (mem_stdTri_iff ha hh q).mp (hball hq_ball)
      have hq1 : lam1 a b h q = lam1 a b h p - (ε / 2) / a := by
        simp only [lam1, q, PiLp.add_apply, mkP_zero, mkP_one]
        field_simp [ha0, hh0]; ring
      have hpos : 0 < (ε / 2) / a := by positivity
      linarith [hq_mem.2.1]
    · by_contra h2
      have hl2 : lam2 h p = 0 := le_antisymm (not_lt.mp h2) hmem.2.2
      set q := p + mkP 0 (-(ε / 2))
      have hq_ball : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, show q - p = mkP 0 (-(ε / 2)) by simp [q]]
        have hsq : ‖mkP 0 (-(ε / 2))‖ ^ 2 = (ε / 2) ^ 2 := by rw [norm_sq_plane]; simp
        nlinarith [norm_nonneg (mkP 0 (-(ε / 2)))]
      have hq_mem := (mem_stdTri_iff ha hh q).mp (hball hq_ball)
      have hq2 : lam2 h q = lam2 h p - (ε / 2) / h := by
        simp only [lam2, q, PiLp.add_apply, mkP_one]
        field_simp [hh0]; ring
      have hpos : 0 < (ε / 2) / h := by positivity
      linarith [hq_mem.2.2]
  · rintro ⟨h0, h1, h2⟩
    have hopen : IsOpen {q : Plane | 0 < lam0 a b h q ∧ 0 < lam1 a b h q ∧ 0 < lam2 h q} :=
      (isOpen_lt continuous_const (continuous_lam0 a b h)).inter
        ((isOpen_lt continuous_const (continuous_lam1 a b h)).inter
          (isOpen_lt continuous_const (continuous_lam2 h)))
    have hsub : {q : Plane | 0 < lam0 a b h q ∧ 0 < lam1 a b h q ∧ 0 < lam2 h q} ⊆ stdTri a b h := by
      intro q hq
      exact (mem_stdTri_iff ha hh q).mpr ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩
    exact interior_maximal hsub hopen ⟨h0, h1, h2⟩

/-- A line {p | α * p 0 + β * p 1 = γ} with (α, β) ≠ (0, 0) has volume 0. -/
lemma volume_line_eq_zero {α β γ : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    volume {p : Plane | α * p 0 + β * p 1 = γ} = 0 := by
  let f : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun p => α * p 0 + β * p 1
      map_add' := fun p q => by simp; ring
      map_smul' := fun c p => by simp; ring }
  have hker_ne : LinearMap.ker f ≠ ⊤ := by
    intro htop
    rcases h with hα | hβ
    · have h0 : f (mkP 1 0) = 0 := by
        have : mkP 1 0 ∈ LinearMap.ker f := by rw [htop]; trivial
        exact this
      simp [f] at h0; exact hα h0
    · have h0 : f (mkP 0 1) = 0 := by
        have : mkP 0 1 ∈ LinearMap.ker f := by rw [htop]; trivial
        exact this
      simp [f] at h0; exact hβ h0
  have hvol_ker : volume (LinearMap.ker f : Set Plane) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker f) hker_ne
  by_cases hne : ({p : Plane | α * p 0 + β * p 1 = γ} : Set Plane).Nonempty
  · rcases hne with ⟨p₀, hp₀⟩
    have heq : {p : Plane | α * p 0 + β * p 1 = γ} =
        (fun x => x + p₀) '' (LinearMap.ker f : Set Plane) := by
      ext p
      simp only [mem_ofPred_eq, mem_image, SetLike.mem_coe, LinearMap.mem_ker, f,
        LinearMap.coe_mk, AddHom.coe_mk] at hp₀ ⊢
      constructor
      · intro hp
        refine ⟨p - p₀, ?_, sub_add_cancel p p₀⟩
        simp; linarith
      · rintro ⟨x, hx, rfl⟩
        simp; linarith
    rw [heq, volume_image_add_right, hvol_ker]
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]

lemma volume_interior_stdTri {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    volume (interior (stdTri a b h)) = volume (stdTri a b h) := by
  have hha : a * h ≠ 0 := mul_ne_zero (ne_of_gt ha) (ne_of_gt hh)
  have hdiff : stdTri a b h \ interior (stdTri a b h) ⊆
      {p : Plane | h * p 0 + (a - b) * p 1 = a * h} ∪
      {p : Plane | h * p 0 + (-b) * p 1 = 0} ∪
      {p : Plane | 0 * p 0 + 1 * p 1 = 0} := by
    intro p ⟨hmem, hnot⟩
    rw [mem_stdTri_iff ha hh] at hmem
    rw [mem_interior_stdTri_iff ha hh] at hnot
    push Not at hnot
    by_cases h0 : 0 < lam0 a b h p
    · by_cases h1 : 0 < lam1 a b h p
      · have h2 : lam2 h p = 0 := le_antisymm (hnot h0 h1) hmem.2.2
        right
        simp only [mem_ofPred_eq, zero_mul, one_mul, zero_add]
        exact (div_eq_zero_iff.mp h2).resolve_right (ne_of_gt hh)
      · have hl1 : lam1 a b h p = 0 := le_antisymm (not_lt.mp h1) hmem.2.1
        left; right
        simp only [mem_ofPred_eq]
        have := (div_eq_zero_iff.mp hl1).resolve_right hha
        linarith
    · have hl0 : lam0 a b h p = 0 := le_antisymm (not_lt.mp h0) hmem.1
      left; left
      simp only [mem_ofPred_eq]
      simp only [lam0, lam1, lam2] at hl0
      have hh0 : h ≠ 0 := ne_of_gt hh
      have ha0 : a ≠ 0 := ne_of_gt ha
      field_simp [ha0, hh0] at hl0
      linarith
  have hvol_diff : volume (stdTri a b h \ interior (stdTri a b h)) = 0 := by
    refine measure_mono_null hdiff ?_
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · exact volume_line_eq_zero (Or.inl (ne_of_gt hh))
    · exact volume_line_eq_zero (Or.inl (ne_of_gt hh))
    · exact volume_line_eq_zero (Or.inr one_ne_zero)
  have hle1 : volume (interior (stdTri a b h)) ≤ volume (stdTri a b h) :=
    measure_mono interior_subset
  have hle2 : volume (stdTri a b h) ≤ volume (interior (stdTri a b h)) := by
    calc volume (stdTri a b h)
        ≤ volume (interior (stdTri a b h) ∪ (stdTri a b h \ interior (stdTri a b h))) :=
          measure_mono (fun x hx => by by_cases h : x ∈ interior (stdTri a b h) <;> simp [h, hx])
      _ ≤ volume (interior (stdTri a b h)) + volume (stdTri a b h \ interior (stdTri a b h)) :=
          measure_union_le _ _
      _ = volume (interior (stdTri a b h)) := by rw [hvol_diff, add_zero]
  exact le_antisymm hle1 hle2

lemma volume_unitSquare_Ico :
    volume ({p : Plane | 0 ≤ p 0 ∧ p 0 < 1 ∧ 0 ≤ p 1 ∧ p 1 < 1} : Set Plane) = 1 := by
  have heq : ({p : Plane | 0 ≤ p 0 ∧ p 0 < 1 ∧ 0 ≤ p 1 ∧ p 1 < 1} : Set Plane) =
      WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, Set.mem_Ico, true_implies]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ i
      fin_cases i <;> exact ⟨by assumption, by assumption⟩
    · intro hp
      exact ⟨(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2⟩
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet]
  change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) _ = 1
  rw [Measure.pi_pi]
  simp

lemma volume_unitSquare_Icc :
    volume ({p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} : Set Plane) = 1 := by
  have heq : ({p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} : Set Plane) =
      WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, Set.mem_Icc, true_implies]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ i
      fin_cases i <;> exact ⟨by assumption, by assumption⟩
    · intro hp
      exact ⟨(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2⟩
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).nullMeasurableSet]
  change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) _ = 1
  rw [Measure.pi_pi]
  simp

lemma volume_stdTri_unit : volume (stdTri 1 0 1) = (1 : ℝ≥0∞) / 2 := by
  let S := stdTri 1 0 1
  let f : Plane → Plane := fun p => linMap2 (-1) 0 0 (-1) p + mkP 1 1
  let S' := f '' S
  have hS_meas : MeasurableSet S := by
    have heq : S = {p : Plane | 0 ≤ lam0 1 0 1 p ∧ 0 ≤ lam1 1 0 1 p ∧ 0 ≤ lam2 1 p} := by
      ext p; exact mem_stdTri_iff zero_lt_one zero_lt_one p
    rw [heq]
    exact (isClosed_le continuous_const (continuous_lam0 1 0 1)).measurableSet.inter
      ((isClosed_le continuous_const (continuous_lam1 1 0 1)).measurableSet.inter
        (isClosed_le continuous_const (continuous_lam2 1)).measurableSet)
  have hf_vol : volume S' = volume S := by
    have h1 : S' = (fun x => x + mkP 1 1) '' (linMap2 (-1) 0 0 (-1) '' S) := by
      ext p; simp [S', f, image_image]
    rw [h1, volume_image_add_right, Measure.addHaar_image_linearMap, det_linMap2]
    norm_num
  have hunion : S ∪ S' = {p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by
    ext p
    simp only [mem_union, mem_ofPred_eq, S, S', mem_stdTri_iff zero_lt_one zero_lt_one,
      lam0, lam1, lam2, zero_mul, sub_zero, mul_one, one_mul, div_one, mem_image, f]
    constructor
    · rintro (⟨h0, h1, h2⟩ | ⟨q, ⟨h0, h1, h2⟩, rfl⟩)
      · exact ⟨h1, by linarith, h2, by linarith⟩
      · simp only [linMap2_apply, PiLp.add_apply, mkP_zero, mkP_one]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      by_cases hsum : p 0 + p 1 ≤ 1
      · left; exact ⟨by linarith, h0, h2⟩
      · right
        refine ⟨mkP (1 - p 0) (1 - p 1), ?_, ?_⟩
        · simp; exact ⟨by linarith, by linarith, by linarith⟩
        · apply plane_ext <;> simp
  have hinter : S ∩ S' ⊆ {p : Plane | 1 * p 0 + 1 * p 1 = 1} := by
    rintro p ⟨hp1, ⟨q, hq, rfl⟩⟩
    rw [mem_stdTri_iff zero_lt_one zero_lt_one] at hp1 hq
    simp only [lam0, lam1, lam2, zero_mul, sub_zero, mul_one, one_mul, div_one, f,
      linMap2_apply, PiLp.add_apply, mkP_zero, mkP_one] at hp1 hq
    simp only [mem_ofPred_eq, one_mul, f, linMap2_apply, PiLp.add_apply, mkP_zero, mkP_one]
    linarith
  have hinter_zero : volume (S ∩ S') = 0 :=
    measure_mono_null hinter (volume_line_eq_zero (Or.inl one_ne_zero))
  have hadd : volume (S ∪ S') + volume (S ∩ S') = volume S + volume S' :=
    measure_union_add_inter' hS_meas S'
  rw [hunion, volume_unitSquare_Icc, hinter_zero, add_zero, hf_vol] at hadd
  have h2 : 2 * volume S = 1 := by rw [two_mul]; exact hadd.symm
  have hfin : volume S ≠ ⊤ := by
    intro htop; rw [htop] at h2; simp at h2
  calc volume S = (2 * volume S) / 2 := by
        rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    _ = 1 / 2 := by rw [h2]

lemma volume_stdTri {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    volume (stdTri a b h) = ENNReal.ofReal (a * h / 2) := by
  have himg : linMap2 a b 0 h '' stdTri 1 0 1 = stdTri a b h := by
    change (linMap2 a b 0 h).toAffineMap '' convexHull ℝ _ = convexHull ℝ _
    rw [AffineMap.image_convexHull]
    congr 1
    ext p
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · left; apply plane_ext <;> simp
      · right; left; apply plane_ext <;> simp
      · right; right; apply plane_ext <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨mkP 0 0, Or.inl rfl, by apply plane_ext <;> simp⟩
      · exact ⟨mkP 1 0, Or.inr (Or.inl rfl), by apply plane_ext <;> simp⟩
      · exact ⟨mkP 0 1, Or.inr (Or.inr rfl), by apply plane_ext <;> simp⟩
  rw [← himg, Measure.addHaar_image_linearMap, det_linMap2, volume_stdTri_unit]
  have hpos : 0 < a * h := mul_pos ha hh
  rw [show a * h - b * 0 = a * h by ring, abs_of_pos hpos,
    show ENNReal.ofReal (a * h) * (1 / 2) = ENNReal.ofReal (a * h) * ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp,
    ← ENNReal.ofReal_mul (le_of_lt hpos), mul_one_div]

lemma exists_isometry_std_triangle {T : Set Plane} (hT : OMA.S_mo_421333.IsUnitAreaTriangle T) :
    ∃ (e : Plane ≃ᵢ Plane) (a b h : ℝ), 0 < a ∧ 0 < h ∧ a * h = 2 ∧ e '' T = stdTri a b h := by
  rcases hT with ⟨⟨v, rfl⟩, hvol⟩
  have hdet_ne : det2 (v 1 - v 0) (v 2 - v 0) ≠ 0 := by
    intro hdet
    let d1 := v 1 - v 0
    let d2 := v 2 - v 0
    have hsub : convexHull ℝ (range v) ⊆
        (fun x => x + v 0) '' (Submodule.span ℝ ({d1, d2} : Set Plane) : Set Plane) := by
      apply convexHull_min
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨0, Submodule.zero_mem _, by simp⟩
        · exact ⟨d1, Submodule.subset_span (by simp [d1]), by simp [d1]⟩
        · exact ⟨d2, Submodule.subset_span (by simp [d2]), by simp [d2]⟩
      · have htr : (fun x : Plane => x + v 0) = (fun x : Plane => v 0 + x) := funext fun x => add_comm x (v 0)
        rw [htr]
        exact (Submodule.span ℝ ({d1, d2} : Set Plane)).convex.translate (v 0)
    -- Show span {d1, d2} ≠ ⊤ using det2 d1 d2 = 0
    have hne_top : Submodule.span ℝ ({d1, d2} : Set Plane) ≠ ⊤ := by
      by_cases h1 : d1 = 0
      · intro htop
        by_cases h2 : d2 = 0
        · have hbot : Submodule.span ℝ ({d1, d2} : Set Plane) = ⊥ := by
            rw [h1, h2, pair_eq_singleton, Submodule.span_singleton_eq_bot]
          have hmem : mkP 1 0 ∈ (⊥ : Submodule ℝ Plane) := by rw [← hbot, htop]; trivial
          rw [Submodule.mem_bot] at hmem
          have := congr_arg (fun q : Plane => q 0) hmem
          simp at this
        · let f : Plane →ₗ[ℝ] ℝ :=
            { toFun := fun x => d2 0 * x 1 - d2 1 * x 0
              map_add' := fun x y => by simp; ring
              map_smul' := fun c x => by simp; ring }
          have hker : Submodule.span ℝ ({d1, d2} : Set Plane) ≤ LinearMap.ker f := by
            rw [Submodule.span_le]
            intro x hx
            simp only [mem_insert_iff, mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · simp [f, h1]
            · simp [f]; ring
          have hf0 : ∀ x, f x = 0 := fun x => hker (by rw [htop]; trivial)
          have h0 : d2 0 = 0 := by have := hf0 (mkP 0 1); simp [f] at this; exact this
          have h1' : d2 1 = 0 := by have := hf0 (mkP 1 0); simp [f] at this; exact this
          exact h2 (plane_ext h0 h1')
      · -- d1 ≠ 0: linear functional f(x) = det2 d1 x vanishes on d1 and d2, not identically 0
        intro htop
        let f : Plane →ₗ[ℝ] ℝ :=
          { toFun := fun x => d1 0 * x 1 - d1 1 * x 0
            map_add' := fun x y => by simp; ring
            map_smul' := fun c x => by simp; ring }
        have hker : Submodule.span ℝ ({d1, d2} : Set Plane) ≤ LinearMap.ker f := by
          rw [Submodule.span_le]
          intro x hx
          simp only [mem_insert_iff, mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · simp [f]; ring
          · simp [f]; exact hdet
        have hf0 : ∀ x, f x = 0 := by
          intro x
          have : x ∈ LinearMap.ker f := hker (by rw [htop]; trivial)
          exact this
        have h0 : d1 0 = 0 := by
          have := hf0 (mkP 0 1); simp [f] at this; exact this
        have h1' : d1 1 = 0 := by
          have := hf0 (mkP 1 0); simp [f] at this; exact this
        exact h1 (plane_ext h0 h1')
    have hvol0 : volume (convexHull ℝ (range v)) = 0 := by
      refine measure_mono_null hsub ?_
      rw [volume_image_add_right]
      exact Measure.addHaar_submodule volume _ hne_top
    rw [hvol0] at hvol
    exact zero_ne_one hvol
  -- Now v 1 - v 0 ≠ 0
  have hd1_ne : v 1 - v 0 ≠ 0 := by
    intro h0; simp [det2, h0] at hdet_ne
  set a := ‖v 1 - v 0‖
  have ha : 0 < a := norm_pos_iff.mpr hd1_ne
  have ha0 : a ≠ 0 := ne_of_gt ha
  set c := (v 1 - v 0) 0 / a
  set s := (v 1 - v 0) 1 / a
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hnsq : a ^ 2 = ((v 1 - v 0) 0) ^ 2 + ((v 1 - v 0) 1) ^ 2 := norm_sq_plane (v 1 - v 0)
    simp only [PiLp.sub_apply] at hnsq
    dsimp [c, s]
    field_simp [ha0]
    linarith
  let e1 : Plane ≃ᵢ Plane := (transIso (-v 0)).trans (orthoIso c s hcs)
  have he1_v0 : e1 (v 0) = mkP 0 0 := by
    apply plane_ext <;> simp [e1]
  have he1_v1 : e1 (v 1) = mkP a 0 := by
    have hnsq : a ^ 2 = ((v 1 - v 0) 0) ^ 2 + ((v 1 - v 0) 1) ^ 2 := norm_sq_plane (v 1 - v 0)
    simp only [PiLp.sub_apply] at hnsq
    simp only [e1, IsometryEquiv.trans_apply, transIso_apply, orthoIso_apply, linMap2_apply]
    apply plane_ext <;> simp only [mkP_zero, mkP_one, PiLp.add_apply, PiLp.neg_apply]
    · dsimp [c, s]
      field_simp [ha0]
      nlinarith
    · dsimp [c, s]
      ring
  set b := (e1 (v 2)) 0
  set h' := (e1 (v 2)) 1
  have hh'_ne : h' ≠ 0 := by
    dsimp only [h', e1]
    simp only [IsometryEquiv.trans_apply, transIso_apply, orthoIso_apply,
      linMap2_apply, mkP_one]
    have h0 : (v 2 + -v 0) 0 = (v 2 - v 0) 0 := by rw [← sub_eq_add_neg]
    have h1 : (v 2 + -v 0) 1 = (v 2 - v 0) 1 := by rw [← sub_eq_add_neg]
    rw [h0, h1]
    dsimp [c, s]
    have heq : -(((v 1).ofLp 1 - (v 0).ofLp 1) / a) * ((v 2).ofLp 0 - (v 0).ofLp 0) +
        ((v 1).ofLp 0 - (v 0).ofLp 0) / a * ((v 2).ofLp 1 - (v 0).ofLp 1) =
        det2 (v 1 - v 0) (v 2 - v 0) / a := by
      simp [det2]; ring
    rw [heq]
    exact div_ne_zero hdet_ne ha0
  have he1_img : e1 '' convexHull ℝ (range v) = stdTri a b h' := by
    have h1 : e1 '' convexHull ℝ (range v) =
        orthoIso c s hcs '' (transIso (-v 0) '' convexHull ℝ (range v)) := by
      rw [show (e1 : Plane → Plane) = orthoIso c s hcs ∘ transIso (-v 0) from rfl, image_comp]
    rw [h1, transIso_image_convexHull, orthoIso_image_convexHull, ← image_comp]
    change convexHull ℝ (e1 '' range v) = stdTri a b h'
    unfold stdTri
    congr 1
    ext p
    simp only [mem_image, mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · left; exact he1_v0
      · right; left; exact he1_v1
      · right; right; apply plane_ext <;> rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨v 0, ⟨0, rfl⟩, he1_v0⟩
      · exact ⟨v 1, ⟨1, rfl⟩, he1_v1⟩
      · exact ⟨v 2, ⟨2, rfl⟩, by apply plane_ext <;> rfl⟩
  have he1_vol : volume (e1 '' convexHull ℝ (range v)) = 1 := by
    have h1 : e1 '' convexHull ℝ (range v) =
        orthoIso c s hcs '' ((fun x => x + (-v 0)) '' convexHull ℝ (range v)) := by
      rw [show (e1 : Plane → Plane) = orthoIso c s hcs ∘ (fun x => x + (-v 0)) from rfl, image_comp]
    rw [h1, volume_orthoIso_image, volume_image_add_right, hvol]
  rcases lt_or_gt_of_ne hh'_ne with hh'_neg | hh'_pos
  · let e := e1.trans reflYIso
    refine ⟨e, a, b, -h', ha, by linarith, ?_, ?_⟩
    · have himg : e '' convexHull ℝ (range v) = stdTri a b (-h') := by
        have h1 : e '' convexHull ℝ (range v) = reflYIso '' (e1 '' convexHull ℝ (range v)) := by
          rw [show (e : Plane → Plane) = reflYIso ∘ e1 from rfl, image_comp]
        rw [h1, he1_img, stdTri, reflYIso_image_convexHull]
        unfold stdTri
        congr 1
        ext p
        simp only [mem_image, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl | rfl | rfl, rfl⟩
          · left; apply plane_ext <;> simp [reflYIso]
          · right; left; apply plane_ext <;> simp [reflYIso]
          · right; right; apply plane_ext <;> simp [reflYIso]
        · rintro (rfl | rfl | rfl)
          · exact ⟨mkP 0 0, Or.inl rfl, by apply plane_ext <;> simp [reflYIso]⟩
          · exact ⟨mkP a 0, Or.inr (Or.inl rfl), by apply plane_ext <;> simp [reflYIso]⟩
          · exact ⟨mkP b h', Or.inr (Or.inr rfl), by apply plane_ext <;> simp [reflYIso]⟩
      have hvol_std : volume (stdTri a b (-h')) = 1 := by
        rw [← himg]
        have h1 : e '' convexHull ℝ (range v) = reflYIso '' (e1 '' convexHull ℝ (range v)) := by
          rw [show (e : Plane → Plane) = reflYIso ∘ e1 from rfl, image_comp]
        rw [h1, volume_reflYIso_image, he1_vol]
      rw [volume_stdTri ha (by linarith)] at hvol_std
      have hh'pos : 0 < -h' := by linarith
      have hpos : 0 ≤ a * (-h') / 2 := by positivity
      have := congr_arg ENNReal.toReal hvol_std
      rw [ENNReal.toReal_ofReal hpos, ENNReal.toReal_one] at this
      linarith
    · have h1 : e '' convexHull ℝ (range v) = reflYIso '' (e1 '' convexHull ℝ (range v)) := by
        rw [show (e : Plane → Plane) = reflYIso ∘ e1 from rfl, image_comp]
      rw [h1, he1_img, stdTri, reflYIso_image_convexHull]
      unfold stdTri
      congr 1
      ext p
      simp only [mem_image, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨q, rfl | rfl | rfl, rfl⟩
        · left; apply plane_ext <;> simp [reflYIso]
        · right; left; apply plane_ext <;> simp [reflYIso]
        · right; right; apply plane_ext <;> simp [reflYIso]
      · rintro (rfl | rfl | rfl)
        · exact ⟨mkP 0 0, Or.inl rfl, by apply plane_ext <;> simp [reflYIso]⟩
        · exact ⟨mkP a 0, Or.inr (Or.inl rfl), by apply plane_ext <;> simp [reflYIso]⟩
        · exact ⟨mkP b h', Or.inr (Or.inr rfl), by apply plane_ext <;> simp [reflYIso]⟩
  · refine ⟨e1, a, b, h', ha, hh'_pos, ?_, he1_img⟩
    have hvol_std : volume (stdTri a b h') = 1 := by rw [← he1_img, he1_vol]
    rw [volume_stdTri ha hh'_pos] at hvol_std
    have hpos : 0 ≤ a * h' / 2 := by positivity
    have := congr_arg ENNReal.toReal hvol_std
    rw [ENNReal.toReal_ofReal hpos, ENNReal.toReal_one] at this
    linarith

/-! ## Module 2: Periodic 2-orientation construction and separation -/

/-- Linear part of barycentric coordinates. -/
noncomputable def dlam1 (a b h : ℝ) (v : Plane) : ℝ := (h * v 0 - b * v 1) / (a * h)
noncomputable def dlam2 (h : ℝ) (v : Plane) : ℝ := v 1 / h
noncomputable def dlam0 (a b h : ℝ) (v : Plane) : ℝ := -dlam1 a b h v - dlam2 h v

lemma lam1_add (a b h : ℝ) (p v : Plane) : lam1 a b h (p + v) = lam1 a b h p + dlam1 a b h v := by
  simp only [lam1, dlam1, PiLp.add_apply]; ring

lemma lam2_add (h : ℝ) (p v : Plane) : lam2 h (p + v) = lam2 h p + dlam2 h v := by
  simp only [lam2, dlam2, PiLp.add_apply]; ring

lemma lam0_add (a b h : ℝ) (p v : Plane) : lam0 a b h (p + v) = lam0 a b h p + dlam0 a b h v := by
  simp only [lam0, dlam0, lam1_add, lam2_add]; ring

lemma lam1_sub (a b h : ℝ) (p v : Plane) : lam1 a b h (p - v) = lam1 a b h p - dlam1 a b h v := by
  simp only [lam1, dlam1, PiLp.sub_apply]; ring

lemma lam2_sub (h : ℝ) (p v : Plane) : lam2 h (p - v) = lam2 h p - dlam2 h v := by
  simp only [lam2, dlam2, PiLp.sub_apply]; ring

lemma lam0_sub (a b h : ℝ) (p v : Plane) : lam0 a b h (p - v) = lam0 a b h p - dlam0 a b h v := by
  simp only [lam0, dlam0, lam1_sub, lam2_sub]; ring

lemma dlam1_smul (a b h r : ℝ) (v : Plane) : dlam1 a b h (r • v) = r * dlam1 a b h v := by
  simp only [dlam1, PiLp.smul_apply, smul_eq_mul]; ring

lemma dlam2_smul (h r : ℝ) (v : Plane) : dlam2 h (r • v) = r * dlam2 h v := by
  simp only [dlam2, PiLp.smul_apply, smul_eq_mul]; ring

lemma dlam0_smul (a b h r : ℝ) (v : Plane) : dlam0 a b h (r • v) = r * dlam0 a b h v := by
  simp only [dlam0, dlam1_smul, dlam2_smul]; ring

lemma lam1_affine (a b h : ℝ) (x y : Plane) (c d : ℝ) (_ : c + d = 1) :
    lam1 a b h (c • x + d • y) = c * lam1 a b h x + d * lam1 a b h y := by
  simp only [lam1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma lam2_affine (h : ℝ) (x y : Plane) (c d : ℝ) (_ : c + d = 1) :
    lam2 h (c • x + d • y) = c * lam2 h x + d * lam2 h y := by
  simp only [lam2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma lam0_affine (a b h : ℝ) (x y : Plane) (c d : ℝ) (hcd : c + d = 1) :
    lam0 a b h (c • x + d • y) = c * lam0 a b h x + d * lam0 a b h y := by
  simp only [lam0, lam1_affine a b h x y c d hcd, lam2_affine h x y c d hcd]
  nlinarith

lemma convexHull_lt_of_vertices {f : Plane → ℝ}
    (hf : ∀ x y c d, c + d = 1 → f (c • x + d • y) = c * f x + d * f y)
    {u v w : Plane} {M : ℝ} (hu : f u < M) (hv : f v < M) (hw : f w < M) :
    ∀ p ∈ convexHull ℝ ({u, v, w} : Set Plane), f p < M := by
  have hsub : convexHull ℝ ({u, v, w} : Set Plane) ⊆ {p | f p < M} := by
    apply convexHull_min
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · intro x hx y hy c d hc hd hcd
      simp only [mem_ofPred_eq] at hx hy ⊢
      rw [hf x y c d hcd]
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hd1 : d = 1 := by linarith
        rw [hd1]; linarith
      · have h1 : c * f x < c * M := mul_lt_mul_of_pos_left hx hc_pos
        have h2 : d * f y ≤ d * M := mul_le_mul_of_nonneg_left (le_of_lt hy) hd
        have h3 : c * M + d * M = M := by rw [← add_mul, hcd, one_mul]
        linarith
  exact hsub

lemma convexHull_gt_of_vertices {f : Plane → ℝ}
    (hf : ∀ x y c d, c + d = 1 → f (c • x + d • y) = c * f x + d * f y)
    {u v w : Plane} {M : ℝ} (hu : M < f u) (hv : M < f v) (hw : M < f w) :
    ∀ p ∈ convexHull ℝ ({u, v, w} : Set Plane), M < f p := by
  have hsub : convexHull ℝ ({u, v, w} : Set Plane) ⊆ {p | M < f p} := by
    apply convexHull_min
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · intro x hx y hy c d hc hd hcd
      simp only [mem_ofPred_eq] at hx hy ⊢
      rw [hf x y c d hcd]
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hd1 : d = 1 := by linarith
        rw [hd1]; linarith
      · have h1 : c * M < c * f x := mul_lt_mul_of_pos_left hx hc_pos
        have h2 : d * M ≤ d * f y := mul_le_mul_of_nonneg_left (le_of_lt hy) hd
        have h3 : c * M + d * M = M := by rw [← add_mul, hcd, one_mul]
        linarith
  exact hsub

lemma convexHull_le_zero_and_eq_zero_of_vertices {f : Plane → ℝ}
    (hf : ∀ x y c d, c + d = 1 → f (c • x + d • y) = c * f x + d * f y)
    {u v w : Plane} (hu : f u = 0) (hv : f v < 0) (hw : f w < 0) :
    ∀ p ∈ convexHull ℝ ({u, v, w} : Set Plane), f p ≤ 0 ∧ (f p = 0 → p = u) := by
  have hsub : convexHull ℝ ({u, v, w} : Set Plane) ⊆ {p | f p ≤ 0 ∧ (f p = 0 → p = u)} := by
    apply convexHull_min
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨le_of_eq hu, fun _ => rfl⟩
      · exact ⟨le_of_lt hv, fun h => absurd h (ne_of_lt hv)⟩
      · exact ⟨le_of_lt hw, fun h => absurd h (ne_of_lt hw)⟩
    · intro x hx y hy c d hc hd hcd
      simp only [mem_ofPred_eq] at hx hy ⊢
      have hfx : c * f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hx.1
      have hfy : d * f y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hy.1
      rw [hf x y c d hcd]
      refine ⟨by linarith, fun hzero => ?_⟩
      have hcx0 : c * f x = 0 := by linarith
      have hdy0 : d * f y = 0 := by linarith
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hd1 : d = 1 := by linarith
        rw [hd1, one_mul] at hdy0
        rw [hd1, zero_smul, one_smul, zero_add]
        exact hy.2 hdy0
      · rcases eq_or_lt_of_le hd with rfl | hd_pos
        · have hc1 : c = 1 := by linarith
          rw [hc1, one_mul] at hcx0
          rw [hc1, zero_smul, one_smul, add_zero]
          exact hx.2 hcx0
        · have hfx0 : f x = 0 := (mul_eq_zero.mp hcx0).resolve_left (ne_of_gt hc_pos)
          have hfy0 : f y = 0 := (mul_eq_zero.mp hdy0).resolve_left (ne_of_gt hd_pos)
          rw [hx.2 hfx0, hy.2 hfy0, ← add_smul, hcd, one_smul]
  exact hsub

/-- Clockwise rotation by 2*θ: (x, y) ↦ (cos(2θ)x + sin(2θ)y, -sin(2θ)x + cos(2θ)y). -/
noncomputable def rotIso (θ : ℝ) : Plane ≃ᵢ Plane :=
  orthoIso (Real.cos (2 * θ)) (Real.sin (2 * θ)) (Real.cos_sq_add_sin_sq (2 * θ))

/-- Negation isometry p ↦ -p. -/
noncomputable def negIso : Plane ≃ᵢ Plane :=
  orthoIso (-1) 0 (by norm_num)

@[simp] lemma negIso_apply (p : Plane) : negIso p = -p := by
  apply plane_ext <;> simp [negIso]

/-- Rotated-and-negated isometry e2Iso θ p = -(rotIso θ p). -/
noncomputable def e2Iso (θ : ℝ) : Plane ≃ᵢ Plane :=
  (rotIso θ).trans negIso

@[simp] lemma e2Iso_apply (θ : ℝ) (p : Plane) :
    e2Iso θ p = mkP (-(Real.cos (2 * θ) * p 0 + Real.sin (2 * θ) * p 1))
                    (-(-Real.sin (2 * θ) * p 0 + Real.cos (2 * θ) * p 1)) := by
  apply plane_ext <;> simp [e2Iso, rotIso]

lemma e2Iso_zero (p : Plane) : e2Iso 0 p = -p := by
  apply plane_ext <;> simp

lemma e2Iso_linear_add (θ : ℝ) (p q : Plane) : e2Iso θ (p + q) = e2Iso θ p + e2Iso θ q := by
  apply plane_ext <;> simp <;> ring

lemma e2Iso_linear_sub (θ : ℝ) (p q : Plane) : e2Iso θ (p - q) = e2Iso θ p - e2Iso θ q := by
  apply plane_ext <;> simp <;> ring

lemma e2Iso_image_convexHull (θ : ℝ) (S : Set Plane) :
    e2Iso θ '' convexHull ℝ S = convexHull ℝ (e2Iso θ '' S) := by
  have h1 : e2Iso θ '' convexHull ℝ S = negIso '' (rotIso θ '' convexHull ℝ S) := by
    rw [show (e2Iso θ : Plane → Plane) = negIso ∘ rotIso θ from rfl, image_comp]
  rw [h1, rotIso, orthoIso_image_convexHull, negIso, orthoIso_image_convexHull, ← image_comp]
  rfl

lemma continuous_e2Iso_apply (p : Plane) : Continuous (fun θ : ℝ => e2Iso θ p) := by
  have h0 : Continuous (fun θ : ℝ => -(Real.cos (2 * θ) * p 0 + Real.sin (2 * θ) * p 1)) := by fun_prop
  have h1 : Continuous (fun θ : ℝ => -(-Real.sin (2 * θ) * p 0 + Real.cos (2 * θ) * p 1)) := by fun_prop
  have hpi : Continuous (fun θ : ℝ => (![-(Real.cos (2 * θ) * p 0 + Real.sin (2 * θ) * p 1),
      -(-Real.sin (2 * θ) * p 0 + Real.cos (2 * θ) * p 1)] : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hlp : Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
  have heq : (fun θ : ℝ => e2Iso θ p) = (fun θ => WithLp.toLp 2
      ![-(Real.cos (2 * θ) * p 0 + Real.sin (2 * θ) * p 1),
        -(-Real.sin (2 * θ) * p 0 + Real.cos (2 * θ) * p 1)]) := by
    funext θ; exact e2Iso_apply θ p
  rw [heq]
  exact hlp.comp hpi

lemma volume_e2Iso_image (θ : ℝ) (S : Set Plane) : volume (e2Iso θ '' S) = volume S := by
  have h1 : e2Iso θ '' S = negIso '' (rotIso θ '' S) := by
    rw [show (e2Iso θ : Plane → Plane) = negIso ∘ rotIso θ from rfl, image_comp]
  rw [h1, negIso, volume_orthoIso_image, rotIso, volume_orthoIso_image]

/-- Translation vectors t0, t1, t2 and lattice basis vectors L1, L2 for the periodic packing. -/
noncomputable def vA : Plane := mkP 0 0
noncomputable def vB (a : ℝ) : Plane := mkP a 0
noncomputable def vC (b h : ℝ) : Plane := mkP b h

noncomputable def t0Vec (a s θ : ℝ) : Plane := s • vB a - e2Iso θ (vB a)
noncomputable def t1Vec (a b h s θ : ℝ) : Plane := (1 - s) • vB a + s • vC b h - e2Iso θ (vC b h)
noncomputable def t2Vec (b h s : ℝ) : Plane := (1 - s) • vC b h

noncomputable def L1Vec (a b h s θ : ℝ) : Plane := t1Vec a b h s θ - t0Vec a s θ
noncomputable def L2Vec (a b h s θ : ℝ) : Plane := t2Vec b h s - t0Vec a s θ

lemma continuous_t0Vec (a s : ℝ) : Continuous (fun θ => t0Vec a s θ) :=
  continuous_const.sub (continuous_e2Iso_apply (vB a))

lemma continuous_t1Vec (a b h s : ℝ) : Continuous (fun θ => t1Vec a b h s θ) :=
  continuous_const.sub (continuous_e2Iso_apply (vC b h))

lemma continuous_L1Vec (a b h s : ℝ) : Continuous (fun θ => L1Vec a b h s θ) :=
  (continuous_t1Vec a b h s).sub (continuous_t0Vec a s)

lemma continuous_L2Vec (a b h s : ℝ) : Continuous (fun θ => L2Vec a b h s θ) :=
  continuous_const.sub (continuous_t0Vec a s)

lemma t0Vec_zero (a s : ℝ) : t0Vec a s 0 = (1 + s) • vB a := by
  apply plane_ext; · (simp [t0Vec, vB]; ring)
  · simp [t0Vec, vB]

lemma t1Vec_zero (a b h s : ℝ) : t1Vec a b h s 0 = (1 - s) • vB a + (1 + s) • vC b h := by
  apply plane_ext
  · simp [t1Vec, vB, vC]; ring
  · simp [t1Vec, vB, vC]; ring

lemma L1Vec_zero (a b h s : ℝ) : L1Vec a b h s 0 = (-2 * s) • vB a + (1 + s) • vC b h := by
  apply plane_ext
  · simp [L1Vec, t1Vec, t0Vec, vB, vC]; ring
  · simp [L1Vec, t1Vec, t0Vec, vB, vC]; ring

lemma L2Vec_zero (a b h s : ℝ) : L2Vec a b h s 0 = (-(1 + s)) • vB a + (1 - s) • vC b h := by
  apply plane_ext
  · simp [L2Vec, t2Vec, t0Vec, vB, vC]; ring
  · simp [L2Vec, t2Vec, t0Vec, vB, vC]

lemma det2_L1_L2_zero (a b h s : ℝ) :
    det2 (L1Vec a b h s 0) (L2Vec a b h s 0) = a * h * (1 + 3 * s ^ 2) := by
  simp only [det2, L1Vec_zero, L2Vec_zero, vB, vC, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, mkP_zero, mkP_one]
  ring

/-- Lattice coordinates relative to basis (L1, L2). -/
noncomputable def lat0 (L1 L2 p : Plane) : ℝ := det2 p L2 / det2 L1 L2
noncomputable def lat1 (L1 L2 p : Plane) : ℝ := det2 L1 p / det2 L1 L2

lemma lat0_affine (L1 L2 x y : Plane) (c d : ℝ) (_ : c + d = 1) :
    lat0 L1 L2 (c • x + d • y) = c * lat0 L1 L2 x + d * lat0 L1 L2 y := by
  simp only [lat0, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma lat1_affine (L1 L2 x y : Plane) (c d : ℝ) (_ : c + d = 1) :
    lat1 L1 L2 (c • x + d • y) = c * lat1 L1 L2 x + d * lat1 L1 L2 y := by
  simp only [lat1, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma lat0_shift {L1 L2 : Plane} (hdet : det2 L1 L2 ≠ 0) (p : Plane) (m n : ℝ) :
    lat0 L1 L2 (p + m • L1 + n • L2) = lat0 L1 L2 p + m := by
  unfold det2 at hdet
  simp only [lat0, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (p 0 + m * L1 0 + n * L2 0) * L2 1 - (p 1 + m * L1 1 + n * L2 1) * L2 0 =
      (p 0 * L2 1 - p 1 * L2 0) + m * (L1 0 * L2 1 - L1 1 * L2 0) := by ring
  rw [h1, add_div, mul_div_cancel_right₀ _ hdet]

lemma lat1_shift {L1 L2 : Plane} (hdet : det2 L1 L2 ≠ 0) (p : Plane) (m n : ℝ) :
    lat1 L1 L2 (p + m • L1 + n • L2) = lat1 L1 L2 p + n := by
  unfold det2 at hdet
  simp only [lat1, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : L1 0 * (p 1 + m * L1 1 + n * L2 1) - L1 1 * (p 0 + m * L1 0 + n * L2 0) =
      (L1 0 * p 1 - L1 1 * p 0) + n * (L1 0 * L2 1 - L1 1 * L2 0) := by ring
  rw [h1, add_div, mul_div_cancel_right₀ _ hdet]

/-- Exact closed-form separation of the 3 touching neighbors for all θ ∈ (0, π/2). -/
lemma lam2_touch0_vA {a h s θ : ℝ} (ha : 0 < a) (hh : 0 < h) (hsin : 0 < Real.sin (2 * θ)) :
    lam2 h (e2Iso θ vA + t0Vec a s θ) < 0 := by
  have heq : lam2 h (e2Iso θ vA + t0Vec a s θ) = -(a / h) * Real.sin (2 * θ) := by
    simp only [lam2, e2Iso_apply, vA, t0Vec, vB, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    field_simp [ne_of_gt hh]; ring
  rw [heq]
  have hpos : 0 < a / h * Real.sin (2 * θ) := by positivity
  linarith

lemma lam0_touch1_vB {a b h s θ : ℝ} (ha : 0 < a) (hh : 0 < h) (hsin : 0 < Real.sin (2 * θ)) :
    lam0 a b h (e2Iso θ (vB a) + t1Vec a b h s θ) < 0 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hh0 : h ≠ 0 := ne_of_gt hh
  have heq : lam0 a b h (e2Iso θ (vB a) + t1Vec a b h s θ) =
      -(((a - b) ^ 2 + h ^ 2) / (a * h)) * Real.sin (2 * θ) := by
    simp only [lam0, lam1, lam2, e2Iso_apply, vB, vC, t1Vec, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    field_simp [ha0, hh0]; ring
  rw [heq]
  have hnum : 0 < (a - b) ^ 2 + h ^ 2 := by positivity
  have hpos : 0 < ((a - b) ^ 2 + h ^ 2) / (a * h) * Real.sin (2 * θ) := by positivity
  linarith

lemma lam1_touch2_vC {a b h s θ : ℝ} (ha : 0 < a) (hh : 0 < h) (hsin : 0 < Real.sin (2 * θ)) :
    lam1 a b h (e2Iso θ (vC b h) + t2Vec b h s) < 0 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hh0 : h ≠ 0 := ne_of_gt hh
  have heq : lam1 a b h (e2Iso θ (vC b h) + t2Vec b h s) =
      -((b ^ 2 + h ^ 2) / (a * h)) * Real.sin (2 * θ) := by
    simp only [lam1, e2Iso_apply, vC, t2Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mkP_zero, mkP_one]
    field_simp [ha0, hh0]; ring
  rw [heq]
  have hnum : 0 < b ^ 2 + h ^ 2 := by positivity
  have hpos : 0 < (b ^ 2 + h ^ 2) / (a * h) * Real.sin (2 * θ) := by positivity
  linarith

lemma lam2_touch0_vB (a h s θ : ℝ) : lam2 h (e2Iso θ (vB a) + t0Vec a s θ) = 0 := by
  simp only [lam2, t0Vec, vB, add_sub_cancel, PiLp.smul_apply, smul_eq_mul, mkP_one,
    mul_zero, zero_div]

lemma lam0_touch1_vC {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) (s θ : ℝ) :
    lam0 a b h (e2Iso θ (vC b h) + t1Vec a b h s θ) = 0 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hh0 : h ≠ 0 := ne_of_gt hh
  simp only [t1Vec, add_sub_cancel, lam0, lam1, lam2, vB, vC, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
  field_simp [ha0, hh0]; ring

lemma lam1_touch2_vA {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) (s θ : ℝ) :
    lam1 a b h (e2Iso θ vA + t2Vec b h s) = 0 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hh0 : h ≠ 0 := ne_of_gt hh
  simp only [lam1, e2Iso_apply, vA, t2Vec, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mkP_zero, mkP_one]
  field_simp [ha0, hh0]; ring

/-- Helper: image of stdTri under (fun x => e2Iso θ x + t) is convexHull of its 3 vertices. -/
lemma image_e2_add_stdTri (a b h θ : ℝ) (t : Plane) :
    (fun x => e2Iso θ x + t) '' stdTri a b h =
      convexHull ℝ ({e2Iso θ vA + t, e2Iso θ (vB a) + t, e2Iso θ (vC b h) + t} : Set Plane) := by
  have h1 : (fun x => e2Iso θ x + t) '' stdTri a b h =
      transIso t '' (e2Iso θ '' stdTri a b h) := by
    rw [← image_comp]; rfl
  rw [h1, stdTri, e2Iso_image_convexHull, transIso_image_convexHull, ← image_comp]
  congr 1
  ext p
  simp only [mem_image, mem_insert_iff, mem_singleton_iff, Function.comp_apply, transIso_apply,
    vA, vB, vC]
  constructor
  · rintro ⟨q, rfl | rfl | rfl, rfl⟩
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨mkP 0 0, Or.inl rfl, rfl⟩
    · exact ⟨mkP a 0, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨mkP b h, Or.inr (Or.inr rfl), rfl⟩

/-- Helper: translate of stdTri by v is convexHull of shifted vertices. -/
lemma image_add_stdTri (a b h : ℝ) (v : Plane) :
    (fun x => x + v) '' stdTri a b h =
      convexHull ℝ ({vA + v, vB a + v, vC b h + v} : Set Plane) := by
  change transIso v '' stdTri a b h = _
  rw [stdTri, transIso_image_convexHull]
  congr 1
  ext p
  simp only [mem_image, mem_insert_iff, mem_singleton_iff, transIso_apply, vA, vB, vC]
  constructor
  · rintro ⟨q, rfl | rfl | rfl, rfl⟩
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨mkP 0 0, Or.inl rfl, rfl⟩
    · exact ⟨mkP a 0, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨mkP b h, Or.inr (Or.inr rfl), rfl⟩

/-- Helper: interior commutes with any IsometryEquiv. -/
lemma interior_image_isometryEquiv (e : Plane ≃ᵢ Plane) (S : Set Plane) :
    interior (e '' S) = e '' interior S :=
  (e.toHomeomorph.image_interior S).symm

lemma interior_image_add_right (v : Plane) (S : Set Plane) :
    interior ((fun x => x + v) '' S) = (fun x => x + v) '' interior S :=
  interior_image_isometryEquiv (transIso v) S

set_option maxHeartbeats 400000 in
/-- Module 3: Local translational rigidity of stdTri against the 3 touching neighbors. -/
lemma rigid_stdTri_from_three_neighbors {a b h s θ : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hs0 : 0 < s) (hs1 : s < 1)
    (hsin : 0 < Real.sin (2 * θ))
    (h0C : lam2 h (e2Iso θ (vC b h) + t0Vec a s θ) < 0)
    (h1A : lam0 a b h (e2Iso θ vA + t1Vec a b h s θ) < 0)
    (h2B : lam1 a b h (e2Iso θ (vB a) + t2Vec b h s) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Plane, v ≠ 0 → ‖v‖ < δ →
      ¬Disjoint (interior ((fun x => x + v) '' stdTri a b h))
          (interior ((fun x => e2Iso θ x + t0Vec a s θ) '' stdTri a b h)) ∨
      ¬Disjoint (interior ((fun x => x + v) '' stdTri a b h))
          (interior ((fun x => e2Iso θ x + t1Vec a b h s θ) '' stdTri a b h)) ∨
      ¬Disjoint (interior ((fun x => x + v) '' stdTri a b h))
          (interior ((fun x => e2Iso θ x + t2Vec b h s) '' stdTri a b h)) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hh0 : h ≠ 0 := ne_of_gt hh
  -- Centroid of stdTri
  let G : Plane := (1 / 3 : ℝ) • vA + (1 / 3 : ℝ) • vB a + (1 / 3 : ℝ) • vC b h
  -- For any r ∈ (0, 1) and any vertex V ∈ {vA, vB, vC}, (1-r)•V + r•G ∈ interior (stdTri a b h)
  have hseg_in : ∀ (V : Plane), V = vA ∨ V = vB a ∨ V = vC b h →
      ∀ r : ℝ, 0 < r → r < 1 → (1 - r) • V + r • G ∈ interior (stdTri a b h) := by
    intro V hV r hr0 hr1
    rw [mem_interior_stdTri_iff ha hh]
    rcases hV with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · have : lam0 a b h ((1 - r) • vA + r • G) = 1 - 2 * r / 3 := by
          simp only [lam0, lam1, lam2, G, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
        rw [this]; linarith
      · have : lam1 a b h ((1 - r) • vA + r • G) = r / 3 := by
          simp only [lam1, G, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
        rw [this]; linarith
      · have : lam2 h ((1 - r) • vA + r • G) = r / 3 := by
          simp only [lam2, G, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkP_one]; field_simp [hh0]; ring
        rw [this]; linarith
    · refine ⟨?_, ?_, ?_⟩
      · have : lam0 a b h ((1 - r) • vB a + r • G) = r / 3 := by
          simp only [lam0, lam1, lam2, G, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
        rw [this]; linarith
      · have : lam1 a b h ((1 - r) • vB a + r • G) = 1 - 2 * r / 3 := by
          simp only [lam1, G, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
        rw [this]; linarith
      · have : lam2 h ((1 - r) • vB a + r • G) = r / 3 := by
          simp only [lam2, G, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkP_one]; field_simp [hh0]; ring
        rw [this]; linarith
    · refine ⟨?_, ?_, ?_⟩
      · have : lam0 a b h ((1 - r) • vC b h + r • G) = r / 3 := by
          simp only [lam0, lam1, lam2, G, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
        rw [this]; linarith
      · have : lam1 a b h ((1 - r) • vC b h + r • G) = r / 3 := by
          simp only [lam1, G, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
        rw [this]; linarith
      · have : lam2 h ((1 - r) • vC b h + r • G) = 1 - 2 * r / 3 := by
          simp only [lam2, G, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkP_one]; field_simp [hh0]; ring
        rw [this]; linarith
  -- Image of (1-r)•V + r•G under e2Iso θ + t equals (e2Iso θ V + t) + r • (e2Iso θ G - e2Iso θ V)
  have himg_seg : ∀ (V t : Plane) (r : ℝ),
      e2Iso θ ((1 - r) • V + r • G) + t = (e2Iso θ V + t) + r • (e2Iso θ G - e2Iso θ V) := by
    intro V t r
    apply plane_ext <;> simp <;> ring
  -- Define the 3 contact points P0, P1, P2 and inward rays w0, w1, w2 into N0, N1, N2
  let P0 : Plane := e2Iso θ (vB a) + t0Vec a s θ
  let w0 : Plane := e2Iso θ G - e2Iso θ (vB a)
  let P1 : Plane := e2Iso θ (vC b h) + t1Vec a b h s θ
  let w1 : Plane := e2Iso θ G - e2Iso θ (vC b h)
  let P2 : Plane := e2Iso θ vA + t2Vec b h s
  let w2 : Plane := e2Iso θ G - e2Iso θ vA
  -- Compute dlam along each ray: strictly negative!
  have hdw0 : dlam2 h w0 < 0 := by
    have hA := lam2_touch0_vA ha hh hsin (s := s)
    have hB := lam2_touch0_vB a h s θ
    have heq : dlam2 h w0 =
        (lam2 h (e2Iso θ vA + t0Vec a s θ) + lam2 h (e2Iso θ (vB a) + t0Vec a s θ) +
         lam2 h (e2Iso θ (vC b h) + t0Vec a s θ)) / 3 - lam2 h P0 := by
      simp only [dlam2, lam2, w0, P0, G, e2Iso_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, mkP_one]
      field_simp [hh0]; ring
    rw [heq]; change (lam2 h (e2Iso θ vA + t0Vec a s θ) + lam2 h (e2Iso θ (vB a) + t0Vec a s θ) +
         lam2 h (e2Iso θ (vC b h) + t0Vec a s θ)) / 3 - lam2 h (e2Iso θ (vB a) + t0Vec a s θ) < 0
    linarith
  have hdw1 : dlam0 a b h w1 < 0 := by
    have hB := lam0_touch1_vB ha hh hsin (b := b) (s := s)
    have hC := lam0_touch1_vC ha hh s θ (b := b)
    have heq : dlam0 a b h w1 =
        (lam0 a b h (e2Iso θ vA + t1Vec a b h s θ) + lam0 a b h (e2Iso θ (vB a) + t1Vec a b h s θ) +
         lam0 a b h (e2Iso θ (vC b h) + t1Vec a b h s θ)) / 3 - lam0 a b h P1 := by
      simp only [dlam0, dlam1, dlam2, lam0, lam1, lam2, w1, P1, G, e2Iso_apply, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0]; ring
    rw [heq]
    change (lam0 a b h (e2Iso θ vA + t1Vec a b h s θ) + lam0 a b h (e2Iso θ (vB a) + t1Vec a b h s θ) +
         lam0 a b h (e2Iso θ (vC b h) + t1Vec a b h s θ)) / 3 -
         lam0 a b h (e2Iso θ (vC b h) + t1Vec a b h s θ) < 0
    linarith
  have hdw2 : dlam1 a b h w2 < 0 := by
    have hC := lam1_touch2_vC ha hh hsin (b := b) (s := s)
    have hA := lam1_touch2_vA ha hh s θ (b := b)
    have heq : dlam1 a b h w2 =
        (lam1 a b h (e2Iso θ vA + t2Vec b h s) + lam1 a b h (e2Iso θ (vB a) + t2Vec b h s) +
         lam1 a b h (e2Iso θ (vC b h) + t2Vec b h s)) / 3 - lam1 a b h P2 := by
      simp only [dlam1, lam1, w2, P2, G, e2Iso_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0]; ring
    rw [heq]
    change (lam1 a b h (e2Iso θ vA + t2Vec b h s) + lam1 a b h (e2Iso θ (vB a) + t2Vec b h s) +
         lam1 a b h (e2Iso θ (vC b h) + t2Vec b h s)) / 3 -
         lam1 a b h (e2Iso θ vA + t2Vec b h s) < 0
    linarith
  -- Bound |dlam_k v| ≤ K * ‖v‖
  let K : ℝ := (|h| + |b|) / (a * h) + 1 / h + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ (|h| + |b|) / (a * h) := by positivity
    have : 0 < 1 / h := by positivity
    linarith
  have hcoord_le : ∀ v : Plane, |v 0| ≤ ‖v‖ ∧ |v 1| ≤ ‖v‖ := by
    intro v
    have hsq := norm_sq_plane v
    constructor
    · have : |v 0| ^ 2 ≤ ‖v‖ ^ 2 := by rw [sq_abs, hsq]; nlinarith [sq_nonneg (v 1)]
      nlinarith [abs_nonneg (v 0), norm_nonneg v]
    · have : |v 1| ^ 2 ≤ ‖v‖ ^ 2 := by rw [sq_abs, hsq]; nlinarith [sq_nonneg (v 0)]
      nlinarith [abs_nonneg (v 1), norm_nonneg v]
  have hdlam2_bound : ∀ v : Plane, |dlam2 h v| ≤ K * ‖v‖ := by
    intro v
    have h1 := (hcoord_le v).2
    rw [dlam2, abs_div, abs_of_pos hh]
    have hle1 : |v 1| / h ≤ (1 / h) * ‖v‖ := by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right h1 (le_of_lt hh)
    have hle2 : (1 / h) * ‖v‖ ≤ K * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
      have : 0 ≤ (|h| + |b|) / (a * h) := by positivity
      linarith
    linarith
  have hdlam1_bound : ∀ v : Plane, |dlam1 a b h v| ≤ K * ‖v‖ := by
    intro v
    have ⟨h0, h1⟩ := hcoord_le v
    rw [dlam1, abs_div, abs_of_pos (mul_pos ha hh)]
    have hnum : |h * v 0 - b * v 1| ≤ (|h| + |b|) * ‖v‖ := by
      calc |h * v 0 - b * v 1| ≤ |h * v 0| + |b * v 1| := abs_sub _ _
        _ = |h| * |v 0| + |b| * |v 1| := by rw [abs_mul, abs_mul]
        _ ≤ |h| * ‖v‖ + |b| * ‖v‖ := by nlinarith [abs_nonneg h, abs_nonneg b]
        _ = (|h| + |b|) * ‖v‖ := by ring
    have hle1 : |h * v 0 - b * v 1| / (a * h) ≤ ((|h| + |b|) / (a * h)) * ‖v‖ := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos ha hh))
    have hle2 : ((|h| + |b|) / (a * h)) * ‖v‖ ≤ K * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
      have : 0 < 1 / h := by positivity
      linarith
    linarith
  have hdlam0_bound : ∀ v : Plane, |dlam0 a b h v| ≤ 2 * K * ‖v‖ := by
    intro v
    have h1 := hdlam1_bound v
    have h2 := hdlam2_bound v
    have : |dlam0 a b h v| ≤ |dlam1 a b h v| + |dlam2 h v| := by
      rw [dlam0, show -dlam1 a b h v - dlam2 h v = -(dlam1 a b h v + dlam2 h v) by ring, abs_neg]
      exact abs_add_le _ _
    linarith
  -- Choose a single small δ > 0 working for all 3 cases
  let m_dw : ℝ := min (-dlam2 h w0) (min (-dlam0 a b h w1) (-dlam1 a b h w2))
  have hm_dw : 0 < m_dw := by simp only [m_dw, lt_min_iff]; exact ⟨by linarith, by linarith, by linarith⟩
  let M_w : ℝ := max (|dlam0 a b h w0| + |dlam1 a b h w0|)
      (max (|dlam1 a b h w1| + |dlam2 h w1|) (|dlam0 a b h w2| + |dlam2 h w2|)) + 1
  have hM_w : 0 < M_w := by
    have : 0 ≤ |dlam0 a b h w0| + |dlam1 a b h w0| := by positivity
    have : 0 ≤ max (|dlam0 a b h w0| + |dlam1 a b h w0|)
      (max (|dlam1 a b h w1| + |dlam2 h w1|) (|dlam0 a b h w2| + |dlam2 h w2|)) := le_trans this (le_max_left _ _)
    linarith
  let m_s : ℝ := min s (1 - s)
  have hm_s : 0 < m_s := by simp only [m_s, lt_min_iff]; exact ⟨hs0, by linarith⟩
  let δ : ℝ := min (m_dw / (2 * K)) (m_s / (4 * K * (1 + M_w / m_dw)))
  have hδ : 0 < δ := by
    simp only [δ, lt_min_iff]
    constructor
    · positivity
    · positivity
  refine ⟨δ, hδ, fun v hv hnorm => ?_⟩
  -- For any v ≠ 0, one of dlam2 v, dlam0 v, dlam1 v is < 0
  have hneg_one : dlam2 h v < 0 ∨ dlam0 a b h v < 0 ∨ dlam1 a b h v < 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h2, h0, h1⟩
    have hsum : dlam0 a b h v + dlam1 a b h v + dlam2 h v = 0 := by simp [dlam0]; ring
    have hd2 : dlam2 h v = 0 := by linarith
    have hd1 : dlam1 a b h v = 0 := by linarith
    have hv1 : v 1 = 0 := by
      simp only [dlam2, div_eq_zero_iff] at hd2
      exact hd2.resolve_right hh0
    have hv0 : v 0 = 0 := by
      simp only [dlam1, hv1, mul_zero, sub_zero, div_eq_zero_iff] at hd1
      have := hd1.resolve_right (mul_ne_zero ha0 hh0)
      exact (mul_eq_zero.mp this).resolve_left hh0
    exact hv (plane_ext hv0 hv1)
  have hnorm1 : ‖v‖ < m_dw / (2 * K) := lt_of_lt_of_le hnorm (min_le_left _ _)
  have hnorm2 : ‖v‖ < m_s / (4 * K * (1 + M_w / m_dw)) := lt_of_lt_of_le hnorm (min_le_right _ _)
  rcases hneg_one with hdv2 | hdv0 | hdv1
  · -- Case 0: dlam2 h v < 0 → intersect with N0
    left
    let r : ℝ := (-dlam2 h v) / (2 * (-dlam2 h w0))
    have hr0 : 0 < r := by
      have : 0 < -dlam2 h v := by linarith
      have : 0 < -dlam2 h w0 := by linarith
      positivity
    have hr_le : r ≤ K * ‖v‖ / m_dw := by
      have h1 : -dlam2 h v ≤ K * ‖v‖ := by have := (abs_le.mp (hdlam2_bound v)).1; linarith
      have h2 : m_dw ≤ -dlam2 h w0 := min_le_left _ _
      calc r = (-dlam2 h v) / (2 * (-dlam2 h w0)) := rfl
        _ ≤ (-dlam2 h v) / (-dlam2 h w0) := by
          apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
        _ ≤ (K * ‖v‖) / m_dw := by
          calc (-dlam2 h v) / (-dlam2 h w0) ≤ (K * ‖v‖) / (-dlam2 h w0) :=
                div_le_div_of_nonneg_right h1 (by linarith)
            _ ≤ (K * ‖v‖) / m_dw := div_le_div_of_nonneg_left (by positivity) hm_dw h2
    have hr1 : r < 1 := by
      have h1 : K * ‖v‖ < m_dw / 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hnorm1
        linarith
      have h2 : K * ‖v‖ / m_dw < 1 / 2 := (div_lt_iff₀ hm_dw).mpr (by linarith)
      linarith
    let q : Plane := P0 + r • w0
    rw [Set.not_disjoint_iff]
    refine ⟨q, ?_, ?_⟩
    · rw [interior_image_add_right]
      refine ⟨q - v, ?_, sub_add_cancel q v⟩
      rw [mem_interior_stdTri_iff ha hh]
      have hP0_0 : lam0 a b h P0 = 1 - s := by
        simp only [P0, t0Vec, add_sub_cancel, lam0, lam1, lam2, vB, PiLp.smul_apply,
          smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
      have hP0_1 : lam1 a b h P0 = s := by
        simp only [P0, t0Vec, add_sub_cancel, lam1, vB, PiLp.smul_apply,
          smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
      have hP0_2 : lam2 h P0 = 0 := lam2_touch0_vB a h s θ
      have hq2 : lam2 h (q - v) = (-dlam2 h v) / 2 := by
        simp only [q, lam2_sub, lam2_add, hP0_2, dlam2_smul, r]
        have hne : dlam2 h w0 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hw0_le : |dlam0 a b h w0| + |dlam1 a b h w0| ≤ M_w := by
        have := le_max_left (|dlam0 a b h w0| + |dlam1 a b h w0|)
          (max (|dlam1 a b h w1| + |dlam2 h w1|) (|dlam0 a b h w2| + |dlam2 h w2|))
        linarith
      have herr : r * M_w + 2 * K * ‖v‖ < m_s := by
        have h1 : 4 * K * (1 + M_w / m_dw) * ‖v‖ < m_s := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * K * (1 + M_w / m_dw))).mp hnorm2
          linarith
        have h2 : r * M_w ≤ K * ‖v‖ * (M_w / m_dw) := by
          have := mul_le_mul_of_nonneg_right hr_le (le_of_lt hM_w)
          linarith [show K * ‖v‖ / m_dw * M_w = K * ‖v‖ * (M_w / m_dw) by ring]
        nlinarith [norm_nonneg v]
      refine ⟨?_, ?_, by rw [hq2]; linarith⟩
      · rw [lam0_sub, lam0_add, hP0_0, dlam0_smul]
        have h1 : |r * dlam0 a b h w0| ≤ r * M_w := by
          rw [abs_mul, abs_of_pos hr0]
          exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (dlam1 a b h w0)]) (le_of_lt hr0)
        have h2 := hdlam0_bound v
        have h3 : m_s ≤ 1 - s := min_le_right _ _
        linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
      · rw [lam1_sub, lam1_add, hP0_1, dlam1_smul]
        have h1 : |r * dlam1 a b h w0| ≤ r * M_w := by
          rw [abs_mul, abs_of_pos hr0]
          exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (dlam0 a b h w0)]) (le_of_lt hr0)
        have h2 := hdlam1_bound v
        have h3 : m_s ≤ s := min_le_left _ _
        have hKv : 0 ≤ K * ‖v‖ := mul_nonneg (le_of_lt hK_pos) (norm_nonneg v)
        linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
    · have heq_img : (fun x => e2Iso θ x + t0Vec a s θ) = ((e2Iso θ).trans (transIso (t0Vec a s θ))) := rfl
      rw [heq_img, interior_image_isometryEquiv]
      refine ⟨(1 - r) • vB a + r • G, hseg_in (vB a) (Or.inr (Or.inl rfl)) r hr0 hr1, ?_⟩
      exact himg_seg (vB a) (t0Vec a s θ) r
  · -- Case 1: dlam0 a b h v < 0 → intersect with N1
    right; left
    let r : ℝ := (-dlam0 a b h v) / (2 * (-dlam0 a b h w1))
    have hr0 : 0 < r := by
      have : 0 < -dlam0 a b h v := by linarith
      have : 0 < -dlam0 a b h w1 := by linarith
      positivity
    have hr_le : r ≤ K * ‖v‖ / m_dw := by
      have h1 : -dlam0 a b h v ≤ 2 * K * ‖v‖ := by have := (abs_le.mp (hdlam0_bound v)).1; linarith
      have h2 : m_dw ≤ -dlam0 a b h w1 := le_trans (min_le_right _ _) (min_le_left _ _)
      calc r = (-dlam0 a b h v) / (2 * (-dlam0 a b h w1)) := rfl
        _ ≤ (2 * K * ‖v‖) / (2 * (-dlam0 a b h w1)) := div_le_div_of_nonneg_right h1 (by linarith)
        _ = (K * ‖v‖) / (-dlam0 a b h w1) := by field_simp [show (-dlam0 a b h w1) ≠ 0 by linarith]
        _ ≤ (K * ‖v‖) / m_dw := div_le_div_of_nonneg_left (by positivity) hm_dw h2
    have hr1 : r < 1 := by
      have h1 : K * ‖v‖ < m_dw / 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hnorm1
        linarith
      have h2 : K * ‖v‖ / m_dw < 1 / 2 := (div_lt_iff₀ hm_dw).mpr (by linarith)
      linarith
    let q : Plane := P1 + r • w1
    rw [Set.not_disjoint_iff]
    refine ⟨q, ?_, ?_⟩
    · rw [interior_image_add_right]
      refine ⟨q - v, ?_, sub_add_cancel q v⟩
      rw [mem_interior_stdTri_iff ha hh]
      have hP1_0 : lam0 a b h P1 = 0 := lam0_touch1_vC ha hh s θ
      have hP1_1 : lam1 a b h P1 = 1 - s := by
        simp only [P1, t1Vec, add_sub_cancel, lam1, vB, vC, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
      have hP1_2 : lam2 h P1 = s := by
        simp only [P1, t1Vec, add_sub_cancel, lam2, vB, vC, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, mkP_one]; field_simp [hh0]; ring
      have hq0 : lam0 a b h (q - v) = (-dlam0 a b h v) / 2 := by
        simp only [q, lam0_sub, lam0_add, hP1_0, dlam0_smul, r]
        have hne : dlam0 a b h w1 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hw1_le : |dlam1 a b h w1| + |dlam2 h w1| ≤ M_w := by
        have h1 := le_max_left (|dlam1 a b h w1| + |dlam2 h w1|) (|dlam0 a b h w2| + |dlam2 h w2|)
        have h2 := le_max_right (|dlam0 a b h w0| + |dlam1 a b h w0|)
          (max (|dlam1 a b h w1| + |dlam2 h w1|) (|dlam0 a b h w2| + |dlam2 h w2|))
        linarith
      have herr : r * M_w + 2 * K * ‖v‖ < m_s := by
        have h1 : 4 * K * (1 + M_w / m_dw) * ‖v‖ < m_s := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * K * (1 + M_w / m_dw))).mp hnorm2
          linarith
        have h2 : r * M_w ≤ K * ‖v‖ * (M_w / m_dw) := by
          have := mul_le_mul_of_nonneg_right hr_le (le_of_lt hM_w)
          linarith [show K * ‖v‖ / m_dw * M_w = K * ‖v‖ * (M_w / m_dw) by ring]
        nlinarith [norm_nonneg v]
      refine ⟨by rw [hq0]; linarith, ?_, ?_⟩
      · rw [lam1_sub, lam1_add, hP1_1, dlam1_smul]
        have h1 : |r * dlam1 a b h w1| ≤ r * M_w := by
          rw [abs_mul, abs_of_pos hr0]
          exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (dlam2 h w1)]) (le_of_lt hr0)
        have h2 := hdlam1_bound v
        have h3 : m_s ≤ 1 - s := min_le_right _ _
        have hKv : 0 ≤ K * ‖v‖ := mul_nonneg (le_of_lt hK_pos) (norm_nonneg v)
        linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
      · rw [lam2_sub, lam2_add, hP1_2, dlam2_smul]
        have h1 : |r * dlam2 h w1| ≤ r * M_w := by
          rw [abs_mul, abs_of_pos hr0]
          exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (dlam1 a b h w1)]) (le_of_lt hr0)
        have h2 := hdlam2_bound v
        have h3 : m_s ≤ s := min_le_left _ _
        have hKv : 0 ≤ K * ‖v‖ := mul_nonneg (le_of_lt hK_pos) (norm_nonneg v)
        linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
    · have heq_img : (fun x => e2Iso θ x + t1Vec a b h s θ) = ((e2Iso θ).trans (transIso (t1Vec a b h s θ))) := rfl
      rw [heq_img, interior_image_isometryEquiv]
      refine ⟨(1 - r) • vC b h + r • G, hseg_in (vC b h) (Or.inr (Or.inr rfl)) r hr0 hr1, ?_⟩
      exact himg_seg (vC b h) (t1Vec a b h s θ) r
  · -- Case 2: dlam1 a b h v < 0 → intersect with N2
    right; right
    let r : ℝ := (-dlam1 a b h v) / (2 * (-dlam1 a b h w2))
    have hr0 : 0 < r := by
      have : 0 < -dlam1 a b h v := by linarith
      have : 0 < -dlam1 a b h w2 := by linarith
      positivity
    have hr_le : r ≤ K * ‖v‖ / m_dw := by
      have h1 : -dlam1 a b h v ≤ K * ‖v‖ := by have := (abs_le.mp (hdlam1_bound v)).1; linarith
      have h2 : m_dw ≤ -dlam1 a b h w2 := le_trans (min_le_right _ _) (min_le_right _ _)
      calc r = (-dlam1 a b h v) / (2 * (-dlam1 a b h w2)) := rfl
        _ ≤ (-dlam1 a b h v) / (-dlam1 a b h w2) := by
          apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
        _ ≤ (K * ‖v‖) / m_dw := by
          calc (-dlam1 a b h v) / (-dlam1 a b h w2) ≤ (K * ‖v‖) / (-dlam1 a b h w2) :=
                div_le_div_of_nonneg_right h1 (by linarith)
            _ ≤ (K * ‖v‖) / m_dw := div_le_div_of_nonneg_left (by positivity) hm_dw h2
    have hr1 : r < 1 := by
      have h1 : K * ‖v‖ < m_dw / 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hnorm1
        linarith
      have h2 : K * ‖v‖ / m_dw < 1 / 2 := (div_lt_iff₀ hm_dw).mpr (by linarith)
      linarith
    let q : Plane := P2 + r • w2
    rw [Set.not_disjoint_iff]
    refine ⟨q, ?_, ?_⟩
    · rw [interior_image_add_right]
      refine ⟨q - v, ?_, sub_add_cancel q v⟩
      rw [mem_interior_stdTri_iff ha hh]
      have hP2_0 : lam0 a b h P2 = s := by
        simp only [P2, e2Iso_apply, vA, t2Vec, vC, lam0, lam1, lam2, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
      have hP2_1 : lam1 a b h P2 = 0 := lam1_touch2_vA ha hh s θ
      have hP2_2 : lam2 h P2 = 1 - s := by
        simp only [P2, e2Iso_apply, vA, t2Vec, vC, lam2, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]; field_simp [hh0]; ring
      have hq1 : lam1 a b h (q - v) = (-dlam1 a b h v) / 2 := by
        simp only [q, lam1_sub, lam1_add, hP2_1, dlam1_smul, r]
        have hne : dlam1 a b h w2 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hw2_le : |dlam0 a b h w2| + |dlam2 h w2| ≤ M_w := by
        have h1 := le_max_right (|dlam1 a b h w1| + |dlam2 h w1|) (|dlam0 a b h w2| + |dlam2 h w2|)
        have h2 := le_max_right (|dlam0 a b h w0| + |dlam1 a b h w0|)
          (max (|dlam1 a b h w1| + |dlam2 h w1|) (|dlam0 a b h w2| + |dlam2 h w2|))
        linarith
      have herr : r * M_w + 2 * K * ‖v‖ < m_s := by
        have h1 : 4 * K * (1 + M_w / m_dw) * ‖v‖ < m_s := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * K * (1 + M_w / m_dw))).mp hnorm2
          linarith
        have h2 : r * M_w ≤ K * ‖v‖ * (M_w / m_dw) := by
          have := mul_le_mul_of_nonneg_right hr_le (le_of_lt hM_w)
          linarith [show K * ‖v‖ / m_dw * M_w = K * ‖v‖ * (M_w / m_dw) by ring]
        nlinarith [norm_nonneg v]
      refine ⟨?_, by rw [hq1]; linarith, ?_⟩
      · rw [lam0_sub, lam0_add, hP2_0, dlam0_smul]
        have h1 : |r * dlam0 a b h w2| ≤ r * M_w := by
          rw [abs_mul, abs_of_pos hr0]
          exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (dlam2 h w2)]) (le_of_lt hr0)
        have h2 := hdlam0_bound v
        have h3 : m_s ≤ s := min_le_left _ _
        linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
      · rw [lam2_sub, lam2_add, hP2_2, dlam2_smul]
        have h1 : |r * dlam2 h w2| ≤ r * M_w := by
          rw [abs_mul, abs_of_pos hr0]
          exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (dlam0 a b h w2)]) (le_of_lt hr0)
        have h2 := hdlam2_bound v
        have h3 : m_s ≤ 1 - s := min_le_right _ _
        have hKv : 0 ≤ K * ‖v‖ := mul_nonneg (le_of_lt hK_pos) (norm_nonneg v)
        linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
    · have heq_img : (fun x => e2Iso θ x + t2Vec b h s) = ((e2Iso θ).trans (transIso (t2Vec b h s))) := rfl
      rw [heq_img, interior_image_isometryEquiv]
      refine ⟨(1 - r) • vA + r • G, hseg_in vA (Or.inl rfl) r hr0 hr1, ?_⟩
      exact himg_seg vA (t2Vec b h s) r

/-! ## Module 4: Continuity parameter selection and global packing verification -/

lemma continuous_det2_L1_L2 (a b h s : ℝ) :
    Continuous (fun θ => det2 (L1Vec a b h s θ) (L2Vec a b h s θ)) := by
  unfold det2
  have hL1 := continuous_L1Vec a b h s
  have hL2 := continuous_L2Vec a b h s
  have hc0 : Continuous (fun p : Plane => p 0) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
  have hc1 : Continuous (fun p : Plane => p 1) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  exact ((hc0.comp hL1).mul (hc1.comp hL2)).sub ((hc1.comp hL1).mul (hc0.comp hL2))

lemma continuous_dlam1 (a b h : ℝ) : Continuous (dlam1 a b h) := by
  unfold dlam1
  have hc0 : Continuous (fun p : Plane => p 0) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
  have hc1 : Continuous (fun p : Plane => p 1) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  exact ((continuous_const.mul hc0).sub (continuous_const.mul hc1)).div_const _

lemma continuous_dlam2 (h : ℝ) : Continuous (dlam2 h) := by
  unfold dlam2
  have hc1 : Continuous (fun p : Plane => p 1) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  exact hc1.div_const _

lemma continuous_dlam0 (a b h : ℝ) : Continuous (dlam0 a b h) := by
  unfold dlam0
  exact (continuous_dlam1 a b h).neg.sub (continuous_dlam2 h)

lemma continuous_e2Iso_neg_apply {f : ℝ → Plane} (hf : Continuous f) :
    Continuous (fun θ : ℝ => e2Iso (-θ) (f θ)) := by
  have hc0 : Continuous (fun p : Plane => p 0) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
  have hc1 : Continuous (fun p : Plane => p 1) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  have hf0 : Continuous (fun θ => (f θ) 0) := hc0.comp hf
  have hf1 : Continuous (fun θ => (f θ) 1) := hc1.comp hf
  have hcos : Continuous (fun θ : ℝ => Real.cos (2 * (-θ))) := by fun_prop
  have hsin : Continuous (fun θ : ℝ => Real.sin (2 * (-θ))) := by fun_prop
  have h0 : Continuous (fun θ => -(Real.cos (2 * (-θ)) * (f θ) 0 + Real.sin (2 * (-θ)) * (f θ) 1)) :=
    ((hcos.mul hf0).add (hsin.mul hf1)).neg
  have h1 : Continuous (fun θ => -(-Real.sin (2 * (-θ)) * (f θ) 0 + Real.cos (2 * (-θ)) * (f θ) 1)) :=
    ((hsin.neg.mul hf0).add (hcos.mul hf1)).neg
  have hpi : Continuous (fun θ : ℝ => (![-(Real.cos (2 * (-θ)) * (f θ) 0 + Real.sin (2 * (-θ)) * (f θ) 1),
      -(-Real.sin (2 * (-θ)) * (f θ) 0 + Real.cos (2 * (-θ)) * (f θ) 1)] : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hlp : Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
  have heq : (fun θ : ℝ => e2Iso (-θ) (f θ)) = (fun θ => WithLp.toLp 2
      ![-(Real.cos (2 * (-θ)) * (f θ) 0 + Real.sin (2 * (-θ)) * (f θ) 1),
        -(-Real.sin (2 * (-θ)) * (f θ) 0 + Real.cos (2 * (-θ)) * (f θ) 1)]) := by
    funext θ; exact e2Iso_apply (-θ) (f θ)
  rw [heq]
  exact hlp.comp hpi

lemma e2Iso_neg_comp (θ : ℝ) (p : Plane) : e2Iso (-θ) (e2Iso θ p) = p := by
  apply plane_ext
  · simp only [e2Iso_apply, mkP_zero, mkP_one, mul_neg, Real.cos_neg, Real.sin_neg]
    linear_combination p 0 * Real.cos_sq_add_sin_sq (2 * θ)
  · simp only [e2Iso_apply, mkP_zero, mkP_one, mul_neg, Real.cos_neg, Real.sin_neg]
    linear_combination p 1 * Real.cos_sq_add_sin_sq (2 * θ)

lemma eventually_lt_nhdsGT {g : ℝ → ℝ} {C : ℝ} (hg : ContinuousAt g 0) (h0 : g 0 < C) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), g θ < C :=
  (hg.eventually_lt continuousAt_const h0).filter_mono nhdsWithin_le_nhds

lemma eventually_gt_nhdsGT {g : ℝ → ℝ} {C : ℝ} (hg : ContinuousAt g 0) (h0 : C < g 0) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), C < g θ :=
  (continuousAt_const.eventually_lt hg h0).filter_mono nhdsWithin_le_nhds

/-- All parameter conditions needed for a valid rigid packing of density > ρ_real. -/
structure GoodParams (a b h s θ ρ_real : ℝ) : Prop where
  hsin : 0 < Real.sin (2 * θ)
  hdet : 0 < det2 (L1Vec a b h s θ) (L2Vec a b h s θ)
  hdens : ρ_real < 2 / det2 (L1Vec a b h s θ) (L2Vec a b h s θ)
  h0C : lam2 h (e2Iso θ (vC b h) + t0Vec a s θ) < 0
  h1A : lam0 a b h (e2Iso θ vA + t1Vec a b h s θ) < 0
  h2B : lam1 a b h (e2Iso θ (vB a) + t2Vec b h s) < 0
  hlat0_lo : ∀ p ∈ ({vA, vB a, vC b h, e2Iso θ vA + t0Vec a s θ,
      e2Iso θ (vB a) + t0Vec a s θ, e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane),
      -(1 / 3 : ℝ) < lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) p
  hlat0_hi : ∀ p ∈ ({vA, vB a, vC b h, e2Iso θ vA + t0Vec a s θ,
      e2Iso θ (vB a) + t0Vec a s θ, e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane),
      lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) p < 4 / 3
  hlat1_lo : ∀ p ∈ ({vA, vB a, vC b h, e2Iso θ vA + t0Vec a s θ,
      e2Iso θ (vB a) + t0Vec a s θ, e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane),
      -(4 / 3 : ℝ) < lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) p
  hlat1_hi : ∀ p ∈ ({vA, vB a, vC b h, e2Iso θ vA + t0Vec a s θ,
      e2Iso θ (vB a) + t0Vec a s θ, e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane),
      lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) p < 1 / 3
  -- 4 T1-T1 finite separations
  ht1_10 : 1 < dlam2 h (L1Vec a b h s θ)
  ht1_01 : dlam1 a b h (L2Vec a b h s θ) < -1
  ht1_11 : dlam1 a b h (L1Vec a b h s θ + L2Vec a b h s θ) < -1
  ht1_1m1 : dlam0 a b h (L1Vec a b h s θ - L2Vec a b h s θ) < -1
  -- 4 T2-T2 finite separations
  ht2_10 : dlam2 h (e2Iso (-θ) (L1Vec a b h s θ)) < -1
  ht2_01 : 1 < dlam1 a b h (e2Iso (-θ) (L2Vec a b h s θ))
  ht2_11 : 1 < dlam1 a b h (e2Iso (-θ) (L1Vec a b h s θ + L2Vec a b h s θ))
  ht2_1m1 : 1 < dlam0 a b h (e2Iso (-θ) (L1Vec a b h s θ - L2Vec a b h s θ))
  -- 6 T1-T2 non-neighbor finite separations
  ht12_m1m1 : ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane),
      1 < lam1 a b h (V - L1Vec a b h s θ - L2Vec a b h s θ)
  ht12_m10 : ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane),
      lam2 h (V - L1Vec a b h s θ) < 0
  ht12_m11 : ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane),
      lam2 h (V - L1Vec a b h s θ + L2Vec a b h s θ) < 0
  ht12_0m1 : ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane),
      1 < lam1 a b h (V - L2Vec a b h s θ)
  ht12_1m1 : ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane),
      lam0 a b h (V + L1Vec a b h s θ - L2Vec a b h s θ) < 0
  ht12_11 : ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane),
      lam1 a b h (V + L1Vec a b h s θ + L2Vec a b h s θ) < 0

set_option maxHeartbeats 800000 in
lemma exists_goodParams {a b h s ρ_real : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hah : a * h = 2)
    (hs0 : 0 < s) (hs1 : s < 1 / 8) (hρ : ρ_real < 1 / (1 + 3 * s ^ 2)) :
    ∃ θ : ℝ, GoodParams a b h s θ ρ_real := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hden0 : 0 < 1 + 3 * s ^ 2 := by positivity
  have hdet0 : 0 < det2 (L1Vec a b h s 0) (L2Vec a b h s 0) := by
    rw [det2_L1_L2_zero, hah]; positivity
  have hdet0_ne : det2 (L1Vec a b h s 0) (L2Vec a b h s 0) ≠ 0 := ne_of_gt hdet0
  have hc0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hc1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have hL1c := continuous_L1Vec a b h s
  have hL2c := continuous_L2Vec a b h s
  have ht0c := continuous_t0Vec a s
  have ht1c := continuous_t1Vec a b h s
  have hdetc := continuous_det2_L1_L2 a b h s
  -- Helper: ContinuousAt at 0 for lat0 and lat1 of any continuous curve p(θ)
  have hlat0_ca : ∀ {f : ℝ → Plane}, Continuous f →
      ContinuousAt (fun θ => lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (f θ)) 0 := by
    intro f hf
    unfold lat0 det2
    refine ContinuousAt.div ?_ hdetc.continuousAt hdet0_ne
    exact ((hc0.comp hf).mul (hc1.comp hL2c)).sub ((hc1.comp hf).mul (hc0.comp hL2c)) |>.continuousAt
  have hlat1_ca : ∀ {f : ℝ → Plane}, Continuous f →
      ContinuousAt (fun θ => lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (f θ)) 0 := by
    intro f hf
    unfold lat1 det2
    refine ContinuousAt.div ?_ hdetc.continuousAt hdet0_ne
    exact ((hc0.comp hL1c).mul (hc1.comp hf)).sub ((hc1.comp hL1c).mul (hc0.comp hf)) |>.continuousAt
  -- 1. sin(2θ) > 0
  have ev_sin : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < Real.sin (2 * θ) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with θ hθ
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  -- 2. det > 0 and density > ρ_real
  have ev_det : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < det2 (L1Vec a b h s θ) (L2Vec a b h s θ) :=
    eventually_gt_nhdsGT hdetc.continuousAt hdet0
  have ev_dens : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ρ_real < 2 / det2 (L1Vec a b h s θ) (L2Vec a b h s θ) := by
    refine eventually_gt_nhdsGT (continuousAt_const.div hdetc.continuousAt hdet0_ne) ?_
    rw [det2_L1_L2_zero, hah]
    have : 2 / (2 * (1 + 3 * s ^ 2)) = 1 / (1 + 3 * s ^ 2) := by field_simp [ne_of_gt hden0]
    rw [this]; exact hρ
  -- 3. 3 touching neighbor third vertices < 0
  have ev_0C : ∀ᶠ θ in 𝓝[>] (0 : ℝ), lam2 h (e2Iso θ (vC b h) + t0Vec a s θ) < 0 := by
    refine eventually_lt_nhdsGT ((continuous_lam2 h).comp ((continuous_e2Iso_apply (vC b h)).add ht0c)).continuousAt ?_
    simp only [e2Iso_zero, t0Vec_zero, lam2, vB, vC, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul, mkP_one]
    field_simp [hh0]; nlinarith
  have ev_1A : ∀ᶠ θ in 𝓝[>] (0 : ℝ), lam0 a b h (e2Iso θ vA + t1Vec a b h s θ) < 0 := by
    refine eventually_lt_nhdsGT ((continuous_lam0 a b h).comp ((continuous_e2Iso_apply vA).add ht1c)).continuousAt ?_
    simp only [e2Iso_zero, t1Vec_zero, lam0, lam1, lam2, vA, vB, vC, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    field_simp [ha0, hh0]; nlinarith [mul_pos ha hh]
  have ev_2B : ∀ᶠ θ in 𝓝[>] (0 : ℝ), lam1 a b h (e2Iso θ (vB a) + t2Vec b h s) < 0 := by
    refine eventually_lt_nhdsGT ((continuous_lam1 a b h).comp ((continuous_e2Iso_apply (vB a)).add continuous_const)).continuousAt ?_
    simp only [e2Iso_zero, t2Vec, lam1, vB, vC, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    field_simp [ha0, hh0]; nlinarith [mul_pos ha hh]
  -- 4. 12 lattice-coordinate bounds at the 6 vertices
  have ev_lat_vA : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      -(1 / 3 : ℝ) < lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) vA ∧
      lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) vA < 4 / 3 ∧
      -(4 / 3 : ℝ) < lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) vA ∧
      lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) vA < 1 / 3 := by
    have h0 : lat0 (L1Vec a b h s 0) (L2Vec a b h s 0) vA = 0 := by simp [lat0, det2, vA]
    have h1 : lat1 (L1Vec a b h s 0) (L2Vec a b h s 0) vA = 0 := by simp [lat1, det2, vA]
    exact (eventually_gt_nhdsGT (hlat0_ca continuous_const) (by rw [h0]; norm_num)).and
      ((eventually_lt_nhdsGT (hlat0_ca continuous_const) (by rw [h0]; norm_num)).and
      ((eventually_gt_nhdsGT (hlat1_ca continuous_const) (by rw [h1]; norm_num)).and
       (eventually_lt_nhdsGT (hlat1_ca continuous_const) (by rw [h1]; norm_num))))
  have ev_lat_vB : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      -(1 / 3 : ℝ) < lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (vB a) ∧
      lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (vB a) < 4 / 3 ∧
      -(4 / 3 : ℝ) < lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (vB a) ∧
      lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (vB a) < 1 / 3 := by
    have h0 : lat0 (L1Vec a b h s 0) (L2Vec a b h s 0) (vB a) = (1 - s) / (1 + 3 * s ^ 2) := by
      rw [lat0, det2_L1_L2_zero]
      simp only [det2, L2Vec_zero, vB, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0, ne_of_gt hden0]; ring
    have h1 : lat1 (L1Vec a b h s 0) (L2Vec a b h s 0) (vB a) = -(1 + s) / (1 + 3 * s ^ 2) := by
      rw [lat1, det2_L1_L2_zero]
      simp only [det2, L1Vec_zero, vB, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0, ne_of_gt hden0]; ring
    refine (eventually_gt_nhdsGT (hlat0_ca continuous_const) ?_).and
      ((eventually_lt_nhdsGT (hlat0_ca continuous_const) ?_).and
      ((eventually_gt_nhdsGT (hlat1_ca continuous_const) ?_).and
       (eventually_lt_nhdsGT (hlat1_ca continuous_const) ?_)))
    · rw [h0, lt_div_iff₀ hden0]; nlinarith
    · rw [h0, div_lt_iff₀ hden0]; nlinarith
    · rw [h1, lt_div_iff₀ hden0]; nlinarith
    · rw [h1, div_lt_iff₀ hden0]; nlinarith
  have ev_lat_vC : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      -(1 / 3 : ℝ) < lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (vC b h) ∧
      lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (vC b h) < 4 / 3 ∧
      -(4 / 3 : ℝ) < lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (vC b h) ∧
      lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (vC b h) < 1 / 3 := by
    have h0 : lat0 (L1Vec a b h s 0) (L2Vec a b h s 0) (vC b h) = (1 + s) / (1 + 3 * s ^ 2) := by
      rw [lat0, det2_L1_L2_zero]
      simp only [det2, L2Vec_zero, vB, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0, ne_of_gt hden0]; ring
    have h1 : lat1 (L1Vec a b h s 0) (L2Vec a b h s 0) (vC b h) = (-2 * s) / (1 + 3 * s ^ 2) := by
      rw [lat1, det2_L1_L2_zero]
      simp only [det2, L1Vec_zero, vB, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0, ne_of_gt hden0]; ring
    refine (eventually_gt_nhdsGT (hlat0_ca continuous_const) ?_).and
      ((eventually_lt_nhdsGT (hlat0_ca continuous_const) ?_).and
      ((eventually_gt_nhdsGT (hlat1_ca continuous_const) ?_).and
       (eventually_lt_nhdsGT (hlat1_ca continuous_const) ?_)))
    · rw [h0, lt_div_iff₀ hden0]; nlinarith
    · rw [h0, div_lt_iff₀ hden0]; nlinarith
    · rw [h1, lt_div_iff₀ hden0]; nlinarith
    · rw [h1, div_lt_iff₀ hden0]; nlinarith
  have ev_lat_wA : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      -(1 / 3 : ℝ) < lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ vA + t0Vec a s θ) ∧
      lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ vA + t0Vec a s θ) < 4 / 3 ∧
      -(4 / 3 : ℝ) < lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ vA + t0Vec a s θ) ∧
      lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ vA + t0Vec a s θ) < 1 / 3 := by
    have hf : Continuous (fun θ => e2Iso θ vA + t0Vec a s θ) := (continuous_e2Iso_apply vA).add ht0c
    have h0 : lat0 (L1Vec a b h s 0) (L2Vec a b h s 0) (e2Iso 0 vA + t0Vec a s 0) = (1 - s ^ 2) / (1 + 3 * s ^ 2) := by
      rw [lat0, det2_L1_L2_zero, e2Iso_zero, t0Vec_zero]
      simp only [det2, L2Vec_zero, vA, vB, vC, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0, ne_of_gt hden0]; ring
    have h1 : lat1 (L1Vec a b h s 0) (L2Vec a b h s 0) (e2Iso 0 vA + t0Vec a s 0) = -((1 + s) ^ 2) / (1 + 3 * s ^ 2) := by
      rw [lat1, det2_L1_L2_zero, e2Iso_zero, t0Vec_zero]
      simp only [det2, L1Vec_zero, vA, vB, vC, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0, ne_of_gt hden0]; ring
    refine (eventually_gt_nhdsGT (hlat0_ca hf) ?_).and
      ((eventually_lt_nhdsGT (hlat0_ca hf) ?_).and
      ((eventually_gt_nhdsGT (hlat1_ca hf) ?_).and
       (eventually_lt_nhdsGT (hlat1_ca hf) ?_)))
    · rw [h0, lt_div_iff₀ hden0]; nlinarith
    · rw [h0, div_lt_iff₀ hden0]; nlinarith
    · rw [h1, lt_div_iff₀ hden0]; nlinarith [sq_pos_of_ne_zero (show 3 * s - 1 ≠ 0 by linarith)]
    · rw [h1, div_lt_iff₀ hden0]; nlinarith
  have ev_lat_wB : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      -(1 / 3 : ℝ) < lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ (vB a) + t0Vec a s θ) ∧
      lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ (vB a) + t0Vec a s θ) < 4 / 3 ∧
      -(4 / 3 : ℝ) < lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ (vB a) + t0Vec a s θ) ∧
      lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ (vB a) + t0Vec a s θ) < 1 / 3 := by
    have hf : Continuous (fun θ => e2Iso θ (vB a) + t0Vec a s θ) := (continuous_e2Iso_apply (vB a)).add ht0c
    have h0 : lat0 (L1Vec a b h s 0) (L2Vec a b h s 0) (e2Iso 0 (vB a) + t0Vec a s 0) = (s * (1 - s)) / (1 + 3 * s ^ 2) := by
      rw [lat0, det2_L1_L2_zero, e2Iso_zero, t0Vec_zero]
      simp only [det2, L2Vec_zero, vB, vC, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0, ne_of_gt hden0]; ring
    have h1 : lat1 (L1Vec a b h s 0) (L2Vec a b h s 0) (e2Iso 0 (vB a) + t0Vec a s 0) = (-s * (1 + s)) / (1 + 3 * s ^ 2) := by
      rw [lat1, det2_L1_L2_zero, e2Iso_zero, t0Vec_zero]
      simp only [det2, L1Vec_zero, vB, vC, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0, ne_of_gt hden0]; ring
    refine (eventually_gt_nhdsGT (hlat0_ca hf) ?_).and
      ((eventually_lt_nhdsGT (hlat0_ca hf) ?_).and
      ((eventually_gt_nhdsGT (hlat1_ca hf) ?_).and
       (eventually_lt_nhdsGT (hlat1_ca hf) ?_)))
    · rw [h0, lt_div_iff₀ hden0]; nlinarith
    · rw [h0, div_lt_iff₀ hden0]; nlinarith
    · rw [h1, lt_div_iff₀ hden0]; nlinarith
    · rw [h1, div_lt_iff₀ hden0]; nlinarith
  have ev_lat_wC : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      -(1 / 3 : ℝ) < lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ (vC b h) + t0Vec a s θ) ∧
      lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ (vC b h) + t0Vec a s θ) < 4 / 3 ∧
      -(4 / 3 : ℝ) < lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ (vC b h) + t0Vec a s θ) ∧
      lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) (e2Iso θ (vC b h) + t0Vec a s θ) < 1 / 3 := by
    have hf : Continuous (fun θ => e2Iso θ (vC b h) + t0Vec a s θ) := (continuous_e2Iso_apply (vC b h)).add ht0c
    have h0 : lat0 (L1Vec a b h s 0) (L2Vec a b h s 0) (e2Iso 0 (vC b h) + t0Vec a s 0) = (-s * (1 + s)) / (1 + 3 * s ^ 2) := by
      rw [lat0, det2_L1_L2_zero, e2Iso_zero, t0Vec_zero]
      simp only [det2, L2Vec_zero, vB, vC, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0, ne_of_gt hden0]; ring
    have h1 : lat1 (L1Vec a b h s 0) (L2Vec a b h s 0) (e2Iso 0 (vC b h) + t0Vec a s 0) = (-(1 + s ^ 2)) / (1 + 3 * s ^ 2) := by
      rw [lat1, det2_L1_L2_zero, e2Iso_zero, t0Vec_zero]
      simp only [det2, L1Vec_zero, vB, vC, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
      field_simp [ha0, hh0, ne_of_gt hden0]; ring
    refine (eventually_gt_nhdsGT (hlat0_ca hf) ?_).and
      ((eventually_lt_nhdsGT (hlat0_ca hf) ?_).and
      ((eventually_gt_nhdsGT (hlat1_ca hf) ?_).and
       (eventually_lt_nhdsGT (hlat1_ca hf) ?_)))
    · rw [h0, lt_div_iff₀ hden0]; nlinarith
    · rw [h0, div_lt_iff₀ hden0]; nlinarith
    · rw [h1, lt_div_iff₀ hden0]; nlinarith
    · rw [h1, div_lt_iff₀ hden0]; nlinarith
  -- 5. 4 T1-T1 + 4 T2-T2 finite separations
  have ev_t1_10 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 1 < dlam2 h (L1Vec a b h s θ) := by
    refine eventually_gt_nhdsGT ((continuous_dlam2 h).comp hL1c).continuousAt ?_
    simp only [dlam2, L1Vec_zero, vB, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_one]
    field_simp [hh0]; nlinarith
  have ev_t1_01 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), dlam1 a b h (L2Vec a b h s θ) < -1 := by
    refine eventually_lt_nhdsGT ((continuous_dlam1 a b h).comp hL2c).continuousAt ?_
    simp only [dlam1, L2Vec_zero, vB, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    field_simp [ha0, hh0]; nlinarith [mul_pos ha hh]
  have ev_t1_11 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), dlam1 a b h (L1Vec a b h s θ + L2Vec a b h s θ) < -1 := by
    refine eventually_lt_nhdsGT ((continuous_dlam1 a b h).comp (hL1c.add hL2c)).continuousAt ?_
    simp only [dlam1, L1Vec_zero, L2Vec_zero, vB, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    field_simp [ha0, hh0]; nlinarith [mul_pos ha hh]
  have ev_t1_1m1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), dlam0 a b h (L1Vec a b h s θ - L2Vec a b h s θ) < -1 := by
    refine eventually_lt_nhdsGT ((continuous_dlam0 a b h).comp (hL1c.sub hL2c)).continuousAt ?_
    simp only [dlam0, dlam1, dlam2, L1Vec_zero, L2Vec_zero, vB, vC, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    field_simp [ha0, hh0]; nlinarith [mul_pos ha hh]
  have ev_t2_10 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), dlam2 h (e2Iso (-θ) (L1Vec a b h s θ)) < -1 := by
    refine eventually_lt_nhdsGT ((continuous_dlam2 h).comp (continuous_e2Iso_neg_apply hL1c)).continuousAt ?_
    simp only [neg_zero, e2Iso_zero, dlam2, L1Vec_zero, vB, vC, PiLp.neg_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, mkP_one]
    field_simp [hh0]; nlinarith
  have ev_t2_01 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 1 < dlam1 a b h (e2Iso (-θ) (L2Vec a b h s θ)) := by
    refine eventually_gt_nhdsGT ((continuous_dlam1 a b h).comp (continuous_e2Iso_neg_apply hL2c)).continuousAt ?_
    simp only [neg_zero, e2Iso_zero, dlam1, L2Vec_zero, vB, vC, PiLp.neg_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    field_simp [ha0, hh0]; nlinarith [mul_pos ha hh]
  have ev_t2_11 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 1 < dlam1 a b h (e2Iso (-θ) (L1Vec a b h s θ + L2Vec a b h s θ)) := by
    refine eventually_gt_nhdsGT ((continuous_dlam1 a b h).comp (continuous_e2Iso_neg_apply (hL1c.add hL2c))).continuousAt ?_
    simp only [neg_zero, e2Iso_zero, dlam1, L1Vec_zero, L2Vec_zero, vB, vC, PiLp.neg_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    field_simp [ha0, hh0]; nlinarith [mul_pos ha hh]
  have ev_t2_1m1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 1 < dlam0 a b h (e2Iso (-θ) (L1Vec a b h s θ - L2Vec a b h s θ)) := by
    refine eventually_gt_nhdsGT ((continuous_dlam0 a b h).comp (continuous_e2Iso_neg_apply (hL1c.sub hL2c))).continuousAt ?_
    simp only [neg_zero, e2Iso_zero, dlam0, dlam1, dlam2, L1Vec_zero, L2Vec_zero, vB, vC, PiLp.neg_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    field_simp [ha0, hh0]; nlinarith [mul_pos ha hh]
  -- 6. 6 T1-T2 non-neighbor finite separations (each checks the 3 vertices of T2)
  have mk_t2_ev_gt : ∀ (g : Plane → ℝ), Continuous g →
      ∀ (shift : ℝ → Plane), Continuous shift →
      1 < g (e2Iso 0 vA + t0Vec a s 0 + shift 0) →
      1 < g (e2Iso 0 (vB a) + t0Vec a s 0 + shift 0) →
      1 < g (e2Iso 0 (vC b h) + t0Vec a s 0 + shift 0) →
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
        e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane), 1 < g (V + shift θ) := by
    intro g hg shift hsh hA hB hC
    have eA := eventually_gt_nhdsGT (hg.comp (((continuous_e2Iso_apply vA).add ht0c).add hsh)).continuousAt hA
    have eB := eventually_gt_nhdsGT (hg.comp (((continuous_e2Iso_apply (vB a)).add ht0c).add hsh)).continuousAt hB
    have eC := eventually_gt_nhdsGT (hg.comp (((continuous_e2Iso_apply (vC b h)).add ht0c).add hsh)).continuousAt hC
    filter_upwards [eA, eB, eC] with θ h1 h2 h3 V hV
    simp only [mem_insert_iff, mem_singleton_iff] at hV
    rcases hV with rfl | rfl | rfl <;> assumption
  have mk_t2_ev_lt : ∀ (g : Plane → ℝ), Continuous g →
      ∀ (shift : ℝ → Plane), Continuous shift →
      g (e2Iso 0 vA + t0Vec a s 0 + shift 0) < 0 →
      g (e2Iso 0 (vB a) + t0Vec a s 0 + shift 0) < 0 →
      g (e2Iso 0 (vC b h) + t0Vec a s 0 + shift 0) < 0 →
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
        e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane), g (V + shift θ) < 0 := by
    intro g hg shift hsh hA hB hC
    have eA := eventually_lt_nhdsGT (hg.comp (((continuous_e2Iso_apply vA).add ht0c).add hsh)).continuousAt hA
    have eB := eventually_lt_nhdsGT (hg.comp (((continuous_e2Iso_apply (vB a)).add ht0c).add hsh)).continuousAt hB
    have eC := eventually_lt_nhdsGT (hg.comp (((continuous_e2Iso_apply (vC b h)).add ht0c).add hsh)).continuousAt hC
    filter_upwards [eA, eB, eC] with θ h1 h2 h3 V hV
    simp only [mem_insert_iff, mem_singleton_iff] at hV
    rcases hV with rfl | rfl | rfl <;> assumption
  have ev_t12_m1m1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane), 1 < lam1 a b h (V - L1Vec a b h s θ - L2Vec a b h s θ) := by
    have hev := mk_t2_ev_gt (lam1 a b h) (continuous_lam1 a b h) (fun θ => -(L1Vec a b h s θ) - L2Vec a b h s θ)
      (hL1c.neg.sub hL2c)
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam1, vA, vB, vC, PiLp.add_apply,
            PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
          field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam1, vB, vC, PiLp.add_apply,
            PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
          field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam1, vB, vC, PiLp.add_apply,
            PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
          field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
    filter_upwards [hev] with θ hθ V hV
    have := hθ V hV
    rwa [show V + (-L1Vec a b h s θ - L2Vec a b h s θ) = V - L1Vec a b h s θ - L2Vec a b h s θ by abel] at this
  have ev_t12_m10 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane), lam2 h (V - L1Vec a b h s θ) < 0 := by
    have hev := mk_t2_ev_lt (lam2 h) (continuous_lam2 h) (fun θ => -L1Vec a b h s θ) hL1c.neg
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, lam2, vA, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_one]; field_simp [hh0]; nlinarith)
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, lam2, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_one]; field_simp [hh0]; nlinarith)
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, lam2, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_one]; field_simp [hh0]; nlinarith)
    filter_upwards [hev] with θ hθ V hV
    have := hθ V hV
    rwa [show V + -L1Vec a b h s θ = V - L1Vec a b h s θ by abel] at this
  have ev_t12_m11 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane), lam2 h (V - L1Vec a b h s θ + L2Vec a b h s θ) < 0 := by
    have hev := mk_t2_ev_lt (lam2 h) (continuous_lam2 h) (fun θ => -L1Vec a b h s θ + L2Vec a b h s θ)
      (hL1c.neg.add hL2c)
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam2, vA, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_one]; field_simp [hh0]; nlinarith)
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam2, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_one]; field_simp [hh0]; nlinarith)
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam2, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_one]; field_simp [hh0]; nlinarith)
    filter_upwards [hev] with θ hθ V hV
    have := hθ V hV
    rwa [show V + (-L1Vec a b h s θ + L2Vec a b h s θ) = V - L1Vec a b h s θ + L2Vec a b h s θ by abel] at this
  have ev_t12_0m1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane), 1 < lam1 a b h (V - L2Vec a b h s θ) := by
    have hev := mk_t2_ev_gt (lam1 a b h) (continuous_lam1 a b h) (fun θ => -L2Vec a b h s θ) hL2c.neg
      (by simp only [e2Iso_zero, t0Vec_zero, L2Vec_zero, lam1, vA, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
      (by simp only [e2Iso_zero, t0Vec_zero, L2Vec_zero, lam1, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
      (by simp only [e2Iso_zero, t0Vec_zero, L2Vec_zero, lam1, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
    filter_upwards [hev] with θ hθ V hV
    have := hθ V hV
    rwa [show V + -L2Vec a b h s θ = V - L2Vec a b h s θ by abel] at this
  have ev_t12_1m1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane), lam0 a b h (V + L1Vec a b h s θ - L2Vec a b h s θ) < 0 := by
    have hev := mk_t2_ev_lt (lam0 a b h) (continuous_lam0 a b h) (fun θ => L1Vec a b h s θ - L2Vec a b h s θ)
      (hL1c.sub hL2c)
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam0, lam1, lam2, vA, vB, vC,
            PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
          field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam0, lam1, lam2, vB, vC,
            PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
          field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam0, lam1, lam2, vB, vC,
            PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
          field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
    filter_upwards [hev] with θ hθ V hV
    have := hθ V hV
    rwa [show V + (L1Vec a b h s θ - L2Vec a b h s θ) = V + L1Vec a b h s θ - L2Vec a b h s θ by abel] at this
  have ev_t12_11 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ V ∈ ({e2Iso θ vA + t0Vec a s θ, e2Iso θ (vB a) + t0Vec a s θ,
      e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane), lam1 a b h (V + L1Vec a b h s θ + L2Vec a b h s θ) < 0 := by
    have hev := mk_t2_ev_lt (lam1 a b h) (continuous_lam1 a b h) (fun θ => L1Vec a b h s θ + L2Vec a b h s θ)
      (hL1c.add hL2c)
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam1, vA, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam1, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
      (by simp only [e2Iso_zero, t0Vec_zero, L1Vec_zero, L2Vec_zero, lam1, vB, vC, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]; field_simp [ha0, hh0]; nlinarith [mul_pos ha hh])
    filter_upwards [hev] with θ hθ V hV
    have := hθ V hV
    rwa [show V + (L1Vec a b h s θ + L2Vec a b h s θ) = V + L1Vec a b h s θ + L2Vec a b h s θ by abel] at this
  -- Combine all finitely many Eventually properties on 𝓝[>] 0
  have hall : ∀ᶠ θ in 𝓝[>] (0 : ℝ), GoodParams a b h s θ ρ_real := by
    filter_upwards [ev_sin, ev_det, ev_dens, ev_0C, ev_1A, ev_2B,
      ev_lat_vA, ev_lat_vB, ev_lat_vC, ev_lat_wA, ev_lat_wB, ev_lat_wC,
      ev_t1_10, ev_t1_01, ev_t1_11, ev_t1_1m1,
      ev_t2_10, ev_t2_01, ev_t2_11, ev_t2_1m1,
      ev_t12_m1m1, ev_t12_m10, ev_t12_m11, ev_t12_0m1, ev_t12_1m1, ev_t12_11] with
      θ hsin hdet hdens h0C h1A h2B
      lvA lvB lvC lwA lwB lwC
      t1_10 t1_01 t1_11 t1_1m1
      t2_10 t2_01 t2_11 t2_1m1
      t12_m1m1 t12_m10 t12_m11 t12_0m1 t12_1m1 t12_11
    refine ⟨hsin, hdet, hdens, h0C, h1A, h2B, ?_, ?_, ?_, ?_,
      t1_10, t1_01, t1_11, t1_1m1, t2_10, t2_01, t2_11, t2_1m1,
      t12_m1m1, t12_m10, t12_m11, t12_0m1, t12_1m1, t12_11⟩
    · intro p hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lvA.1
      · exact lvB.1
      · exact lvC.1
      · exact lwA.1
      · exact lwB.1
      · exact lwC.1
    · intro p hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lvA.2.1
      · exact lvB.2.1
      · exact lvC.2.1
      · exact lwA.2.1
      · exact lwB.2.1
      · exact lwC.2.1
    · intro p hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lvA.2.2.1
      · exact lvB.2.2.1
      · exact lvC.2.2.1
      · exact lwA.2.2.1
      · exact lwB.2.2.1
      · exact lwC.2.2.1
    · intro p hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lvA.2.2.2
      · exact lvB.2.2.2
      · exact lvC.2.2.2
      · exact lwA.2.2.2
      · exact lwB.2.2.2
      · exact lwC.2.2.2
  exact hall.exists

/-! ## Module 4b: Global packing definitions and IsConstrainedRigidPacking proof -/

noncomputable def tile1 (a b h s θ : ℝ) (m n : ℤ) : Set Plane :=
  (fun x => x + (m : ℝ) • L1Vec a b h s θ + (n : ℝ) • L2Vec a b h s θ) '' stdTri a b h

noncomputable def tile2 (a b h s θ : ℝ) (m n : ℤ) : Set Plane :=
  (fun x => e2Iso θ x + t0Vec a s θ + (m : ℝ) • L1Vec a b h s θ + (n : ℝ) • L2Vec a b h s θ) '' stdTri a b h

def packingSet (a b h s θ : ℝ) : Set (Set Plane) :=
  {S | (∃ m n : ℤ, S = tile1 a b h s θ m n) ∨ (∃ m n : ℤ, S = tile2 a b h s θ m n)}

lemma mem_stdTri_lam_le_one {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) {p : Plane}
    (hp : p ∈ stdTri a b h) :
    lam0 a b h p ≤ 1 ∧ lam1 a b h p ≤ 1 ∧ lam2 h p ≤ 1 := by
  have ⟨h0, h1, h2⟩ := (mem_stdTri_iff ha hh p).mp hp
  have hsum : lam0 a b h p + lam1 a b h p + lam2 h p = 1 := by simp [lam0]; ring
  exact ⟨by linarith, by linarith, by linarith⟩

lemma lat_bounds_on_T1_T2 {a b h s θ ρ_real : ℝ} (hp : GoodParams a b h s θ ρ_real) :
    (∀ p ∈ stdTri a b h,
      -(1 / 3 : ℝ) < lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) p ∧
      lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) p < 4 / 3 ∧
      -(4 / 3 : ℝ) < lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) p ∧
      lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) p < 1 / 3) ∧
    (∀ p ∈ (fun x => e2Iso θ x + t0Vec a s θ) '' stdTri a b h,
      -(1 / 3 : ℝ) < lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) p ∧
      lat0 (L1Vec a b h s θ) (L2Vec a b h s θ) p < 4 / 3 ∧
      -(4 / 3 : ℝ) < lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) p ∧
      lat1 (L1Vec a b h s θ) (L2Vec a b h s θ) p < 1 / 3) := by
  let L1 := L1Vec a b h s θ
  let L2 := L2Vec a b h s θ
  constructor
  · intro p hmem
    refine ⟨convexHull_gt_of_vertices (lat0_affine L1 L2) (hp.hlat0_lo vA (by simp))
              (hp.hlat0_lo (vB a) (by simp)) (hp.hlat0_lo (vC b h) (by simp)) p hmem,
            convexHull_lt_of_vertices (lat0_affine L1 L2) (hp.hlat0_hi vA (by simp))
              (hp.hlat0_hi (vB a) (by simp)) (hp.hlat0_hi (vC b h) (by simp)) p hmem,
            convexHull_gt_of_vertices (lat1_affine L1 L2) (hp.hlat1_lo vA (by simp))
              (hp.hlat1_lo (vB a) (by simp)) (hp.hlat1_lo (vC b h) (by simp)) p hmem,
            convexHull_lt_of_vertices (lat1_affine L1 L2) (hp.hlat1_hi vA (by simp))
              (hp.hlat1_hi (vB a) (by simp)) (hp.hlat1_hi (vC b h) (by simp)) p hmem⟩
  · intro p hmem
    rw [image_e2_add_stdTri] at hmem
    refine ⟨convexHull_gt_of_vertices (lat0_affine L1 L2) (hp.hlat0_lo _ (by simp))
              (hp.hlat0_lo _ (by simp)) (hp.hlat0_lo _ (by simp)) p hmem,
            convexHull_lt_of_vertices (lat0_affine L1 L2) (hp.hlat0_hi _ (by simp))
              (hp.hlat0_hi _ (by simp)) (hp.hlat0_hi _ (by simp)) p hmem,
            convexHull_gt_of_vertices (lat1_affine L1 L2) (hp.hlat1_lo _ (by simp))
              (hp.hlat1_lo _ (by simp)) (hp.hlat1_lo _ (by simp)) p hmem,
            convexHull_lt_of_vertices (lat1_affine L1 L2) (hp.hlat1_hi _ (by simp))
              (hp.hlat1_hi _ (by simp)) (hp.hlat1_hi _ (by simp)) p hmem⟩

lemma int_abs_le_one_of_lt_five_thirds {k : ℤ} (h1 : -(5 / 3 : ℝ) < (k : ℝ)) (h2 : (k : ℝ) < 5 / 3) :
    k = -1 ∨ k = 0 ∨ k = 1 := by
  have hk1 : -2 < k := by
    have : (-2 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  have hk2 : k < 2 := by
    have : (k : ℝ) < (2 : ℝ) := by linarith
    exact_mod_cast this
  omega

lemma disjoint_tile1_zero {a b h s θ ρ_real : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hp : GoodParams a b h s θ ρ_real) {m n : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0) :
    Disjoint (tile1 a b h s θ 0 0) (tile1 a b h s θ m n) := by
  let L1 := L1Vec a b h s θ
  let L2 := L2Vec a b h s θ
  have hdet_ne : det2 L1 L2 ≠ 0 := ne_of_gt hp.hdet
  have hlat1 := (lat_bounds_on_T1_T2 hp).1
  rw [Set.disjoint_left]
  intro p hp0 hpmn
  rcases hp0 with ⟨q0, hq0, rfl⟩
  rcases hpmn with ⟨q1, hq1, heq⟩
  simp only [Int.cast_zero, zero_smul, add_zero] at heq
  have hq0_lat := hlat1 q0 hq0
  have hq1_lat := hlat1 q1 hq1
  have hm_eq : lat0 L1 L2 q0 = lat0 L1 L2 q1 + (m : ℝ) := by
    rw [← heq, lat0_shift hdet_ne]
  have hn_eq : lat1 L1 L2 q0 = lat1 L1 L2 q1 + (n : ℝ) := by
    rw [← heq, lat1_shift hdet_ne]
  have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 :=
    int_abs_le_one_of_lt_five_thirds (by linarith) (by linarith)
  have hn_cases : n = -1 ∨ n = 0 ∨ n = 1 :=
    int_abs_le_one_of_lt_five_thirds (by linarith) (by linarith)
  have hq0_l := (mem_stdTri_iff ha hh q0).mp hq0
  have hq0_u := mem_stdTri_lam_le_one ha hh hq0
  have hq1_l := (mem_stdTri_iff ha hh q1).mp hq1
  have hq1_u := mem_stdTri_lam_le_one ha hh hq1
  rcases hm_cases with rfl | rfl | rfl <;> rcases hn_cases with rfl | rfl | rfl
  · -- (-1, -1): q0 = q1 - L1 - L2 -> q1 = q0 + (L1 + L2)
    have hq1_eq : q1 = q0 + (L1 + L2) := by
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul] at heq
      rw [← heq]; abel
    have := congr_arg (lam1 a b h) hq1_eq
    rw [lam1_add] at this
    linarith [hp.ht1_11]
  · -- (-1, 0): q1 = q0 + L1
    have hq1_eq : q1 = q0 + L1 := by
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_smul, one_smul, zero_smul, add_zero] at heq
      rw [← heq]; abel
    have := congr_arg (lam2 h) hq1_eq
    rw [lam2_add] at this
    linarith [hp.ht1_10]
  · -- (-1, 1): q1 = q0 + (L1 - L2)
    have hq1_eq : q1 = q0 + (L1 - L2) := by
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul] at heq
      rw [← heq]; abel
    have := congr_arg (lam0 a b h) hq1_eq
    rw [lam0_add] at this
    linarith [hp.ht1_1m1]
  · -- (0, -1): q1 = q0 + L2
    have hq1_eq : q1 = q0 + L2 := by
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_smul, one_smul, zero_smul, add_zero] at heq
      rw [← heq]; abel
    have := congr_arg (lam1 a b h) hq1_eq
    rw [lam1_add] at this
    linarith [hp.ht1_01]
  · -- (0, 0): impossible
    simp at hmn
  · -- (0, 1): q0 = q1 + L2
    have hq0_eq : q0 = q1 + L2 := by
      simp only [Int.cast_zero, Int.cast_one, zero_smul, one_smul, add_zero] at heq
      exact heq.symm
    have := congr_arg (lam1 a b h) hq0_eq
    rw [lam1_add] at this
    linarith [hp.ht1_01]
  · -- (1, -1): q0 = q1 + (L1 - L2)
    have hq0_eq : q0 = q1 + (L1 - L2) := by
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul] at heq
      rw [← heq]; abel
    have := congr_arg (lam0 a b h) hq0_eq
    rw [lam0_add] at this
    linarith [hp.ht1_1m1]
  · -- (1, 0): q0 = q1 + L1
    have hq0_eq : q0 = q1 + L1 := by
      simp only [Int.cast_zero, Int.cast_one, zero_smul, one_smul, add_zero] at heq
      exact heq.symm
    have := congr_arg (lam2 h) hq0_eq
    rw [lam2_add] at this
    linarith [hp.ht1_10]
  · -- (1, 1): q0 = q1 + (L1 + L2)
    have hq0_eq : q0 = q1 + (L1 + L2) := by
      simp only [Int.cast_one, one_smul] at heq
      rw [← heq]; abel
    have := congr_arg (lam1 a b h) hq0_eq
    rw [lam1_add] at this
    linarith [hp.ht1_11]

lemma disjoint_tile2_zero {a b h s θ ρ_real : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hp : GoodParams a b h s θ ρ_real) {m n : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0) :
    Disjoint (tile2 a b h s θ 0 0) (tile2 a b h s θ m n) := by
  let L1 := L1Vec a b h s θ
  let L2 := L2Vec a b h s θ
  have hdet_ne : det2 L1 L2 ≠ 0 := ne_of_gt hp.hdet
  have hlat2 := (lat_bounds_on_T1_T2 hp).2
  rw [Set.disjoint_left]
  intro p hp0 hpmn
  rcases hp0 with ⟨q0, hq0, rfl⟩
  rcases hpmn with ⟨q1, hq1, heq⟩
  simp only [Int.cast_zero, zero_smul, add_zero] at heq
  have hp0_lat := hlat2 (e2Iso θ q0 + t0Vec a s θ) ⟨q0, hq0, rfl⟩
  have hp1_lat := hlat2 (e2Iso θ q1 + t0Vec a s θ) ⟨q1, hq1, rfl⟩
  have hm_eq : lat0 L1 L2 (e2Iso θ q0 + t0Vec a s θ) = lat0 L1 L2 (e2Iso θ q1 + t0Vec a s θ) + (m : ℝ) := by
    rw [← heq, lat0_shift hdet_ne]
  have hn_eq : lat1 L1 L2 (e2Iso θ q0 + t0Vec a s θ) = lat1 L1 L2 (e2Iso θ q1 + t0Vec a s θ) + (n : ℝ) := by
    rw [← heq, lat1_shift hdet_ne]
  have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 :=
    int_abs_le_one_of_lt_five_thirds (by linarith) (by linarith)
  have hn_cases : n = -1 ∨ n = 0 ∨ n = 1 :=
    int_abs_le_one_of_lt_five_thirds (by linarith) (by linarith)
  have hq0_l := (mem_stdTri_iff ha hh q0).mp hq0
  have hq0_u := mem_stdTri_lam_le_one ha hh hq0
  have hq1_l := (mem_stdTri_iff ha hh q1).mp hq1
  have hq1_u := mem_stdTri_lam_le_one ha hh hq1
  -- Cancel t0 and apply e2Iso (-θ)
  have heq_sub : e2Iso θ q0 = e2Iso θ q1 + ((m : ℝ) • L1 + (n : ℝ) • L2) := by
    have h1 : e2Iso θ q1 + t0Vec a s θ + (m : ℝ) • L1 + (n : ℝ) • L2 =
        (e2Iso θ q1 + ((m : ℝ) • L1 + (n : ℝ) • L2)) + t0Vec a s θ := by abel
    rw [h1] at heq
    exact (add_right_cancel heq).symm
  have hq_rel : q0 = q1 + e2Iso (-θ) ((m : ℝ) • L1 + (n : ℝ) • L2) := by
    have := congr_arg (e2Iso (-θ)) heq_sub
    rw [e2Iso_neg_comp, e2Iso_linear_add, e2Iso_neg_comp] at this
    exact this
  rcases hm_cases with rfl | rfl | rfl <;> rcases hn_cases with rfl | rfl | rfl
  · -- (-1, -1): q1 = q0 + e2Iso (-θ) (L1 + L2)
    have h1 : q1 = q0 + e2Iso (-θ) (L1 + L2) := by
      have hneg : e2Iso (-θ) ((-1 : ℝ) • L1 + (-1 : ℝ) • L2) = -e2Iso (-θ) (L1 + L2) := by
        apply plane_ext <;> simp <;> ring
      simp only [Int.cast_neg, Int.cast_one] at hq_rel
      rw [hneg] at hq_rel
      rw [hq_rel]; abel
    have := congr_arg (lam1 a b h) h1
    rw [lam1_add] at this
    linarith [hp.ht2_11]
  · -- (-1, 0): q1 = q0 + e2Iso (-θ) L1
    have h1 : q1 = q0 + e2Iso (-θ) L1 := by
      have hneg : e2Iso (-θ) ((-1 : ℝ) • L1 + (0 : ℝ) • L2) = -e2Iso (-θ) L1 := by
        apply plane_ext <;> simp <;> ring
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hq_rel
      rw [hneg] at hq_rel
      rw [hq_rel]; abel
    have := congr_arg (lam2 h) h1
    rw [lam2_add] at this
    linarith [hp.ht2_10]
  · -- (-1, 1): q1 = q0 + e2Iso (-θ) (L1 - L2)
    have h1 : q1 = q0 + e2Iso (-θ) (L1 - L2) := by
      have hneg : e2Iso (-θ) ((-1 : ℝ) • L1 + (1 : ℝ) • L2) = -e2Iso (-θ) (L1 - L2) := by
        apply plane_ext <;> simp <;> ring
      simp only [Int.cast_neg, Int.cast_one] at hq_rel
      rw [hneg] at hq_rel
      rw [hq_rel]; abel
    have := congr_arg (lam0 a b h) h1
    rw [lam0_add] at this
    linarith [hp.ht2_1m1]
  · -- (0, -1): q1 = q0 + e2Iso (-θ) L2
    have h1 : q1 = q0 + e2Iso (-θ) L2 := by
      have hneg : e2Iso (-θ) ((0 : ℝ) • L1 + (-1 : ℝ) • L2) = -e2Iso (-θ) L2 := by
        apply plane_ext <;> simp <;> ring
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hq_rel
      rw [hneg] at hq_rel
      rw [hq_rel]; abel
    have := congr_arg (lam1 a b h) h1
    rw [lam1_add] at this
    linarith [hp.ht2_01]
  · simp at hmn
  · -- (0, 1): q0 = q1 + e2Iso (-θ) L2
    simp only [Int.cast_zero, Int.cast_one, zero_smul, one_smul, zero_add] at hq_rel
    have := congr_arg (lam1 a b h) hq_rel
    rw [lam1_add] at this
    linarith [hp.ht2_01]
  · -- (1, -1): q0 = q1 + e2Iso (-θ) (L1 - L2)
    have h1 : q0 = q1 + e2Iso (-θ) (L1 - L2) := by
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul] at hq_rel
      rwa [show L1 + -L2 = L1 - L2 by abel] at hq_rel
    have := congr_arg (lam0 a b h) h1
    rw [lam0_add] at this
    linarith [hp.ht2_1m1]
  · -- (1, 0): q0 = q1 + e2Iso (-θ) L1
    simp only [Int.cast_zero, Int.cast_one, zero_smul, one_smul, add_zero] at hq_rel
    have := congr_arg (lam2 h) hq_rel
    rw [lam2_add] at this
    linarith [hp.ht2_10]
  · -- (1, 1): q0 = q1 + e2Iso (-θ) (L1 + L2)
    simp only [Int.cast_one, one_smul] at hq_rel
    have := congr_arg (lam1 a b h) hq_rel
    rw [lam1_add] at this
    linarith [hp.ht2_11]

lemma tile1_vs_tile2_zero {a b h s θ ρ_real : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hp : GoodParams a b h s θ ρ_real) (m n : ℤ) :
    Disjoint (interior (tile1 a b h s θ 0 0)) (interior (tile2 a b h s θ m n)) ∧
    (tile1 a b h s θ 0 0 ∩ tile2 a b h s θ m n).Subsingleton := by
  let L1 := L1Vec a b h s θ
  let L2 := L2Vec a b h s θ
  have hdet_ne : det2 L1 L2 ≠ 0 := ne_of_gt hp.hdet
  have hlat1 := (lat_bounds_on_T1_T2 hp).1
  have hlat2 := (lat_bounds_on_T1_T2 hp).2
  have ht1_eq : tile1 a b h s θ 0 0 = stdTri a b h := by
    ext p; simp [tile1]
  -- Helper: if tile1 0 0 and tile2 m n are disjoint, both conclusions follow
  have of_disjoint : Disjoint (tile1 a b h s θ 0 0) (tile2 a b h s θ m n) →
      Disjoint (interior (tile1 a b h s θ 0 0)) (interior (tile2 a b h s θ m n)) ∧
      (tile1 a b h s θ 0 0 ∩ tile2 a b h s θ m n).Subsingleton := by
    intro hdisj
    refine ⟨hdisj.mono interior_subset interior_subset, ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj]
    exact subsingleton_empty
  -- First check if |m| ≤ 1 and |n| ≤ 1; otherwise disjoint
  by_cases hbox : (m = -1 ∨ m = 0 ∨ m = 1) ∧ (n = -1 ∨ n = 0 ∨ n = 1)
  · rcases hbox with ⟨hm_cases, hn_cases⟩
    rcases hm_cases with rfl | rfl | rfl <;> rcases hn_cases with rfl | rfl | rfl
    · -- (-1, -1): lam1 > 1 on tile2
      apply of_disjoint; rw [Set.disjoint_left, ht1_eq]; intro p hp1 hp2
      have hle := (mem_stdTri_lam_le_one ha hh hp1).2.1
      have hmem2 : p ∈ (fun x => e2Iso θ x + (t0Vec a s θ - L1 - L2)) '' stdTri a b h := by
        rcases hp2 with ⟨q, hq, rfl⟩
        refine ⟨q, hq, ?_⟩
        simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul]; abel
      rw [image_e2_add_stdTri] at hmem2
      have hgt : 1 < lam1 a b h p := by
        refine convexHull_gt_of_vertices (lam1_affine a b h) ?_ ?_ ?_ p hmem2
        · have := hp.ht12_m1m1 (e2Iso θ vA + t0Vec a s θ) (Or.inl rfl)
          rwa [show e2Iso θ vA + (t0Vec a s θ - L1 - L2) = e2Iso θ vA + t0Vec a s θ - L1 - L2 by abel]
        · have := hp.ht12_m1m1 (e2Iso θ (vB a) + t0Vec a s θ) (Or.inr (Or.inl rfl))
          rwa [show e2Iso θ (vB a) + (t0Vec a s θ - L1 - L2) = e2Iso θ (vB a) + t0Vec a s θ - L1 - L2 by abel]
        · have := hp.ht12_m1m1 (e2Iso θ (vC b h) + t0Vec a s θ) (Or.inr (Or.inr rfl))
          rwa [show e2Iso θ (vC b h) + (t0Vec a s θ - L1 - L2) = e2Iso θ (vC b h) + t0Vec a s θ - L1 - L2 by abel]
      linarith
    · -- (-1, 0): lam2 < 0 on tile2
      apply of_disjoint; rw [Set.disjoint_left, ht1_eq]; intro p hp1 hp2
      have hge := ((mem_stdTri_iff ha hh p).mp hp1).2.2
      have hmem2 : p ∈ (fun x => e2Iso θ x + (t0Vec a s θ - L1)) '' stdTri a b h := by
        rcases hp2 with ⟨q, hq, rfl⟩
        refine ⟨q, hq, ?_⟩
        simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_smul, one_smul, zero_smul, add_zero]; abel
      rw [image_e2_add_stdTri] at hmem2
      have hlt : lam2 h p < 0 := by
        refine convexHull_lt_of_vertices (lam2_affine h) ?_ ?_ ?_ p hmem2
        · have := hp.ht12_m10 (e2Iso θ vA + t0Vec a s θ) (Or.inl rfl)
          rwa [show e2Iso θ vA + (t0Vec a s θ - L1) = e2Iso θ vA + t0Vec a s θ - L1 by abel]
        · have := hp.ht12_m10 (e2Iso θ (vB a) + t0Vec a s θ) (Or.inr (Or.inl rfl))
          rwa [show e2Iso θ (vB a) + (t0Vec a s θ - L1) = e2Iso θ (vB a) + t0Vec a s θ - L1 by abel]
        · have := hp.ht12_m10 (e2Iso θ (vC b h) + t0Vec a s θ) (Or.inr (Or.inr rfl))
          rwa [show e2Iso θ (vC b h) + (t0Vec a s θ - L1) = e2Iso θ (vC b h) + t0Vec a s θ - L1 by abel]
      linarith
    · -- (-1, 1): lam2 < 0 on tile2
      apply of_disjoint; rw [Set.disjoint_left, ht1_eq]; intro p hp1 hp2
      have hge := ((mem_stdTri_iff ha hh p).mp hp1).2.2
      have hmem2 : p ∈ (fun x => e2Iso θ x + (t0Vec a s θ - L1 + L2)) '' stdTri a b h := by
        rcases hp2 with ⟨q, hq, rfl⟩
        refine ⟨q, hq, ?_⟩
        simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul]; abel
      rw [image_e2_add_stdTri] at hmem2
      have hlt : lam2 h p < 0 := by
        refine convexHull_lt_of_vertices (lam2_affine h) ?_ ?_ ?_ p hmem2
        · have := hp.ht12_m11 (e2Iso θ vA + t0Vec a s θ) (Or.inl rfl)
          rwa [show e2Iso θ vA + (t0Vec a s θ - L1 + L2) = e2Iso θ vA + t0Vec a s θ - L1 + L2 by abel]
        · have := hp.ht12_m11 (e2Iso θ (vB a) + t0Vec a s θ) (Or.inr (Or.inl rfl))
          rwa [show e2Iso θ (vB a) + (t0Vec a s θ - L1 + L2) = e2Iso θ (vB a) + t0Vec a s θ - L1 + L2 by abel]
        · have := hp.ht12_m11 (e2Iso θ (vC b h) + t0Vec a s θ) (Or.inr (Or.inr rfl))
          rwa [show e2Iso θ (vC b h) + (t0Vec a s θ - L1 + L2) = e2Iso θ (vC b h) + t0Vec a s θ - L1 + L2 by abel]
      linarith
    · -- (0, -1): lam1 > 1 on tile2
      apply of_disjoint; rw [Set.disjoint_left, ht1_eq]; intro p hp1 hp2
      have hle := (mem_stdTri_lam_le_one ha hh hp1).2.1
      have hmem2 : p ∈ (fun x => e2Iso θ x + (t0Vec a s θ - L2)) '' stdTri a b h := by
        rcases hp2 with ⟨q, hq, rfl⟩
        refine ⟨q, hq, ?_⟩
        simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_smul, one_smul, zero_smul, add_zero]; abel
      rw [image_e2_add_stdTri] at hmem2
      have hgt : 1 < lam1 a b h p := by
        refine convexHull_gt_of_vertices (lam1_affine a b h) ?_ ?_ ?_ p hmem2
        · have := hp.ht12_0m1 (e2Iso θ vA + t0Vec a s θ) (Or.inl rfl)
          rwa [show e2Iso θ vA + (t0Vec a s θ - L2) = e2Iso θ vA + t0Vec a s θ - L2 by abel]
        · have := hp.ht12_0m1 (e2Iso θ (vB a) + t0Vec a s θ) (Or.inr (Or.inl rfl))
          rwa [show e2Iso θ (vB a) + (t0Vec a s θ - L2) = e2Iso θ (vB a) + t0Vec a s θ - L2 by abel]
        · have := hp.ht12_0m1 (e2Iso θ (vC b h) + t0Vec a s θ) (Or.inr (Or.inr rfl))
          rwa [show e2Iso θ (vC b h) + (t0Vec a s θ - L2) = e2Iso θ (vC b h) + t0Vec a s θ - L2 by abel]
      linarith
    · -- (0, 0): Touching neighbor N0! Separated by lam2
      have ht2_eq : tile2 a b h s θ 0 0 =
          convexHull ℝ ({e2Iso θ (vB a) + t0Vec a s θ, e2Iso θ vA + t0Vec a s θ,
            e2Iso θ (vC b h) + t0Vec a s θ} : Set Plane) := by
        have h1 : tile2 a b h s θ 0 0 = (fun x => e2Iso θ x + t0Vec a s θ) '' stdTri a b h := by
          ext p; simp [tile2]
        rw [h1, image_e2_add_stdTri]
        congr 1; ext q; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      have hsep := convexHull_le_zero_and_eq_zero_of_vertices (lam2_affine h)
        (lam2_touch0_vB a h s θ) (lam2_touch0_vA (s := s) ha hh hp.hsin) hp.h0C
      constructor
      · rw [Set.disjoint_left, ht1_eq]; intro p hp1 hp2
        have hpos := ((mem_interior_stdTri_iff ha hh p).mp hp1).2.2
        have hle := (hsep p (by rw [← ht2_eq]; exact interior_subset hp2)).1
        linarith
      · intro p hp_in q hq_in
        rw [ht1_eq] at hp_in hq_in
        have hp_le := hsep p (by rw [← ht2_eq]; exact hp_in.2)
        have hq_le := hsep q (by rw [← ht2_eq]; exact hq_in.2)
        have hp_ge := ((mem_stdTri_iff ha hh p).mp hp_in.1).2.2
        have hq_ge := ((mem_stdTri_iff ha hh q).mp hq_in.1).2.2
        rw [hp_le.2 (le_antisymm hp_le.1 hp_ge), hq_le.2 (le_antisymm hq_le.1 hq_ge)]
    · -- (0, 1): Touching neighbor N2! t0 + L2 = t2, separated by lam1
      have ht2_eq : tile2 a b h s θ 0 1 =
          convexHull ℝ ({e2Iso θ vA + t2Vec b h s, e2Iso θ (vB a) + t2Vec b h s,
            e2Iso θ (vC b h) + t2Vec b h s} : Set Plane) := by
        have h1 : tile2 a b h s θ 0 1 = (fun x => e2Iso θ x + t2Vec b h s) '' stdTri a b h := by
          ext p; simp only [tile2, mem_image, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
            add_zero, L2Vec]
          constructor <;> rintro ⟨q, hq, rfl⟩ <;> refine ⟨q, hq, ?_⟩ <;> abel
        rw [h1, image_e2_add_stdTri]
      have hsep := convexHull_le_zero_and_eq_zero_of_vertices (lam1_affine a b h)
        (lam1_touch2_vA ha hh s θ) hp.h2B (lam1_touch2_vC (s := s) ha hh hp.hsin)
      constructor
      · rw [Set.disjoint_left, ht1_eq]; intro p hp1 hp2
        have hpos := ((mem_interior_stdTri_iff ha hh p).mp hp1).2.1
        have hle := (hsep p (by rw [← ht2_eq]; exact interior_subset hp2)).1
        linarith
      · intro p hp_in q hq_in
        rw [ht1_eq] at hp_in hq_in
        have hp_le := hsep p (by rw [← ht2_eq]; exact hp_in.2)
        have hq_le := hsep q (by rw [← ht2_eq]; exact hq_in.2)
        have hp_ge := ((mem_stdTri_iff ha hh p).mp hp_in.1).2.1
        have hq_ge := ((mem_stdTri_iff ha hh q).mp hq_in.1).2.1
        rw [hp_le.2 (le_antisymm hp_le.1 hp_ge), hq_le.2 (le_antisymm hq_le.1 hq_ge)]
    · -- (1, -1): lam0 < 0 on tile2
      apply of_disjoint; rw [Set.disjoint_left, ht1_eq]; intro p hp1 hp2
      have hge := ((mem_stdTri_iff ha hh p).mp hp1).1
      have hmem2 : p ∈ (fun x => e2Iso θ x + (t0Vec a s θ + L1 - L2)) '' stdTri a b h := by
        rcases hp2 with ⟨q, hq, rfl⟩
        refine ⟨q, hq, ?_⟩
        simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul]; abel
      rw [image_e2_add_stdTri] at hmem2
      have hlt : lam0 a b h p < 0 := by
        refine convexHull_lt_of_vertices (lam0_affine a b h) ?_ ?_ ?_ p hmem2
        · have := hp.ht12_1m1 (e2Iso θ vA + t0Vec a s θ) (Or.inl rfl)
          rwa [show e2Iso θ vA + (t0Vec a s θ + L1 - L2) = e2Iso θ vA + t0Vec a s θ + L1 - L2 by abel]
        · have := hp.ht12_1m1 (e2Iso θ (vB a) + t0Vec a s θ) (Or.inr (Or.inl rfl))
          rwa [show e2Iso θ (vB a) + (t0Vec a s θ + L1 - L2) = e2Iso θ (vB a) + t0Vec a s θ + L1 - L2 by abel]
        · have := hp.ht12_1m1 (e2Iso θ (vC b h) + t0Vec a s θ) (Or.inr (Or.inr rfl))
          rwa [show e2Iso θ (vC b h) + (t0Vec a s θ + L1 - L2) = e2Iso θ (vC b h) + t0Vec a s θ + L1 - L2 by abel]
      linarith
    · -- (1, 0): Touching neighbor N1! t0 + L1 = t1, separated by lam0
      have ht2_eq : tile2 a b h s θ 1 0 =
          convexHull ℝ ({e2Iso θ (vC b h) + t1Vec a b h s θ, e2Iso θ vA + t1Vec a b h s θ,
            e2Iso θ (vB a) + t1Vec a b h s θ} : Set Plane) := by
        have h1 : tile2 a b h s θ 1 0 = (fun x => e2Iso θ x + t1Vec a b h s θ) '' stdTri a b h := by
          ext p; simp only [tile2, mem_image, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
            add_zero, L1Vec]
          constructor <;> rintro ⟨q, hq, rfl⟩ <;> refine ⟨q, hq, ?_⟩ <;> abel
        rw [h1, image_e2_add_stdTri]
        congr 1; ext q; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      have hsep := convexHull_le_zero_and_eq_zero_of_vertices (lam0_affine a b h)
        (lam0_touch1_vC ha hh s θ) hp.h1A (lam0_touch1_vB (s := s) ha hh hp.hsin)
      constructor
      · rw [Set.disjoint_left, ht1_eq]; intro p hp1 hp2
        have hpos := ((mem_interior_stdTri_iff ha hh p).mp hp1).1
        have hle := (hsep p (by rw [← ht2_eq]; exact interior_subset hp2)).1
        linarith
      · intro p hp_in q hq_in
        rw [ht1_eq] at hp_in hq_in
        have hp_le := hsep p (by rw [← ht2_eq]; exact hp_in.2)
        have hq_le := hsep q (by rw [← ht2_eq]; exact hq_in.2)
        have hp_ge := ((mem_stdTri_iff ha hh p).mp hp_in.1).1
        have hq_ge := ((mem_stdTri_iff ha hh q).mp hq_in.1).1
        rw [hp_le.2 (le_antisymm hp_le.1 hp_ge), hq_le.2 (le_antisymm hq_le.1 hq_ge)]
    · -- (1, 1): lam1 < 0 on tile2
      apply of_disjoint; rw [Set.disjoint_left, ht1_eq]; intro p hp1 hp2
      have hge := ((mem_stdTri_iff ha hh p).mp hp1).2.1
      have hmem2 : p ∈ (fun x => e2Iso θ x + (t0Vec a s θ + L1 + L2)) '' stdTri a b h := by
        rcases hp2 with ⟨q, hq, rfl⟩
        refine ⟨q, hq, ?_⟩
        simp only [Int.cast_one, one_smul]; abel
      rw [image_e2_add_stdTri] at hmem2
      have hlt : lam1 a b h p < 0 := by
        refine convexHull_lt_of_vertices (lam1_affine a b h) ?_ ?_ ?_ p hmem2
        · have := hp.ht12_11 (e2Iso θ vA + t0Vec a s θ) (Or.inl rfl)
          rwa [show e2Iso θ vA + (t0Vec a s θ + L1 + L2) = e2Iso θ vA + t0Vec a s θ + L1 + L2 by abel]
        · have := hp.ht12_11 (e2Iso θ (vB a) + t0Vec a s θ) (Or.inr (Or.inl rfl))
          rwa [show e2Iso θ (vB a) + (t0Vec a s θ + L1 + L2) = e2Iso θ (vB a) + t0Vec a s θ + L1 + L2 by abel]
        · have := hp.ht12_11 (e2Iso θ (vC b h) + t0Vec a s θ) (Or.inr (Or.inr rfl))
          rwa [show e2Iso θ (vC b h) + (t0Vec a s θ + L1 + L2) = e2Iso θ (vC b h) + t0Vec a s θ + L1 + L2 by abel]
      linarith
  · -- Outside {-1, 0, 1}^2: lattice coordinate box gives immediate disjointness!
    apply of_disjoint
    rw [Set.disjoint_left, ht1_eq]
    intro p hp1 hp2
    rcases hp2 with ⟨q, hq, rfl⟩
    have h1 := hlat1 _ hp1
    have h2 := hlat2 (e2Iso θ q + t0Vec a s θ) ⟨q, hq, rfl⟩
    have hm_eq := lat0_shift hdet_ne (e2Iso θ q + t0Vec a s θ) (m : ℝ) (n : ℝ)
    have hn_eq := lat1_shift hdet_ne (e2Iso θ q + t0Vec a s θ) (m : ℝ) (n : ℝ)
    have hm_c := int_abs_le_one_of_lt_five_thirds (k := m) (by linarith) (by linarith)
    have hn_c := int_abs_le_one_of_lt_five_thirds (k := n) (by linarith) (by linarith)
    exact hbox ⟨hm_c, hn_c⟩

lemma tile1_shift (a b h s θ : ℝ) (m n dm dn : ℤ) :
    (fun x => x + (dm : ℝ) • L1Vec a b h s θ + (dn : ℝ) • L2Vec a b h s θ) '' tile1 a b h s θ m n =
      tile1 a b h s θ (m + dm) (n + dn) := by
  ext p
  simp only [tile1, mem_image, Int.cast_add, add_smul]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, by abel⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q + (m : ℝ) • L1Vec a b h s θ + (n : ℝ) • L2Vec a b h s θ, ⟨q, hq, rfl⟩, by abel⟩

lemma tile2_shift (a b h s θ : ℝ) (m n dm dn : ℤ) :
    (fun x => x + (dm : ℝ) • L1Vec a b h s θ + (dn : ℝ) • L2Vec a b h s θ) '' tile2 a b h s θ m n =
      tile2 a b h s θ (m + dm) (n + dn) := by
  ext p
  simp only [tile2, mem_image, Int.cast_add, add_smul]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, by abel⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨e2Iso θ q + t0Vec a s θ + (m : ℝ) • L1Vec a b h s θ + (n : ℝ) • L2Vec a b h s θ,
      ⟨q, hq, rfl⟩, by abel⟩

lemma interior_stdTri_nonempty {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    (interior (stdTri a b h)).Nonempty := by
  refine ⟨(1 / 3 : ℝ) • vA + (1 / 3 : ℝ) • vB a + (1 / 3 : ℝ) • vC b h, ?_⟩
  rw [mem_interior_stdTri_iff ha hh]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hh0 : h ≠ 0 := ne_of_gt hh
  refine ⟨?_, ?_, ?_⟩
  · have : lam0 a b h ((1 / 3 : ℝ) • vA + (1 / 3 : ℝ) • vB a + (1 / 3 : ℝ) • vC b h) = 1 / 3 := by
      simp only [lam0, lam1, lam2, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
    linarith
  · have : lam1 a b h ((1 / 3 : ℝ) • vA + (1 / 3 : ℝ) • vB a + (1 / 3 : ℝ) • vC b h) = 1 / 3 := by
      simp only [lam1, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkP_zero, mkP_one]; field_simp [ha0, hh0]; ring
    linarith
  · have : lam2 h ((1 / 3 : ℝ) • vA + (1 / 3 : ℝ) • vB a + (1 / 3 : ℝ) • vC b h) = 1 / 3 := by
      simp only [lam2, vA, vB, vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_one]
      field_simp [hh0]; ring
    linarith

lemma tile1_ne_tile2 {a b h s θ ρ_real : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hp : GoodParams a b h s θ ρ_real) (m1 n1 m2 n2 : ℤ) :
    tile1 a b h s θ m1 n1 ≠ tile2 a b h s θ m2 n2 := by
  intro heq
  have hsh := congr_arg (fun S => (fun x => x + (-m1 : ℝ) • L1Vec a b h s θ + (-n1 : ℝ) • L2Vec a b h s θ) '' S) heq
  simp only [show (-m1 : ℝ) = ((-m1 : ℤ) : ℝ) by simp, show (-n1 : ℝ) = ((-n1 : ℤ) : ℝ) by simp,
    tile1_shift, tile2_shift, add_neg_cancel] at hsh
  have hdisj := (tile1_vs_tile2_zero ha hh hp (m2 + -m1) (n2 + -n1)).1
  rw [← hsh] at hdisj
  have hne : (interior (tile1 a b h s θ 0 0)).Nonempty := by
    have : tile1 a b h s θ 0 0 = stdTri a b h := by ext p; simp [tile1]
    rw [this]; exact interior_stdTri_nonempty ha hh
  rcases hne with ⟨p, hp_in⟩
  exact Set.disjoint_left.mp hdisj hp_in hp_in

lemma tile1_injective {a b h s θ ρ_real : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hp : GoodParams a b h s θ ρ_real) {m1 n1 m2 n2 : ℤ}
    (heq : tile1 a b h s θ m1 n1 = tile1 a b h s θ m2 n2) :
    m1 = m2 ∧ n1 = n2 := by
  by_contra hne
  have hdiff : m2 + -m1 ≠ 0 ∨ n2 + -n1 ≠ 0 := by omega
  have hsh := congr_arg (fun S => (fun x => x + ((-m1 : ℤ) : ℝ) • L1Vec a b h s θ + ((-n1 : ℤ) : ℝ) • L2Vec a b h s θ) '' S) heq
  simp only [tile1_shift, add_neg_cancel] at hsh
  have hdisj := disjoint_tile1_zero ha hh hp hdiff
  rw [← hsh] at hdisj
  have hvA : vA ∈ tile1 a b h s θ 0 0 := ⟨vA, subset_convexHull ℝ _ (by simp [vA]), by simp⟩
  exact Set.disjoint_left.mp hdisj hvA hvA

lemma tile2_injective {a b h s θ ρ_real : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hp : GoodParams a b h s θ ρ_real) {m1 n1 m2 n2 : ℤ}
    (heq : tile2 a b h s θ m1 n1 = tile2 a b h s θ m2 n2) :
    m1 = m2 ∧ n1 = n2 := by
  by_contra hne
  have hdiff : m2 + -m1 ≠ 0 ∨ n2 + -n1 ≠ 0 := by omega
  have hsh := congr_arg (fun S => (fun x => x + ((-m1 : ℤ) : ℝ) • L1Vec a b h s θ + ((-n1 : ℤ) : ℝ) • L2Vec a b h s θ) '' S) heq
  simp only [tile2_shift, add_neg_cancel] at hsh
  have hdisj := disjoint_tile2_zero ha hh hp hdiff
  rw [← hsh] at hdisj
  have hvA : e2Iso θ vA + t0Vec a s θ ∈ tile2 a b h s θ 0 0 :=
    ⟨vA, subset_convexHull ℝ _ (by simp [vA]), by simp⟩
  exact Set.disjoint_left.mp hdisj hvA hvA

lemma isConstrainedRigidPacking_stdTri {a b h s θ ρ_real : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hs0 : 0 < s) (hs1 : s < 1)
    (hp : GoodParams a b h s θ ρ_real) :
    OMA.S_mo_421333.IsConstrainedRigidPacking (stdTri a b h) (packingSet a b h s θ) := by
  let L1 := L1Vec a b h s θ
  let L2 := L2Vec a b h s θ
  have hshift_disj : ∀ (u : Plane) (S1 S2 : Set Plane),
      Disjoint S1 S2 → Disjoint ((fun x => x + u) '' S1) ((fun x => x + u) '' S2) := by
    intro u S1 S2 hd
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have : x = y := add_right_cancel heq.symm
    exact Set.disjoint_left.mp hd hx (this ▸ hy)
  have hshift_sub : ∀ (u : Plane) (S1 S2 : Set Plane),
      (S1 ∩ S2).Subsingleton → (((fun x => x + u) '' S1) ∩ ((fun x => x + u) '' S2)).Subsingleton := by
    intro u S1 S2 hsub p hp_in q hq_in
    rcases hp_in with ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, hx_eq⟩⟩
    rcases hq_in with ⟨⟨y1, hy1, rfl⟩, ⟨y2, hy2, hy_eq⟩⟩
    have h1 : x1 = x2 := add_right_cancel hx_eq.symm
    have h2 : y1 = y2 := add_right_cancel hy_eq.symm
    have hxy : x1 = y1 := hsub ⟨hx1, h1 ▸ hx2⟩ ⟨hy1, h2 ▸ hy2⟩
    rw [hxy]
  -- Pairwise disjointInteriors and pointContacts
  have hpair : ∀ A ∈ packingSet a b h s θ, ∀ B ∈ packingSet a b h s θ, A ≠ B →
      Disjoint (interior A) (interior B) ∧ (A ∩ B).Subsingleton := by
    intro A hA B hB hAB
    rcases hA with ⟨m1, n1, rfl⟩ | ⟨m1, n1, rfl⟩ <;> rcases hB with ⟨m2, n2, rfl⟩ | ⟨m2, n2, rfl⟩
    · -- tile1 vs tile1
      have hdiff : m2 + -m1 ≠ 0 ∨ n2 + -n1 ≠ 0 := by
        by_contra h0; push Not at h0
        have hm : m1 = m2 := by omega
        have hn : n1 = n2 := by omega
        exact hAB (by rw [hm, hn])
      have hdisj0 := disjoint_tile1_zero ha hh hp hdiff
      let u := (m1 : ℝ) • L1 + (n1 : ℝ) • L2
      have hA_eq : tile1 a b h s θ m1 n1 = (fun x => x + u) '' tile1 a b h s θ 0 0 := by
        have := tile1_shift a b h s θ 0 0 m1 n1
        simp only [zero_add] at this
        rw [← this]; ext p; simp [u, L1, L2, add_assoc]
      have hB_eq : tile1 a b h s θ m2 n2 = (fun x => x + u) '' tile1 a b h s θ (m2 + -m1) (n2 + -n1) := by
        have := tile1_shift a b h s θ (m2 + -m1) (n2 + -n1) m1 n1
        simp only [show m2 + -m1 + m1 = m2 by omega, show n2 + -n1 + n1 = n2 by omega] at this
        rw [← this]; ext p; simp [u, L1, L2, add_assoc]
      rw [hA_eq, hB_eq]
      have hdisj := hshift_disj u _ _ hdisj0
      exact ⟨hdisj.mono interior_subset interior_subset, by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj]; exact subsingleton_empty⟩
    · -- tile1 vs tile2
      have h0 := tile1_vs_tile2_zero ha hh hp (m2 + -m1) (n2 + -n1)
      let u := (m1 : ℝ) • L1 + (n1 : ℝ) • L2
      have hA_eq : tile1 a b h s θ m1 n1 = (fun x => x + u) '' tile1 a b h s θ 0 0 := by
        have := tile1_shift a b h s θ 0 0 m1 n1
        simp only [zero_add] at this
        rw [← this]; ext p; simp [u, L1, L2, add_assoc]
      have hB_eq : tile2 a b h s θ m2 n2 = (fun x => x + u) '' tile2 a b h s θ (m2 + -m1) (n2 + -n1) := by
        have := tile2_shift a b h s θ (m2 + -m1) (n2 + -n1) m1 n1
        simp only [show m2 + -m1 + m1 = m2 by omega, show n2 + -n1 + n1 = n2 by omega] at this
        rw [← this]; ext p; simp [u, L1, L2, add_assoc]
      rw [hA_eq, hB_eq, interior_image_add_right, interior_image_add_right]
      exact ⟨hshift_disj u _ _ h0.1, hshift_sub u _ _ h0.2⟩
    · -- tile2 vs tile1
      have h0 := tile1_vs_tile2_zero ha hh hp (m1 + -m2) (n1 + -n2)
      let u := (m2 : ℝ) • L1 + (n2 : ℝ) • L2
      have hB_eq : tile1 a b h s θ m2 n2 = (fun x => x + u) '' tile1 a b h s θ 0 0 := by
        have := tile1_shift a b h s θ 0 0 m2 n2
        simp only [zero_add] at this
        rw [← this]; ext p; simp [u, L1, L2, add_assoc]
      have hA_eq : tile2 a b h s θ m1 n1 = (fun x => x + u) '' tile2 a b h s θ (m1 + -m2) (n1 + -n2) := by
        have := tile2_shift a b h s θ (m1 + -m2) (n1 + -n2) m2 n2
        simp only [show m1 + -m2 + m2 = m1 by omega, show n1 + -n2 + n2 = n1 by omega] at this
        rw [← this]; ext p; simp [u, L1, L2, add_assoc]
      rw [hA_eq, hB_eq, interior_image_add_right, interior_image_add_right, Set.inter_comm]
      exact ⟨(hshift_disj u _ _ h0.1).symm, hshift_sub u _ _ h0.2⟩
    · -- tile2 vs tile2
      have hdiff : m2 + -m1 ≠ 0 ∨ n2 + -n1 ≠ 0 := by
        by_contra h0; push Not at h0
        have hm : m1 = m2 := by omega
        have hn : n1 = n2 := by omega
        exact hAB (by rw [hm, hn])
      have hdisj0 := disjoint_tile2_zero ha hh hp hdiff
      let u := (m1 : ℝ) • L1 + (n1 : ℝ) • L2
      have hA_eq : tile2 a b h s θ m1 n1 = (fun x => x + u) '' tile2 a b h s θ 0 0 := by
        have := tile2_shift a b h s θ 0 0 m1 n1
        simp only [zero_add] at this
        rw [← this]; ext p; simp [u, L1, L2, add_assoc]
      have hB_eq : tile2 a b h s θ m2 n2 = (fun x => x + u) '' tile2 a b h s θ (m2 + -m1) (n2 + -n1) := by
        have := tile2_shift a b h s θ (m2 + -m1) (n2 + -n1) m1 n1
        simp only [show m2 + -m1 + m1 = m2 by omega, show n2 + -n1 + n1 = n2 by omega] at this
        rw [← this]; ext p; simp [u, L1, L2, add_assoc]
      rw [hA_eq, hB_eq]
      have hdisj := hshift_disj u _ _ hdisj0
      exact ⟨hdisj.mono interior_subset interior_subset, by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj]; exact subsingleton_empty⟩
  refine ⟨?_, fun A hA B hB hAB => (hpair A hA B hB hAB).1,
    fun A hA B hB hAB => (hpair A hA B hB hAB).2, ?_⟩
  · -- congruent
    intro A hA
    rcases hA with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩
    · refine ⟨transIso ((m : ℝ) • L1 + (n : ℝ) • L2), ?_⟩
      ext p; simp only [tile1, mem_image, transIso_apply, L1, L2]
      constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by abel⟩
    · refine ⟨(e2Iso θ).trans (transIso (t0Vec a s θ + (m : ℝ) • L1 + (n : ℝ) • L2)), ?_⟩
      ext p; simp only [tile2, mem_image, IsometryEquiv.trans_apply, transIso_apply, L1, L2]
      constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by abel⟩
  · -- rigid
    rcases rigid_stdTri_from_three_neighbors ha hh hs0 hs1 hp.hsin hp.h0C hp.h1A hp.h2B with ⟨δ, hδ, hrig⟩
    intro A hA
    refine ⟨δ, hδ, fun v hv hnorm => ?_⟩
    -- Helper: rewrite N0, N1, N2 as tile2 (0,0), tile2 (1,0), tile2 (0,1)
    have hN0 : (fun x => e2Iso θ x + t0Vec a s θ) '' stdTri a b h = tile2 a b h s θ 0 0 := by
      ext p; simp [tile2]
    have hN1 : (fun x => e2Iso θ x + t1Vec a b h s θ) '' stdTri a b h = tile2 a b h s θ 1 0 := by
      ext p; simp only [tile2, mem_image, Int.cast_one, Int.cast_zero, one_smul, zero_smul, add_zero, L1Vec]
      constructor <;> rintro ⟨q, hq, rfl⟩ <;> refine ⟨q, hq, ?_⟩ <;> abel
    have hN2 : (fun x => e2Iso θ x + t2Vec b h s) '' stdTri a b h = tile2 a b h s θ 0 1 := by
      ext p; simp only [tile2, mem_image, Int.cast_one, Int.cast_zero, one_smul, zero_smul, add_zero, L2Vec]
      constructor <;> rintro ⟨q, hq, rfl⟩ <;> refine ⟨q, hq, ?_⟩ <;> abel
    rcases hA with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩
    · -- A = tile1 m n
      have hhit := hrig v hv hnorm
      rw [hN0, hN1, hN2] at hhit
      have lift1 : ∀ dm dn : ℤ,
          ¬Disjoint (interior ((fun x => x + v) '' stdTri a b h)) (interior (tile2 a b h s θ dm dn)) →
          ∃ B ∈ packingSet a b h s θ, B ≠ tile1 a b h s θ m n ∧
            ¬Disjoint (interior ((fun x => x + v) '' tile1 a b h s θ m n)) (interior B) := by
        intro dm dn hnd
        refine ⟨tile2 a b h s θ (m + dm) (n + dn), Or.inr ⟨m + dm, n + dn, rfl⟩,
          (tile1_ne_tile2 ha hh hp m n (m + dm) (n + dn)).symm, ?_⟩
        rw [Set.not_disjoint_iff] at hnd ⊢
        rcases hnd with ⟨q, hq1, hq2⟩
        let u := (m : ℝ) • L1 + (n : ℝ) • L2
        refine ⟨q + u, ?_, ?_⟩
        · have heq1 : (fun x => x + v) '' tile1 a b h s θ m n = (fun x => x + u) '' ((fun x => x + v) '' stdTri a b h) := by
            ext p; simp only [tile1, mem_image, u, L1, L2]
            constructor
            · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x + v, ⟨x, hx, rfl⟩, by abel⟩
            · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x + (m : ℝ) • L1 + (n : ℝ) • L2, ⟨x, hx, rfl⟩, by abel⟩
          rw [heq1, interior_image_add_right]
          exact ⟨q, hq1, rfl⟩
        · have heq2 : tile2 a b h s θ (m + dm) (n + dn) = (fun x => x + u) '' tile2 a b h s θ dm dn := by
            have := tile2_shift a b h s θ dm dn m n
            rw [add_comm dm m, add_comm dn n] at this
            rw [← this]; ext p; simp [u, L1, L2, add_assoc]
          rw [heq2, interior_image_add_right]
          exact ⟨q, hq2, rfl⟩
      rcases hhit with h0 | h1 | h2
      · exact lift1 0 0 h0
      · exact lift1 1 0 h1
      · exact lift1 0 1 h2
    · -- A = tile2 m n: use -v in hrig!
      have hhit := hrig (-v) (neg_ne_zero.mpr hv) (by rwa [norm_neg])
      rw [hN0, hN1, hN2] at hhit
      have lift2 : ∀ dm dn : ℤ,
          ¬Disjoint (interior ((fun x => x + (-v)) '' stdTri a b h)) (interior (tile2 a b h s θ dm dn)) →
          ∃ B ∈ packingSet a b h s θ, B ≠ tile2 a b h s θ m n ∧
            ¬Disjoint (interior ((fun x => x + v) '' tile2 a b h s θ m n)) (interior B) := by
        intro dm dn hnd
        refine ⟨tile1 a b h s θ (m - dm) (n - dn), Or.inl ⟨m - dm, n - dn, rfl⟩,
          tile1_ne_tile2 ha hh hp (m - dm) (n - dn) m n, ?_⟩
        rw [Set.not_disjoint_iff] at hnd ⊢
        rcases hnd with ⟨q, hq1, hq2⟩
        let u := ((m - dm : ℤ) : ℝ) • L1 + ((n - dn : ℤ) : ℝ) • L2
        refine ⟨q + u + v, ?_, ?_⟩
        · have heq2 : (fun x => x + v) '' tile2 a b h s θ m n = (fun x => x + (u + v)) '' tile2 a b h s θ dm dn := by
            have hsh := tile2_shift a b h s θ dm dn (m - dm) (n - dn)
            simp only [show dm + (m - dm) = m by omega, show dn + (n - dn) = n by omega] at hsh
            rw [← hsh]; ext p; simp only [mem_image, u, L1, L2]
            constructor
            · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by abel⟩
            · rintro ⟨x, hx, rfl⟩; exact ⟨x + ((m - dm : ℤ) : ℝ) • L1 + ((n - dn : ℤ) : ℝ) • L2, ⟨x, hx, rfl⟩, by abel⟩
          rw [heq2, interior_image_add_right]
          exact ⟨q, hq2, by abel⟩
        · have heq1 : tile1 a b h s θ (m - dm) (n - dn) = (fun x => x + (u + v)) '' ((fun x => x + (-v)) '' stdTri a b h) := by
            ext p; simp only [tile1, mem_image, u, L1, L2]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact ⟨x + (-v), ⟨x, hx, rfl⟩, by abel⟩
            · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by abel⟩
          rw [heq1, interior_image_add_right]
          exact ⟨q, hq1, by abel⟩
      rcases hhit with h0 | h1 | h2
      · exact lift2 0 0 h0
      · exact lift2 1 0 h1
      · exact lift2 0 1 h2

/-! ## Module 5: Upper density lower bound and final theorem -/

lemma volume_ball_plane {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : Plane) r) = ENNReal.ofReal (r ^ 2) * volume (Metric.ball (0 : Plane) 1) := by
  have heq : Metric.ball (0 : Plane) r = r • Metric.ball (0 : Plane) 1 := by
    ext p
    simp only [Metric.mem_ball, dist_zero_right, mem_smul_set]
    constructor
    · intro hp
      refine ⟨r⁻¹ • p, ?_, smul_inv_smul₀ (ne_of_gt hr) p⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr))]
      exact (inv_mul_lt_one₀ hr).mpr hp
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr)]
      nlinarith
  rw [heq, Measure.addHaar_smul volume r (Metric.ball (0 : Plane) 1)]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hdim, abs_of_nonneg (sq_nonneg r)]

lemma volume_tile1_interior {a b h s θ : ℝ} (ha : 0 < a) (hh : 0 < h) (hah : a * h = 2) (m n : ℤ) :
    volume (interior (tile1 a b h s θ m n)) = 1 := by
  have heq : tile1 a b h s θ m n =
      (fun x => x + ((m : ℝ) • L1Vec a b h s θ + (n : ℝ) • L2Vec a b h s θ)) '' stdTri a b h := by
    ext p; simp [tile1, add_assoc]
  rw [heq, interior_image_add_right, volume_image_add_right, volume_interior_stdTri ha hh,
    volume_stdTri ha hh, hah]
  norm_num

lemma volume_tile2_interior {a b h s θ : ℝ} (ha : 0 < a) (hh : 0 < h) (hah : a * h = 2) (m n : ℤ) :
    volume (interior (tile2 a b h s θ m n)) = 1 := by
  let v := t0Vec a s θ + (m : ℝ) • L1Vec a b h s θ + (n : ℝ) • L2Vec a b h s θ
  have heq : tile2 a b h s θ m n = ((e2Iso θ).trans (transIso v)) '' stdTri a b h := by
    ext p; simp [tile2, v, add_assoc]
  rw [heq, interior_image_isometryEquiv]
  have hcomp : ((e2Iso θ).trans (transIso v)) '' interior (stdTri a b h) =
      (fun x => x + v) '' (e2Iso θ '' interior (stdTri a b h)) := by
    rw [← image_comp]; rfl
  rw [hcomp, volume_image_add_right, volume_e2Iso_image, volume_interior_stdTri ha hh,
    volume_stdTri ha hh, hah]
  norm_num

lemma upperDensity_gt_of_goodParams {a b h s θ ρ_real : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hah : a * h = 2)
    (hp : GoodParams a b h s θ ρ_real) {ρ : ℝ≥0∞} (hρ_lt : ρ < ENNReal.ofReal ρ_real) :
    ρ < OMA.S_mo_421333.upperDensity (packingSet a b h s θ) := by
  let L1 := L1Vec a b h s θ
  let L2 := L2Vec a b h s θ
  let A := det2 L1 L2
  have hA_pos : 0 < A := hp.hdet
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  -- Fundamental parallelogram F
  let M : Plane →ₗ[ℝ] Plane := linMap2 (L1 0) (L2 0) (L1 1) (L2 1)
  let U : Set Plane := {p : Plane | 0 ≤ p 0 ∧ p 0 < 1 ∧ 0 ≤ p 1 ∧ p 1 < 1}
  let F : Set Plane := M '' U
  have hvol_F : volume F = ENNReal.ofReal A := by
    rw [Measure.addHaar_image_linearMap, det_linMap2, volume_unitSquare_Ico, mul_one]
    rw [show L1 0 * L2 1 - L2 0 * L1 1 = A by simp [A, det2]; ring, abs_of_pos hA_pos]
  -- Every p ∈ Plane can be written as q + ⌊lat0 p⌋ • L1 + ⌊lat1 p⌋ • L2 with q ∈ F
  have hrecon_lat : ∀ p : Plane, lat0 L1 L2 p • L1 + lat1 L1 L2 p • L2 = p := by
    intro p
    apply plane_ext
    · simp only [lat0, lat1, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hA_ne' : L1 0 * L2 1 - L1 1 * L2 0 ≠ 0 := hA_ne
      have hA_ne2 : L2 1 * L1 0 - L2 0 * L1 1 ≠ 0 := by intro h0; apply hA_ne'; linarith
      field_simp [hA_ne', hA_ne2]; ring
    · simp only [lat0, lat1, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hA_ne' : L1 0 * L2 1 - L1 1 * L2 0 ≠ 0 := hA_ne
      have hA_ne2 : L2 1 * L1 0 - L2 0 * L1 1 ≠ 0 := by intro h0; apply hA_ne'; linarith
      field_simp [hA_ne', hA_ne2]; ring
  have hM_apply : ∀ x y : ℝ, M (mkP x y) = x • L1 + y • L2 := by
    intro x y
    apply plane_ext <;> (simp [M]; ring)
  -- Diameter bound D > 0 for T1, T2, and F
  let D : ℝ := max (‖vA‖) (max (‖vB a‖) (max (‖vC b h‖)
    (max (‖e2Iso θ vA + t0Vec a s θ‖) (max (‖e2Iso θ (vB a) + t0Vec a s θ‖)
      (‖e2Iso θ (vC b h) + t0Vec a s θ‖))))) + ‖L1‖ + ‖L2‖ + 1
  have hD_pos : 0 < D := by
    have : 0 ≤ max (‖vA‖) (max (‖vB a‖) (max (‖vC b h‖)
      (max (‖e2Iso θ vA + t0Vec a s θ‖) (max (‖e2Iso θ (vB a) + t0Vec a s θ‖)
        (‖e2Iso θ (vC b h) + t0Vec a s θ‖))))) := le_trans (norm_nonneg vA) (le_max_left _ _)
    linarith [norm_nonneg L1, norm_nonneg L2]
  have hT1_ball : ∀ q ∈ stdTri a b h, ‖q‖ < D := by
    have hsub : stdTri a b h ⊆ Metric.ball (0 : Plane) D := by
      apply convexHull_min _ (convex_ball 0 D)
      intro q hq; simp only [mem_insert_iff, mem_singleton_iff] at hq
      rw [Metric.mem_ball, dist_zero_right]
      rcases hq with rfl | rfl | rfl
      · change ‖vA‖ < D
        have := le_max_left ‖vA‖ (max (‖vB a‖) (max (‖vC b h‖)
          (max (‖e2Iso θ vA + t0Vec a s θ‖) (max (‖e2Iso θ (vB a) + t0Vec a s θ‖)
            (‖e2Iso θ (vC b h) + t0Vec a s θ‖)))))
        linarith [norm_nonneg L1, norm_nonneg L2]
      · change ‖vB a‖ < D
        have h1 := le_max_left ‖vB a‖ (max (‖vC b h‖)
          (max (‖e2Iso θ vA + t0Vec a s θ‖) (max (‖e2Iso θ (vB a) + t0Vec a s θ‖)
            (‖e2Iso θ (vC b h) + t0Vec a s θ‖))))
        have h2 := le_max_right ‖vA‖ (max (‖vB a‖) (max (‖vC b h‖)
          (max (‖e2Iso θ vA + t0Vec a s θ‖) (max (‖e2Iso θ (vB a) + t0Vec a s θ‖)
            (‖e2Iso θ (vC b h) + t0Vec a s θ‖)))))
        linarith [norm_nonneg L1, norm_nonneg L2]
      · change ‖vC b h‖ < D
        have h1 := le_max_left ‖vC b h‖
          (max (‖e2Iso θ vA + t0Vec a s θ‖) (max (‖e2Iso θ (vB a) + t0Vec a s θ‖)
            (‖e2Iso θ (vC b h) + t0Vec a s θ‖)))
        have h2 := le_max_right ‖vB a‖ (max (‖vC b h‖)
          (max (‖e2Iso θ vA + t0Vec a s θ‖) (max (‖e2Iso θ (vB a) + t0Vec a s θ‖)
            (‖e2Iso θ (vC b h) + t0Vec a s θ‖))))
        have h3 := le_max_right ‖vA‖ (max (‖vB a‖) (max (‖vC b h‖)
          (max (‖e2Iso θ vA + t0Vec a s θ‖) (max (‖e2Iso θ (vB a) + t0Vec a s θ‖)
            (‖e2Iso θ (vC b h) + t0Vec a s θ‖)))))
        linarith [norm_nonneg L1, norm_nonneg L2]
    intro q hq; have := hsub hq; rwa [Metric.mem_ball, dist_zero_right] at this
  have hT2_ball : ∀ q ∈ (fun x => e2Iso θ x + t0Vec a s θ) '' stdTri a b h, ‖q‖ < D := by
    have hsub : (fun x => e2Iso θ x + t0Vec a s θ) '' stdTri a b h ⊆ Metric.ball (0 : Plane) D := by
      rw [image_e2_add_stdTri]
      apply convexHull_min _ (convex_ball 0 D)
      intro q hq; simp only [mem_insert_iff, mem_singleton_iff] at hq
      rw [Metric.mem_ball, dist_zero_right]
      have hmax_ge : ∀ x : ℝ, x ≤ max (‖vA‖) (max (‖vB a‖) (max (‖vC b h‖)
          (max (‖e2Iso θ vA + t0Vec a s θ‖) (max (‖e2Iso θ (vB a) + t0Vec a s θ‖)
            (‖e2Iso θ (vC b h) + t0Vec a s θ‖))))) → x < D := fun x hx => by
        linarith [norm_nonneg L1, norm_nonneg L2]
      rcases hq with rfl | rfl | rfl
      · exact hmax_ge _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      · exact hmax_ge _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
      · exact hmax_ge _ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    intro q hq; have := hsub hq; rwa [Metric.mem_ball, dist_zero_right] at this
  have hF_ball : ∀ q ∈ F, ‖q‖ < D := by
    rintro _ ⟨u, ⟨hu0, hu0', hu1, hu1'⟩, rfl⟩
    have hu_eq : u = mkP (u 0) (u 1) := by apply plane_ext <;> simp
    rw [hu_eq, hM_apply]
    have h1 : ‖u 0 • L1 + u 1 • L2‖ ≤ ‖u 0 • L1‖ + ‖u 1 • L2‖ := norm_add_le _ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu0, Real.norm_of_nonneg hu1] at h1
    have h2 : u 0 * ‖L1‖ ≤ ‖L1‖ := by nlinarith [norm_nonneg L1]
    have h3 : u 1 * ‖L2‖ ≤ ‖L2‖ := by nlinarith [norm_nonneg L2]
    have h4 : 0 ≤ max (‖vA‖) (max (‖vB a‖) (max (‖vC b h‖)
      (max (‖e2Iso θ vA + t0Vec a s θ‖) (max (‖e2Iso θ (vB a) + t0Vec a s θ‖)
        (‖e2Iso θ (vC b h) + t0Vec a s θ‖))))) := le_trans (norm_nonneg vA) (le_max_left _ _)
    linarith
  -- Bound |lat0 p| and |lat1 p| by C_lat * ‖p‖
  let C_lat : ℝ := (|L1 0| + |L1 1| + |L2 0| + |L2 1|) / A + 1
  have hC_pos : 0 < C_lat := by
    have : 0 ≤ (|L1 0| + |L1 1| + |L2 0| + |L2 1|) / A := by positivity
    linarith
  have hlat_bound : ∀ p : Plane, |lat0 L1 L2 p| ≤ C_lat * ‖p‖ ∧ |lat1 L1 L2 p| ≤ C_lat * ‖p‖ := by
    intro p
    have hsq := norm_sq_plane p
    have hp0 : |p 0| ≤ ‖p‖ := by
      have : |p 0| ^ 2 ≤ ‖p‖ ^ 2 := by rw [sq_abs, hsq]; nlinarith [sq_nonneg (p 1)]
      nlinarith [abs_nonneg (p 0), norm_nonneg p]
    have hp1 : |p 1| ≤ ‖p‖ := by
      have : |p 1| ^ 2 ≤ ‖p‖ ^ 2 := by rw [sq_abs, hsq]; nlinarith [sq_nonneg (p 0)]
      nlinarith [abs_nonneg (p 1), norm_nonneg p]
    constructor
    · rw [lat0, abs_div, abs_of_pos hA_pos]
      have hnum : |det2 p L2| ≤ (|L2 1| + |L2 0|) * ‖p‖ := by
        rw [det2]
        calc |p 0 * L2 1 - p 1 * L2 0| ≤ |p 0 * L2 1| + |p 1 * L2 0| := abs_sub _ _
          _ = |p 0| * |L2 1| + |p 1| * |L2 0| := by rw [abs_mul, abs_mul]
          _ ≤ ‖p‖ * |L2 1| + ‖p‖ * |L2 0| := by nlinarith [abs_nonneg (L2 1), abs_nonneg (L2 0)]
          _ = (|L2 1| + |L2 0|) * ‖p‖ := by ring
      have hle1 : |det2 p L2| / A ≤ ((|L2 1| + |L2 0|) / A) * ‖p‖ := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hnum (le_of_lt hA_pos)
      have hle2 : (|L2 1| + |L2 0|) / A ≤ C_lat := by
        have : 0 ≤ (|L1 0| + |L1 1|) / A := by positivity
        have : (|L1 0| + |L1 1| + |L2 0| + |L2 1|) / A = (|L1 0| + |L1 1|) / A + (|L2 1| + |L2 0|) / A := by ring
        linarith
      nlinarith [norm_nonneg p]
    · rw [lat1, abs_div, abs_of_pos hA_pos]
      have hnum : |det2 L1 p| ≤ (|L1 0| + |L1 1|) * ‖p‖ := by
        rw [det2]
        calc |L1 0 * p 1 - L1 1 * p 0| ≤ |L1 0 * p 1| + |L1 1 * p 0| := abs_sub _ _
          _ = |L1 0| * |p 1| + |L1 1| * |p 0| := by rw [abs_mul, abs_mul]
          _ ≤ |L1 0| * ‖p‖ + |L1 1| * ‖p‖ := by nlinarith [abs_nonneg (L1 0), abs_nonneg (L1 1)]
          _ = (|L1 0| + |L1 1|) * ‖p‖ := by ring
      have hle1 : |det2 L1 p| / A ≤ ((|L1 0| + |L1 1|) / A) * ‖p‖ := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hnum (le_of_lt hA_pos)
      have hle2 : (|L1 0| + |L1 1|) / A ≤ C_lat := by
        have : 0 ≤ (|L2 0| + |L2 1|) / A := by positivity
        have : (|L1 0| + |L1 1| + |L2 0| + |L2 1|) / A = (|L1 0| + |L1 1|) / A + (|L2 0| + |L2 1|) / A := by ring
        linarith
      nlinarith [norm_nonneg p]
  -- Choose R₀ so that for all r ≥ R₀, ratio ≥ ENNReal.ofReal ρ_real
  have hgap : 0 < 1 - ρ_real * A / 2 := by
    have := (lt_div_iff₀ hA_pos).mp hp.hdens
    linarith
  let R₀ : ℝ := 4 * D / (1 - ρ_real * A / 2) + 2 * D + 1
  have hball1_pos : 0 < volume (Metric.ball (0 : Plane) 1) := Metric.measure_ball_pos volume 0 zero_lt_one
  have hball1_ne0 : volume (Metric.ball (0 : Plane) 1) ≠ 0 := ne_of_gt hball1_pos
  have hball1_top : volume (Metric.ball (0 : Plane) 1) ≠ ⊤ := ne_of_lt measure_ball_lt_top
  have hev : ∀ᶠ r : ℝ in atTop,
      ENNReal.ofReal ρ_real ≤
        volume ((⋃₀ packingSet a b h s θ) ∩ Metric.ball (0 : Plane) r) /
          volume (Metric.ball (0 : Plane) r) := by
    filter_upwards [eventually_ge_atTop R₀] with r hr
    have hr_2D : 2 * D < r := by
      have : 0 < 4 * D / (1 - ρ_real * A / 2) := by positivity
      linarith
    have hr_pos : 0 < r := by linarith
    -- Finite index set S_r
    let N : ℤ := ⌈C_lat * r⌉ + 1
    let box : Finset (ℤ × ℤ) := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
    let S_r : Finset (ℤ × ℤ) := box.filter (fun mn => ‖(mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2‖ < r - D)
    -- Step 1: ball 0 (r - 2D) ⊆ ⋃ mn ∈ S_r, (F + mn.1•L1 + mn.2•L2)
    have hcov : Metric.ball (0 : Plane) (r - 2 * D) ⊆
        ⋃ mn ∈ S_r, (fun x => x + ((mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2)) '' F := by
      intro p hp_ball
      rw [Metric.mem_ball, dist_zero_right] at hp_ball
      let m : ℤ := ⌊lat0 L1 L2 p⌋
      let n : ℤ := ⌊lat1 L1 L2 p⌋
      let x0 : ℝ := lat0 L1 L2 p - (m : ℝ)
      let x1 : ℝ := lat1 L1 L2 p - (n : ℝ)
      have hx0 : 0 ≤ x0 ∧ x0 < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hx1 : 0 ≤ x1 ∧ x1 < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      let q : Plane := M (mkP x0 x1)
      have hq_F : q ∈ F := ⟨mkP x0 x1, ⟨hx0.1, hx0.2, hx1.1, hx1.2⟩, rfl⟩
      have hp_eq : q + ((m : ℝ) • L1 + (n : ℝ) • L2) = p := by
        rw [show q = x0 • L1 + x1 • L2 from hM_apply x0 x1]
        have h1 : x0 • L1 + x1 • L2 + ((m : ℝ) • L1 + (n : ℝ) • L2) =
            (x0 + (m : ℝ)) • L1 + (x1 + (n : ℝ)) • L2 := by module
        rw [h1, show x0 + (m : ℝ) = lat0 L1 L2 p by simp [x0],
          show x1 + (n : ℝ) = lat1 L1 L2 p by simp [x1], hrecon_lat]
      have hlat_norm : ‖(m : ℝ) • L1 + (n : ℝ) • L2‖ < r - D := by
        have hq_norm := hF_ball q hq_F
        have h1 : (m : ℝ) • L1 + (n : ℝ) • L2 = p - q := by rw [← hp_eq]; abel
        rw [h1]
        have h2 : ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
        linarith
      have hmn_box : (m, n) ∈ box := by
        simp only [box, Finset.mem_product, Finset.mem_Icc]
        have hb := hlat_bound ((m : ℝ) • L1 + (n : ℝ) • L2)
        have h0_eq : lat0 L1 L2 ((m : ℝ) • L1 + (n : ℝ) • L2) = (m : ℝ) := by
          have := lat0_shift hA_ne 0 (m : ℝ) (n : ℝ)
          simp only [zero_add, lat0, det2, PiLp.zero_apply, zero_mul, sub_self, zero_div] at this
          exact this
        have h1_eq : lat1 L1 L2 ((m : ℝ) • L1 + (n : ℝ) • L2) = (n : ℝ) := by
          have := lat1_shift hA_ne 0 (m : ℝ) (n : ℝ)
          simp only [zero_add, lat1, det2, PiLp.zero_apply, mul_zero, sub_self, zero_div] at this
          exact this
        rw [h0_eq] at hb; rw [h1_eq] at hb
        have hle_N : C_lat * r ≤ (N : ℝ) := by
          have := Int.le_ceil (C_lat * r)
          simp only [N, Int.cast_add, Int.cast_one]; linarith
        have hm_abs : |(m : ℝ)| ≤ (N : ℝ) := by
          have : C_lat * ‖(m : ℝ) • L1 + (n : ℝ) • L2‖ ≤ C_lat * r :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC_pos)
          linarith [hb.1]
        have hn_abs : |(n : ℝ)| ≤ (N : ℝ) := by
          have : C_lat * ‖(m : ℝ) • L1 + (n : ℝ) • L2‖ ≤ C_lat * r :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC_pos)
          linarith [hb.2]
        have ⟨hm1, hm2⟩ := abs_le.mp hm_abs
        have ⟨hn1, hn2⟩ := abs_le.mp hn_abs
        exact ⟨⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩,
               ⟨by exact_mod_cast hn1, by exact_mod_cast hn2⟩⟩
      have hmn_S : (m, n) ∈ S_r := Finset.mem_filter.mpr ⟨hmn_box, hlat_norm⟩
      exact Set.mem_biUnion hmn_S ⟨q, hq_F, hp_eq⟩
    have hvol_cov : volume (Metric.ball (0 : Plane) (r - 2 * D)) ≤ (S_r.card : ℝ≥0∞) * ENNReal.ofReal A := by
      calc volume (Metric.ball (0 : Plane) (r - 2 * D))
          ≤ volume (⋃ mn ∈ S_r, (fun x => x + ((mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2)) '' F) :=
            measure_mono hcov
        _ ≤ ∑ mn ∈ S_r, volume ((fun x => x + ((mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2)) '' F) :=
            measure_biUnion_finset_le S_r _
        _ = ∑ _mn ∈ S_r, ENNReal.ofReal A := by
            refine Finset.sum_congr rfl fun mn _ => ?_
            rw [volume_image_add_right, hvol_F]
        _ = (S_r.card : ℝ≥0∞) * ENNReal.ofReal A := by simp
    -- Step 2: 2 * S_r.card disjoint interiors inside (⋃₀ P) ∩ ball 0 r
    let I1 : ℤ × ℤ → Set Plane := fun mn => interior (tile1 a b h s θ mn.1 mn.2)
    let I2 : ℤ × ℤ → Set Plane := fun mn => interior (tile2 a b h s θ mn.1 mn.2)
    have hsub_union : (⋃ mn ∈ S_r, I1 mn) ∪ (⋃ mn ∈ S_r, I2 mn) ⊆
        (⋃₀ packingSet a b h s θ) ∩ Metric.ball (0 : Plane) r := by
      rintro p (hp1 | hp2)
      · rw [Set.mem_iUnion₂] at hp1
        rcases hp1 with ⟨mn, hmn, hp_in⟩
        have hnorm_mn : ‖(mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2‖ < r - D := (Finset.mem_filter.mp hmn).2
        have hp_t1 : p ∈ tile1 a b h s θ mn.1 mn.2 := interior_subset hp_in
        refine ⟨⟨tile1 a b h s θ mn.1 mn.2, Or.inl ⟨mn.1, mn.2, rfl⟩, hp_t1⟩, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        rcases hp_t1 with ⟨q, hq, rfl⟩
        have hq_norm := hT1_ball q hq
        have h1 : q + (mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2 = q + ((mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2) := by abel
        dsimp only; rw [h1]
        linarith [norm_add_le q ((mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2)]
      · rw [Set.mem_iUnion₂] at hp2
        rcases hp2 with ⟨mn, hmn, hp_in⟩
        have hnorm_mn : ‖(mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2‖ < r - D := (Finset.mem_filter.mp hmn).2
        have hp_t2 : p ∈ tile2 a b h s θ mn.1 mn.2 := interior_subset hp_in
        refine ⟨⟨tile2 a b h s θ mn.1 mn.2, Or.inr ⟨mn.1, mn.2, rfl⟩, hp_t2⟩, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        rcases hp_t2 with ⟨q, hq, rfl⟩
        have hq_norm := hT2_ball (e2Iso θ q + t0Vec a s θ) ⟨q, hq, rfl⟩
        have h1 : e2Iso θ q + t0Vec a s θ + (mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2 =
            (e2Iso θ q + t0Vec a s θ) + ((mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2) := by abel
        dsimp only; rw [h1]
        linarith [norm_add_le (e2Iso θ q + t0Vec a s θ) ((mn.1 : ℝ) • L1 + (mn.2 : ℝ) • L2)]
    -- Use pairwise disjointness directly from tile1_injective, tile2_injective, tile1_ne_tile2
    have hdisj_I1 : (S_r : Set (ℤ × ℤ)).PairwiseDisjoint I1 := by
      intro x _ y _ hxy
      have hne : tile1 a b h s θ x.1 x.2 ≠ tile1 a b h s θ y.1 y.2 := fun heq => by
        have ⟨h1, h2⟩ := tile1_injective ha hh hp heq
        exact hxy (Prod.ext h1 h2)
      -- shift to origin and use disjoint_tile1_zero
      have hdiff : y.1 + -x.1 ≠ 0 ∨ y.2 + -x.2 ≠ 0 := by
        by_contra h0; push Not at h0
        exact hxy (Prod.ext (by omega) (by omega))
      have hd0 := disjoint_tile1_zero ha hh hp hdiff
      rw [Function.onFun, Set.disjoint_left]
      intro p hp1 hp2
      have hp1' := interior_subset hp1
      have hp2' := interior_subset hp2
      let u := ((-x.1 : ℤ) : ℝ) • L1 + ((-x.2 : ℤ) : ℝ) • L2
      have h1 : p + u ∈ tile1 a b h s θ 0 0 := by
        have := tile1_shift a b h s θ x.1 x.2 (-x.1) (-x.2)
        simp only [add_neg_cancel] at this
        rw [← this]; exact ⟨p, hp1', by simp [u, L1, L2, add_assoc]⟩
      have h2 : p + u ∈ tile1 a b h s θ (y.1 + -x.1) (y.2 + -x.2) := by
        have := tile1_shift a b h s θ y.1 y.2 (-x.1) (-x.2)
        rw [← this]; exact ⟨p, hp2', by simp [u, L1, L2, add_assoc]⟩
      exact Set.disjoint_left.mp hd0 h1 h2
    have hdisj_I2 : (S_r : Set (ℤ × ℤ)).PairwiseDisjoint I2 := by
      intro x _ y _ hxy
      have hdiff : y.1 + -x.1 ≠ 0 ∨ y.2 + -x.2 ≠ 0 := by
        by_contra h0; push Not at h0
        exact hxy (Prod.ext (by omega) (by omega))
      have hd0 := disjoint_tile2_zero ha hh hp hdiff
      rw [Function.onFun, Set.disjoint_left]
      intro p hp1 hp2
      have hp1' := interior_subset hp1
      have hp2' := interior_subset hp2
      let u := ((-x.1 : ℤ) : ℝ) • L1 + ((-x.2 : ℤ) : ℝ) • L2
      have h1 : p + u ∈ tile2 a b h s θ 0 0 := by
        have := tile2_shift a b h s θ x.1 x.2 (-x.1) (-x.2)
        simp only [add_neg_cancel] at this
        rw [← this]; exact ⟨p, hp1', by simp [u, L1, L2, add_assoc]⟩
      have h2 : p + u ∈ tile2 a b h s θ (y.1 + -x.1) (y.2 + -x.2) := by
        have := tile2_shift a b h s θ y.1 y.2 (-x.1) (-x.2)
        rw [← this]; exact ⟨p, hp2', by simp [u, L1, L2, add_assoc]⟩
      exact Set.disjoint_left.mp hd0 h1 h2
    have hdisj_12 : Disjoint (⋃ mn ∈ S_r, I1 mn) (⋃ mn ∈ S_r, I2 mn) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      rw [Set.mem_iUnion₂] at hp1 hp2
      rcases hp1 with ⟨x, _, hpx⟩
      rcases hp2 with ⟨y, _, hpy⟩
      have hd0 := (tile1_vs_tile2_zero ha hh hp (y.1 + -x.1) (y.2 + -x.2)).1
      let u := ((-x.1 : ℤ) : ℝ) • L1 + ((-x.2 : ℤ) : ℝ) • L2
      have h1 : p + u ∈ interior (tile1 a b h s θ 0 0) := by
        have hsh := tile1_shift a b h s θ x.1 x.2 (-x.1) (-x.2)
        simp only [add_neg_cancel] at hsh
        have heq : tile1 a b h s θ 0 0 = (fun z => z + u) '' tile1 a b h s θ x.1 x.2 := by
          rw [← hsh]; ext z; simp [u, L1, L2, add_assoc]
        rw [heq, interior_image_add_right]
        exact ⟨p, hpx, rfl⟩
      have h2 : p + u ∈ interior (tile2 a b h s θ (y.1 + -x.1) (y.2 + -x.2)) := by
        have hsh := tile2_shift a b h s θ y.1 y.2 (-x.1) (-x.2)
        have heq : tile2 a b h s θ (y.1 + -x.1) (y.2 + -x.2) = (fun z => z + u) '' tile2 a b h s θ y.1 y.2 := by
          rw [← hsh]; ext z; simp [u, L1, L2, add_assoc]
        rw [heq, interior_image_add_right]
        exact ⟨p, hpy, rfl⟩
      exact Set.disjoint_left.mp hd0 h1 h2
    have hvol_I1 : volume (⋃ mn ∈ S_r, I1 mn) = (S_r.card : ℝ≥0∞) := by
      rw [measure_biUnion_finset hdisj_I1 (fun _ _ => isOpen_interior.measurableSet)]
      calc ∑ mn ∈ S_r, volume (I1 mn) = ∑ _mn ∈ S_r, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun mn _ => volume_tile1_interior ha hh hah mn.1 mn.2
        _ = (S_r.card : ℝ≥0∞) := by simp
    have hvol_I2 : volume (⋃ mn ∈ S_r, I2 mn) = (S_r.card : ℝ≥0∞) := by
      rw [measure_biUnion_finset hdisj_I2 (fun _ _ => isOpen_interior.measurableSet)]
      calc ∑ mn ∈ S_r, volume (I2 mn) = ∑ _mn ∈ S_r, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun mn _ => volume_tile2_interior ha hh hah mn.1 mn.2
        _ = (S_r.card : ℝ≥0∞) := by simp
    have hvol_pack : (S_r.card : ℝ≥0∞) * 2 ≤ volume ((⋃₀ packingSet a b h s θ) ∩ Metric.ball (0 : Plane) r) := by
      calc (S_r.card : ℝ≥0∞) * 2 = volume (⋃ mn ∈ S_r, I1 mn) + volume (⋃ mn ∈ S_r, I2 mn) := by
            rw [hvol_I1, hvol_I2, mul_two]
        _ = volume ((⋃ mn ∈ S_r, I1 mn) ∪ (⋃ mn ∈ S_r, I2 mn)) := by
            rw [measure_union hdisj_12 (Finset.measurableSet_biUnion S_r (fun _ _ => isOpen_interior.measurableSet))]
        _ ≤ volume ((⋃₀ packingSet a b h s θ) ∩ Metric.ball (0 : Plane) r) := measure_mono hsub_union
    -- Step 3: combine bounds and cancel volume (ball 0 1)
    have hreal_ineq : ρ_real * A * r ^ 2 ≤ 2 * (r - 2 * D) ^ 2 := by
      have h1 : 4 * D < (1 - ρ_real * A / 2) * r := by
        have hR : 4 * D / (1 - ρ_real * A / 2) < r := by linarith
        linarith [(div_lt_iff₀ hgap).mp hR]
      have h2 : (r - 2 * D) ^ 2 ≥ r ^ 2 - 4 * D * r := by nlinarith
      nlinarith [sq_nonneg r]
    have hkey : ENNReal.ofReal ρ_real * volume (Metric.ball (0 : Plane) r) ≤
        volume ((⋃₀ packingSet a b h s θ) ∩ Metric.ball (0 : Plane) r) := by
      have hA_ne0 : ENNReal.ofReal A ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hA_pos)
      have hA_top : ENNReal.ofReal A ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmul : ENNReal.ofReal ρ_real * ENNReal.ofReal A * volume (Metric.ball (0 : Plane) r) ≤
          2 * volume (Metric.ball (0 : Plane) (r - 2 * D)) := by
        rw [volume_ball_plane hr_pos, volume_ball_plane (by linarith : 0 < r - 2 * D)]
        rw [← mul_assoc, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ zero_le
        have h1 : ENNReal.ofReal ρ_real * ENNReal.ofReal A * ENNReal.ofReal (r ^ 2) =
            ENNReal.ofReal (ρ_real * A * r ^ 2) := by
          by_cases hρ0 : 0 ≤ ρ_real
          · rw [← ENNReal.ofReal_mul hρ0, ← ENNReal.ofReal_mul (mul_nonneg hρ0 (le_of_lt hA_pos))]
          · push Not at hρ0
            rw [ENNReal.ofReal_of_nonpos (le_of_lt hρ0), zero_mul, zero_mul,
              ENNReal.ofReal_of_nonpos (by nlinarith [mul_nonneg (le_of_lt hA_pos) (sq_nonneg r)])]
        have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal ((r - 2 * D) ^ 2) = ENNReal.ofReal (2 * (r - 2 * D) ^ 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        rw [h1, h2]
        exact ENNReal.ofReal_le_ofReal hreal_ineq
      have hmul2 : ENNReal.ofReal A * (ENNReal.ofReal ρ_real * volume (Metric.ball (0 : Plane) r)) ≤
          ENNReal.ofReal A * volume ((⋃₀ packingSet a b h s θ) ∩ Metric.ball (0 : Plane) r) := by
        calc ENNReal.ofReal A * (ENNReal.ofReal ρ_real * volume (Metric.ball (0 : Plane) r))
            = ENNReal.ofReal ρ_real * ENNReal.ofReal A * volume (Metric.ball (0 : Plane) r) := by ring
          _ ≤ 2 * volume (Metric.ball (0 : Plane) (r - 2 * D)) := hmul
          _ ≤ 2 * ((S_r.card : ℝ≥0∞) * ENNReal.ofReal A) := mul_le_mul_of_nonneg_left hvol_cov zero_le
          _ = ENNReal.ofReal A * ((S_r.card : ℝ≥0∞) * 2) := by ring
          _ ≤ ENNReal.ofReal A * volume ((⋃₀ packingSet a b h s θ) ∩ Metric.ball (0 : Plane) r) :=
              mul_le_mul_of_nonneg_left hvol_pack zero_le
      exact (ENNReal.mul_le_mul_iff_right hA_ne0 hA_top).mp hmul2
    have hbr_ne0 : volume (Metric.ball (0 : Plane) r) ≠ 0 := ne_of_gt (Metric.measure_ball_pos volume 0 hr_pos)
    have hbr_top : volume (Metric.ball (0 : Plane) r) ≠ ⊤ := ne_of_lt measure_ball_lt_top
    exact (ENNReal.le_div_iff_mul_le (Or.inl hbr_ne0) (Or.inl hbr_top)).mpr hkey
  have hle_lim : ENNReal.ofReal ρ_real ≤ OMA.S_mo_421333.upperDensity (packingSet a b h s θ) := by
    unfold OMA.S_mo_421333.upperDensity
    exact Filter.le_limsup_of_frequently_le hev.frequently
  exact lt_of_lt_of_le hρ_lt hle_lim

end OMA_mo_421333

theorem OMA.solution : type_of% @OMA.S_mo_421333.main := by
  intro T hT ρ hρ
  rcases OMA_mo_421333.exists_isometry_std_triangle hT with ⟨e, a, b, h, ha, hh, hah, heT⟩
  have hρ_top : ρ ≠ ⊤ := ne_top_of_lt hρ
  have hρ_real_lt : ρ.toReal < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hρ
    simpa using this
  set ρ_mid : ℝ := (ρ.toReal + 1) / 2 with hρ_mid_def
  have hρ_mid_lt1 : ρ_mid < 1 := by linarith [hρ_mid_def]
  have hρ_lt_mid : ρ < ENNReal.ofReal ρ_mid := by
    rw [← ENNReal.ofReal_toReal hρ_top]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith [hρ_mid_def, ENNReal.toReal_nonneg (a := ρ)]) |>.mpr (by linarith [hρ_mid_def])
  let s : ℝ := min (1 / 16) ((1 - ρ_mid) / 4)
  have hs0 : 0 < s := by simp only [s, lt_min_iff]; exact ⟨by norm_num, by linarith⟩
  have hs1 : s < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hρ_bound : ρ_mid < 1 / (1 + 3 * s ^ 2) := by
    have hden : 0 < 1 + 3 * s ^ 2 := by positivity
    rw [lt_div_iff₀ hden]
    have hs_le1 : s ≤ 1 / 16 := min_le_left _ _
    have hs_le2 : s ≤ (1 - ρ_mid) / 4 := min_le_right _ _
    have h3s2 : 3 * s ^ 2 < 1 - ρ_mid := by nlinarith
    have hρ_mid_pos : 0 < ρ_mid := by linarith [hρ_mid_def, ENNReal.toReal_nonneg (a := ρ)]
    nlinarith
  rcases OMA_mo_421333.exists_goodParams ha hh hah hs0 hs1 hρ_bound with ⟨θ, hp⟩
  have hpack_std := OMA_mo_421333.isConstrainedRigidPacking_stdTri ha hh hs0 (by linarith) hp
  have hdens := OMA_mo_421333.upperDensity_gt_of_goodParams ha hh hah hp hρ_lt_mid
  refine ⟨OMA_mo_421333.packingSet a b h s θ, ?_, hdens⟩
  refine ⟨?_, hpack_std.disjointInteriors, hpack_std.pointContacts, hpack_std.rigid⟩
  intro A hA
  rcases hpack_std.congruent A hA with ⟨eA, heA⟩
  refine ⟨e.trans eA, ?_⟩
  have hcomp : (e.trans eA) '' T = eA '' (e '' T) := by
    rw [show (e.trans eA : OMA.S_mo_421333.Plane → OMA.S_mo_421333.Plane) = eA ∘ e from rfl, Set.image_comp]
  rw [hcomp, heT, heA]
