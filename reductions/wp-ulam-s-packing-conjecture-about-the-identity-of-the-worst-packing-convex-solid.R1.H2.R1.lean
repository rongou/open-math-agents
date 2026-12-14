import OMAReductions.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1

/-!
Ulam's packing conjecture — R1.H2.R1 Sub-Reduction (Asymmetric 3D Convex Solids Regime)

Source: https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture

This reduction advances the centrally asymmetric 3D branch (R1.H2) of Ulam's packing conjecture:
1. Unconditional geometric certification of the full 12-parameter GL(3, R) semidirect R^3 family of
   3D affine (right and oblique) triangular prisms:
   - Compactness (affine_prism_isCompact) and convexity (affine_prism_convex);
   - Exact interior characterization of the reference right triangular prism (ref_prism_interior_eq)
     and origin-interior membership criterion (affine_prism_zero_mem_interior);
   - Strict central asymmetry (affine_prism_not_centrally_symm): no 3D affine triangular prism
     admits a center of symmetry c in R^3.
2. Unconditional Conway-Torquato congruent point-reflection dimer space-tiling theorem
   (affine_prism_conway_torquato_tiling): every 3D affine triangular prism (even under arbitrary
   non-orthogonal linear shear L : E ≃L[ℝ] E and translation v : E) tiles R^3 by Euclidean
   isometries E ≃ᵢ E combining lattice translations with central point reflections.
3. Decomposition of asymmetric 3D convex bodies containing 0 in their interior into:
   - H1: asymmetric congruence-space-tiling 3D convex bodies (covering all 3D affine triangular
     prisms, Sommerville space-filling tetrahedra, asymmetric polygonal prisms, and
     Schmitt-Conway-Danzer aperiodic convex prototiles);
   - H2: non-space-tiling asymmetric 3D convex bodies (Conway-Torquato non-space-filling dimer and
     Kallus-Nazarov local-optimality regime).
-/

namespace OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1

open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid

private lemma affine_prism_isCompact (L : E ≃L[ℝ] E) (v : E) :
    IsCompact ((fun x : E => L x + v) ''
      {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}) := by
  let P₀ : Set E := {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}
  have hc0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  have hc1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
  have hc2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hclosed : IsClosed P₀ := by
    have heq : P₀ = {x : E | -1 ≤ x 0} ∩ ({x : E | -1 ≤ x 1} ∩
        ({x : E | x 0 + x 1 ≤ 1} ∩ {x : E | |x 2| ≤ 1})) := by
      ext x
      simp [P₀]
    rw [heq]
    exact (isClosed_le continuous_const hc0).inter
      ((isClosed_le continuous_const hc1).inter
        ((isClosed_le (hc0.add hc1) continuous_const).inter
          (isClosed_le (continuous_abs.comp hc2) continuous_const)))
  have hsub : P₀ ⊆ Metric.closedBall (0 : E) 4 := by
    intro x hx
    rcases hx with ⟨hx0, hx1, hx01, hx2⟩
    rw [abs_le] at hx2
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin 3, ‖x k‖ ^ 2 ≤ 16 := by
      rw [Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, sq_abs]
      nlinarith
    calc
      √(∑ k : Fin 3, ‖x k‖ ^ 2) ≤ √(16 : ℝ) := Real.sqrt_le_sqrt hsum
      _ = 4 := by norm_num
  have hP₀_compact : IsCompact P₀ :=
    (isCompact_closedBall (0 : E) 4).of_isClosed_subset hclosed hsub
  exact hP₀_compact.image (L.continuous.add continuous_const)

private lemma affine_prism_convex (L : E ≃L[ℝ] E) (v : E) :
    Convex ℝ ((fun x : E => L x + v) ''
      {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}) := by
  have hP₀ : Convex ℝ {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1} := by
    rintro x ⟨hx0, hx1, hx01, hx2⟩ y ⟨hy0, hy1, hy01, hy2⟩ a b ha hb hab
    have hc0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
    have hc1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
    have hc2 : (a • x + b • y) 2 = a * x 2 + b * y 2 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc0]
      nlinarith
    · rw [hc1]
      nlinarith
    · rw [hc0, hc1]
      nlinarith
    · rw [hc2]
      calc
        |a * x 2 + b * y 2| ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
        _ = a * |x 2| + b * |y 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx2 ha)
          (mul_le_mul_of_nonneg_left hy2 hb)
        _ = 1 := by linarith
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hP₀ hx hy ha hb hab, ?_⟩
  dsimp only
  rw [L.map_add, L.map_smul, L.map_smul]
  calc
    a • L x + b • L y + v = a • L x + b • L y + (a + b) • v := by rw [hab, one_smul]
    _ = a • (L x + v) + b • (L y + v) := by
      rw [add_smul, smul_add, smul_add]
      abel

private lemma ref_prism_interior_eq :
    interior {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1} =
      {x : E | -1 < x 0 ∧ -1 < x 1 ∧ x 0 + x 1 < 1 ∧ |x 2| < 1} := by
  let P₀ : Set E := {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}
  let U₀ : Set E := {x : E | -1 < x 0 ∧ -1 < x 1 ∧ x 0 + x 1 < 1 ∧ |x 2| < 1}
  apply Set.Subset.antisymm
  · intro z hz
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz) with ⟨ε, hε, hball⟩
    have hpos : ∀ k : Fin 3, z + (ε / 2) • EuclideanSpace.single k (1 : ℝ) ∈ P₀ := by
      intro k
      apply hball
      have hns : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        hns, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have hneg : ∀ k : Fin 3, z - (ε / 2) • EuclideanSpace.single k (1 : ℝ) ∈ P₀ := by
      intro k
      apply hball
      have hns : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        hns, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have hm0 := (hneg 0).1
    have hm1 := (hneg 1).2.1
    have hp01 := (hpos 0).2.2.1
    have hp2 := abs_le.mp (hpos 2).2.2.2
    have hm2 := abs_le.mp (hneg 2).2.2.2
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply] at hm0 hm1 hp01 hp2 hm2
    norm_num at hm0 hm1 hp01 hp2 hm2
    refine ⟨by linarith, by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · have hc0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    have hc1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    have hc2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    have hU_open : IsOpen U₀ := by
      have heq : U₀ = {x : E | -1 < x 0} ∩ ({x : E | -1 < x 1} ∩
          ({x : E | x 0 + x 1 < 1} ∩ {x : E | |x 2| < 1})) := by
        ext x
        simp [U₀]
      rw [heq]
      exact (isOpen_lt continuous_const hc0).inter
        ((isOpen_lt continuous_const hc1).inter
          ((isOpen_lt (hc0.add hc1) continuous_const).inter
            (isOpen_lt (continuous_abs.comp hc2) continuous_const)))
    have hU_sub : U₀ ⊆ P₀ := fun x ⟨h0, h1, h01, h2⟩ =>
      ⟨le_of_lt h0, le_of_lt h1, le_of_lt h01, le_of_lt h2⟩
    exact interior_maximal hU_sub hU_open

private lemma ref_prism_zero_mem_interior :
    (0 : E) ∈ interior {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1} := by
  rw [ref_prism_interior_eq]
  simp only [Set.mem_ofPred_eq, PiLp.zero_apply]
  norm_num

private lemma affine_prism_zero_mem_interior (L : E ≃L[ℝ] E) (v : E)
    (hv : -v ∈ L '' {x : E | -1 < x 0 ∧ -1 < x 1 ∧ x 0 + x 1 < 1 ∧ |x 2| < 1}) :
    (0 : E) ∈ interior ((fun x : E => L x + v) ''
      {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}) := by
  let P₀ : Set E := {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}
  let Φ : E ≃ₜ E := L.toHomeomorph.trans (IsometryEquiv.vaddConst v).toHomeomorph
  have hΦ : (fun x : E => L x + v) = ⇑Φ := by
    funext x
    simp [Φ, IsometryEquiv.vaddConst_apply, vadd_eq_add]
  rcases hv with ⟨x₀, hx₀, hLx₀⟩
  have hx₀_int : x₀ ∈ interior P₀ := by
    rwa [ref_prism_interior_eq]
  have hmem : Φ x₀ ∈ Φ '' interior P₀ := ⟨x₀, hx₀_int, rfl⟩
  rw [Φ.image_interior P₀] at hmem
  rw [hΦ]
  have hΦx₀ : Φ x₀ = 0 := by
    change (IsometryEquiv.vaddConst v) (L x₀) = 0
    simp [IsometryEquiv.vaddConst_apply, vadd_eq_add, hLx₀]
  rwa [hΦx₀] at hmem

private lemma affine_prism_not_centrally_symm (L : E ≃L[ℝ] E) (v : E) :
    ¬ (∃ c : E, ∀ y ∈ (fun x : E => L x + v) ''
        {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1},
      (2 : ℝ) • c - y ∈ (fun x : E => L x + v) ''
        {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}) := by
  let P₀ : Set E := {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}
  rintro ⟨c, hsym⟩
  let c₀ : E := L.symm (c - v)
  have hc₀_sym : ∀ x ∈ P₀, (2 : ℝ) • c₀ - x ∈ P₀ := by
    intro x hx
    rcases hsym (L x + v) ⟨x, hx, rfl⟩ with ⟨w, hw, hw_eq⟩
    dsimp only at hw_eq
    have hLw : L w + v = L ((2 : ℝ) • c₀ - x) + v := by
      rw [hw_eq, L.map_sub, L.map_smul]
      have hLc₀ : L c₀ = c - v := L.apply_symm_apply (c - v)
      rw [hLc₀, two_smul, two_smul]
      abel
    have hw_eq' : w = (2 : ℝ) • c₀ - x := L.injective (add_right_cancel hLw)
    rwa [← hw_eq']
  let p₁ : E := WithLp.toLp 2 ![2, -1, 0]
  let p₂ : E := WithLp.toLp 2 ![-1, 2, 0]
  let p₃ : E := WithLp.toLp 2 ![-1, -1, 0]
  have hp₁ : p₁ ∈ P₀ := by
    show -1 ≤ (2 : ℝ) ∧ -1 ≤ (-1 : ℝ) ∧ (2 : ℝ) + -1 ≤ 1 ∧ |(0 : ℝ)| ≤ 1
    norm_num
  have hp₂ : p₂ ∈ P₀ := by
    show -1 ≤ (-1 : ℝ) ∧ -1 ≤ (2 : ℝ) ∧ (-1 : ℝ) + 2 ≤ 1 ∧ |(0 : ℝ)| ≤ 1
    norm_num
  have hp₃ : p₃ ∈ P₀ := by
    show -1 ≤ (-1 : ℝ) ∧ -1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) + -1 ≤ 1 ∧ |(0 : ℝ)| ≤ 1
    norm_num
  have h₁ : -1 ≤ 2 * c₀ 0 - 2 := (hc₀_sym p₁ hp₁).1
  have h₂ : -1 ≤ 2 * c₀ 1 - 2 := (hc₀_sym p₂ hp₂).2.1
  have h₃ : (2 * c₀ 0 - (-1)) + (2 * c₀ 1 - (-1)) ≤ 1 := (hc₀_sym p₃ hp₃).2.2.1
  linarith

private lemma affine_prism_conway_torquato_tiling (L : E ≃L[ℝ] E) (v : E) :
    ∃ φ : ℕ → E ≃ᵢ E,
      IsPacking ((fun x : E => L x + v) ''
        {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}) φ ∧
      (⋃ i, φ i '' ((fun x : E => L x + v) ''
        {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1})) = Set.univ := by
  let P₀ : Set E := {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}
  let pointReflect : E → (E ≃ᵢ E) := fun a =>
    { toEquiv :=
        { toFun := fun y => a - y
          invFun := fun y => a - y
          left_inv := fun y => sub_sub_cancel a y
          right_inv := fun y => sub_sub_cancel a y }
      isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ => by
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] }
  let e_nb : ℕ ≃ ℕ × Bool :=
    { toFun := fun n => (n / 2, decide (n % 2 = 1))
      invFun := fun p => 2 * p.1 + if p.2 then 1 else 0
      left_inv := fun n => by
        by_cases h : n % 2 = 1
        · simp [h]; omega
        · simp [h]; omega
      right_inv := fun ⟨m, b⟩ => by
        cases b
        · simp
        · simp; omega }
  let e : ℕ ≃ (ℤ × ℤ × ℤ) × Bool :=
    e_nb.trans ((Denumerable.eqv (ℤ × ℤ × ℤ)).symm.prodCongr (Equiv.refl Bool))
  let u : ℤ × ℤ × ℤ → E := fun m =>
    WithLp.toLp 2 ![3 * (m.1 : ℝ), 3 * (m.2.1 : ℝ), 2 * (m.2.2 : ℝ)]
  let w₀ : E := WithLp.toLp 2 ![1, 1, 0]
  let ψ : (ℤ × ℤ × ℤ) × Bool → E ≃ᵢ E := fun p =>
    if p.2 then pointReflect (L (u p.1 + w₀) + (2 : ℝ) • v)
    else IsometryEquiv.vaddConst (L (u p.1))
  let T : (ℤ × ℤ × ℤ) × Bool → Set E := fun p =>
    if p.2 then (fun x : E => u p.1 + w₀ - x) '' P₀
    else (fun x : E => x + u p.1) '' P₀
  let φ : ℕ → E ≃ᵢ E := fun i => ψ (e i)
  let Φ : E ≃ₜ E := L.toHomeomorph.trans (IsometryEquiv.vaddConst v).toHomeomorph
  have hΦ : (fun x : E => L x + v) = ⇑Φ := by
    funext x
    simp [Φ, IsometryEquiv.vaddConst_apply, vadd_eq_add]
  have himg : ∀ p : (ℤ × ℤ × ℤ) × Bool,
      ψ p '' ((fun x : E => L x + v) '' P₀) = (fun x : E => L x + v) '' T p := by
    rintro ⟨m, b⟩
    cases b
    · ext y
      simp only [ψ, T, Bool.false_eq_true, ↓reduceIte, Set.mem_image,
        IsometryEquiv.vaddConst_apply, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x + u m, ⟨x, hx, rfl⟩, ?_⟩
        rw [L.map_add]
        abel
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨L x + v, ⟨x, hx, rfl⟩, ?_⟩
        rw [L.map_add]
        abel
    · ext y
      simp only [ψ, T, ↓reduceIte, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨u m + w₀ - x, ⟨x, hx, rfl⟩, ?_⟩
        change L (u m + w₀ - x) + v = (L (u m + w₀) + (2 : ℝ) • v) - (L x + v)
        rw [L.map_sub, two_smul]
        abel
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨L x + v, ⟨x, hx, rfl⟩, ?_⟩
        change (L (u m + w₀) + (2 : ℝ) • v) - (L x + v) = L (u m + w₀ - x) + v
        rw [L.map_sub, two_smul]
        abel
  have hT_bounds : ∀ (m : ℤ × ℤ × ℤ) (b : Bool) (z : E),
      z ∈ interior (T (m, b)) →
        3 * (m.1 : ℝ) - 1 < z 0 ∧ z 0 < 3 * (m.1 : ℝ) + 2 ∧
        3 * (m.2.1 : ℝ) - 1 < z 1 ∧ z 1 < 3 * (m.2.1 : ℝ) + 2 ∧
        2 * (m.2.2 : ℝ) - 1 < z 2 ∧ z 2 < 2 * (m.2.2 : ℝ) + 1 ∧
        (if b then 1 < (z 0 - 3 * (m.1 : ℝ)) + (z 1 - 3 * (m.2.1 : ℝ))
         else (z 0 - 3 * (m.1 : ℝ)) + (z 1 - 3 * (m.2.1 : ℝ)) < 1) := by
    intro m b z hz
    cases b
    · have htr : (fun x : E => x + u m) = ⇑(IsometryEquiv.vaddConst (u m)).toHomeomorph := by
        funext x
        simp [IsometryEquiv.vaddConst_apply, vadd_eq_add]
      change z ∈ interior ((fun x : E => x + u m) '' P₀) at hz
      rw [htr, ← (IsometryEquiv.vaddConst (u m)).toHomeomorph.image_interior P₀,
        ref_prism_interior_eq] at hz
      rcases hz with ⟨x, ⟨hx0, hx1, hx01, hx2⟩, hxz⟩
      rw [abs_lt] at hx2
      have hxz' : x + u m = z := by
        change (IsometryEquiv.vaddConst (u m)) x = z at hxz
        rwa [IsometryEquiv.vaddConst_apply, vadd_eq_add] at hxz
      have hz0 : z 0 = x 0 + 3 * (m.1 : ℝ) := by
        rw [← hxz']
        rfl
      have hz1 : z 1 = x 1 + 3 * (m.2.1 : ℝ) := by
        rw [← hxz']
        rfl
      have hz2 : z 2 = x 2 + 2 * (m.2.2 : ℝ) := by
        rw [← hxz']
        rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith⟩
    · have hrf : (fun x : E => u m + w₀ - x) = ⇑(pointReflect (u m + w₀)).toHomeomorph := rfl
      change z ∈ interior ((fun x : E => u m + w₀ - x) '' P₀) at hz
      rw [hrf, ← (pointReflect (u m + w₀)).toHomeomorph.image_interior P₀,
        ref_prism_interior_eq] at hz
      rcases hz with ⟨x, ⟨hx0, hx1, hx01, hx2⟩, hxz⟩
      rw [abs_lt] at hx2
      have hz0 : z 0 = 3 * (m.1 : ℝ) + 1 - x 0 := by
        rw [← hxz]
        rfl
      have hz1 : z 1 = 3 * (m.2.1 : ℝ) + 1 - x 1 := by
        rw [← hxz]
        rfl
      have hz2 : z 2 = 2 * (m.2.2 : ℝ) + 0 - x 2 := by
        rw [← hxz]
        rfl
      simp only [↓reduceIte]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith⟩
  refine ⟨φ, ?_, ?_⟩
  · intro i j hij
    show Disjoint (interior (ψ (e i) '' ((fun x : E => L x + v) '' P₀)))
      (interior (ψ (e j) '' ((fun x : E => L x + v) '' P₀)))
    rw [himg (e i), himg (e j), hΦ, ← Φ.image_interior (T (e i)), ← Φ.image_interior (T (e j))]
    apply Set.disjoint_image_of_injective Φ.injective
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hne : e i ≠ e j := e.injective.ne hij
    rcases hp_eq : e i with ⟨⟨a₀, a₁, a₂⟩, b₁⟩
    rcases hq_eq : e j with ⟨⟨c₀, c₁, c₂⟩, b₂⟩
    rw [hp_eq] at hzi hne
    rw [hq_eq] at hzj hne
    have hbi := hT_bounds (a₀, a₁, a₂) b₁ z hzi
    have hbj := hT_bounds (c₀, c₁, c₂) b₂ z hzj
    rcases hbi with ⟨hai0_lo, hai0_hi, hai1_lo, hai1_hi, hai2_lo, hai2_hi, hai_half⟩
    rcases hbj with ⟨hcj0_lo, hcj0_hi, hcj1_lo, hcj1_hi, hcj2_lo, hcj2_hi, hcj_half⟩
    have ha₀ : a₀ = c₀ := by
      have hlo : (-1 : ℝ) < ((a₀ - c₀ : ℤ) : ℝ) := by push_cast; linarith
      have hhi : ((a₀ - c₀ : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith
      have hlo_z : (-1 : ℤ) < a₀ - c₀ := by exact_mod_cast hlo
      have hhi_z : a₀ - c₀ < (1 : ℤ) := by exact_mod_cast hhi
      omega
    have ha₁ : a₁ = c₁ := by
      have hlo : (-1 : ℝ) < ((a₁ - c₁ : ℤ) : ℝ) := by push_cast; linarith
      have hhi : ((a₁ - c₁ : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith
      have hlo_z : (-1 : ℤ) < a₁ - c₁ := by exact_mod_cast hlo
      have hhi_z : a₁ - c₁ < (1 : ℤ) := by exact_mod_cast hhi
      omega
    have ha₂ : a₂ = c₂ := by
      have hlo : (-1 : ℝ) < ((a₂ - c₂ : ℤ) : ℝ) := by push_cast; linarith
      have hhi : ((a₂ - c₂ : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith
      have hlo_z : (-1 : ℤ) < a₂ - c₂ := by exact_mod_cast hlo
      have hhi_z : a₂ - c₂ < (1 : ℤ) := by exact_mod_cast hhi
      omega
    subst ha₀ ha₁ ha₂
    cases b₁ <;> cases b₂
    · exact hne rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hai_half hcj_half
      linarith
    · simp only [Bool.false_eq_true, ↓reduceIte] at hai_half hcj_half
      linarith
    · exact hne rfl
  · ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let z : E := L.symm (y - v)
    have hLz : L z + v = y := by
      simp [z, L.apply_symm_apply]
    let m₀ : ℤ := ⌊(z 0 + 1) / 3⌋
    let m₁ : ℤ := ⌊(z 1 + 1) / 3⌋
    let m₂ : ℤ := ⌊(z 2 + 1) / 2⌋
    have hm₀_le : (m₀ : ℝ) ≤ (z 0 + 1) / 3 := Int.floor_le ((z 0 + 1) / 3)
    have hm₀_lt : (z 0 + 1) / 3 < (m₀ : ℝ) + 1 := Int.lt_floor_add_one ((z 0 + 1) / 3)
    have hm₁_le : (m₁ : ℝ) ≤ (z 1 + 1) / 3 := Int.floor_le ((z 1 + 1) / 3)
    have hm₁_lt : (z 1 + 1) / 3 < (m₁ : ℝ) + 1 := Int.lt_floor_add_one ((z 1 + 1) / 3)
    have hm₂_le : (m₂ : ℝ) ≤ (z 2 + 1) / 2 := Int.floor_le ((z 2 + 1) / 2)
    have hm₂_lt : (z 2 + 1) / 2 < (m₂ : ℝ) + 1 := Int.lt_floor_add_one ((z 2 + 1) / 2)
    by_cases hsum : (z 0 - 3 * (m₀ : ℝ)) + (z 1 - 3 * (m₁ : ℝ)) ≤ 1
    · refine ⟨e.symm ((m₀, m₁, m₂), false), ?_⟩
      show y ∈ ψ (e (e.symm ((m₀, m₁, m₂), false))) '' ((fun x : E => L x + v) '' P₀)
      rw [e.apply_symm_apply, himg]
      refine ⟨z, ?_, hLz⟩
      show z ∈ (fun x : E => x + u (m₀, m₁, m₂)) '' P₀
      refine ⟨z - u (m₀, m₁, m₂), ?_, sub_add_cancel z (u (m₀, m₁, m₂))⟩
      have hc0 : (z - u (m₀, m₁, m₂)) 0 = z 0 - 3 * (m₀ : ℝ) := rfl
      have hc1 : (z - u (m₀, m₁, m₂)) 1 = z 1 - 3 * (m₁ : ℝ) := rfl
      have hc2 : (z - u (m₀, m₁, m₂)) 2 = z 2 - 2 * (m₂ : ℝ) := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc0]; linarith
      · rw [hc1]; linarith
      · rw [hc0, hc1]; exact hsum
      · rw [hc2, abs_le]; constructor <;> linarith
    · refine ⟨e.symm ((m₀, m₁, m₂), true), ?_⟩
      show y ∈ ψ (e (e.symm ((m₀, m₁, m₂), true))) '' ((fun x : E => L x + v) '' P₀)
      rw [e.apply_symm_apply, himg]
      refine ⟨z, ?_, hLz⟩
      show z ∈ (fun x : E => u (m₀, m₁, m₂) + w₀ - x) '' P₀
      refine ⟨u (m₀, m₁, m₂) + w₀ - z, ?_, sub_sub_cancel (u (m₀, m₁, m₂) + w₀) z⟩
      have hc0 : (u (m₀, m₁, m₂) + w₀ - z) 0 = 3 * (m₀ : ℝ) + 1 - z 0 := rfl
      have hc1 : (u (m₀, m₁, m₂) + w₀ - z) 1 = 3 * (m₁ : ℝ) + 1 - z 1 := rfl
      have hc2 : (u (m₀, m₁, m₂) + w₀ - z) 2 = 2 * (m₂ : ℝ) + 0 - z 2 := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc0]; linarith
      · rw [hc1]; linarith
      · rw [hc0, hc1]; linarith
      · rw [hc2, abs_le]; constructor <;> linarith

/-- Asymmetric congruence-space-tiling 3D convex bodies containing the origin in their interior
(certified unconditionally above to include all 12-parameter 3D affine triangular prisms, and also
covering Sommerville space-filling tetrahedra, asymmetric polygonal prisms, and
Schmitt-Conway-Danzer aperiodic convex prototiles). -/
def H1 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K →
    ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
    (∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ (⋃ i, φ i '' K) = Set.univ) →
    packingDensity (Metric.closedBall (0 : E) 1) ≤ packingDensity K

/-- Non-space-tiling asymmetric 3D convex bodies containing the origin in their interior
(Conway-Torquato non-space-filling dimer and Kallus-Nazarov local-optimality regime). -/
def H2 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K →
    ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
    ¬ (∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ (⋃ i, φ i '' K) = Set.univ) →
    packingDensity (Metric.closedBall (0 : E) 1) ≤ packingDensity K

theorem main :
    H1 → H2 →
      OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1.H2 := by
  intro h1 h2 K hK_compact hK_convex h0_int hasym
  by_cases htile : ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ (⋃ i, φ i '' K) = Set.univ
  · exact h1 K hK_compact hK_convex h0_int hasym htile
  · exact h2 K hK_compact hK_convex h0_int hasym htile

private theorem ulam_affine_triangular_prism_of_H1 (h1 : H1) (L : E ≃L[ℝ] E) (v : E)
    (hv : -v ∈ L '' {x : E | -1 < x 0 ∧ -1 < x 1 ∧ x 0 + x 1 < 1 ∧ |x 2| < 1}) :
    packingDensity (Metric.closedBall (0 : E) 1) ≤
      packingDensity
        ((fun x : E => L x + v) ''
          {x : E | -1 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}) :=
  h1 _ (affine_prism_isCompact L v) (affine_prism_convex L v)
    (affine_prism_zero_mem_interior L v hv) (affine_prism_not_centrally_symm L v)
    (affine_prism_conway_torquato_tiling L v)

end OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1
