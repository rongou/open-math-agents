import OMAStatements.S_mo_89866

/-!
# Proof of mo-89866: 1-Lipschitz map from a triangle in a CBB(-1) space to its hyperbolic comparison triangle

We prove `OMA.S_mo_89866.main` directly from first principles in four modular parts:
1. Hyperboloid geometry of `ℍ²`: reverse Cauchy-Schwarz, exact metric properties of `h2Dist`,
   compactness of closed hyperbolic balls in `ℝ³`, and Stewart's identity for `h2Geodesic`.
2. Side-identification is `1`-Lipschitz: from Alexandrov's 4-point `CBB(-1)` condition, we prove
   the hyperbolic Stewart inequality along minimizing geodesics and deduce that identifying the
   three geodesic sides `[ab] → [a'b']`, `[bc] → [b'c']`, `[ca] → [c'a']` is `1`-Lipschitz.
3. Kirszbraun's theorem from `CBB(-1)` to `ℍ²`: finite ball intersection via minimizing
   `v ↦ maxᵢ (d(v, yᵢ) - rᵢ)` on `ℍ²`, an explicit orthonormal tangent frame on `ℍ²`, a circular
   angle trichotomy on `S¹`, and strict monotonicity of `1 - cos θ` under additive radius shift;
   followed by compactness (finite intersection property) and Zorn's lemma on `1`-Lipschitz graphs.
4. `1`-Lipschitz nearest-point projection onto the compact geodesically convex hyperbolic triangle
   `h2Triangle a' b' c'`, proved via an explicit Lorentzian orthonormal frame and boost.
-/

namespace OMA.P_mo_89866

open OMA.S_mo_89866

/-! ### Part 1: Basic properties of `H2`, `minkowskiInner`, `h2Dist`, and `h2Geodesic` -/

private lemma cosh_le_cosh_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.cosh x ≤ Real.cosh y ↔ x ≤ y := by
  rw [← Real.arcosh_le_arcosh (Real.cosh_pos x) (Real.cosh_pos y),
    Real.arcosh_cosh hx, Real.arcosh_cosh hy]

private lemma cosh_lt_cosh_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.cosh x < Real.cosh y ↔ x < y := by
  rw [← Real.arcosh_lt_arcosh (Real.cosh_pos x) (Real.cosh_pos y),
    Real.arcosh_cosh hx, Real.arcosh_cosh hy]

private lemma cosh_inj_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Real.cosh x = Real.cosh y) : x = y := by
  rw [← Real.arcosh_cosh hx, ← Real.arcosh_cosh hy, h]

private lemma h2_ext {u v : H2} (h : u.val = v.val) : u = v := by
  cases u; cases v; simp only [H2.mk.injEq]; exact h

private lemma minkowskiInner_comm (x y : Fin 3 → ℝ) :
    minkowskiInner x y = minkowskiInner y x := by
  unfold minkowskiInner; ring

private lemma h2_val_zero_ge_one (u : H2) : 1 ≤ u.val 0 := by
  have hu := u.on_hyperboloid
  unfold minkowskiInner at hu
  have hpos := u.pos_time
  nlinarith [sq_nonneg (u.val 1), sq_nonneg (u.val 2)]

private lemma neg_minkowskiInner_ge_one (u v : H2) :
    1 ≤ -minkowskiInner u.val v.val := by
  have hu := u.on_hyperboloid
  have hv := v.on_hyperboloid
  have hpu := u.pos_time
  have hpv := v.pos_time
  unfold minkowskiInner at hu hv ⊢
  nlinarith [sq_nonneg (u.val 1 - v.val 1), sq_nonneg (u.val 2 - v.val 2),
    sq_nonneg (u.val 1 * v.val 2 - u.val 2 * v.val 1), mul_pos hpu hpv]

private lemma neg_minkowskiInner_eq_one_iff (u v : H2) :
    -minkowskiInner u.val v.val = 1 ↔ u = v := by
  constructor
  · intro h
    have hu := u.on_hyperboloid
    have hv := v.on_hyperboloid
    have hpu := u.pos_time
    have hpv := v.pos_time
    unfold minkowskiInner at hu hv h
    have hsq : (u.val 1 - v.val 1) ^ 2 + (u.val 2 - v.val 2) ^ 2 +
        (u.val 1 * v.val 2 - u.val 2 * v.val 1) ^ 2 = 0 := by
      have hid : (u.val 0 * v.val 0) ^ 2 - (1 + u.val 1 * v.val 1 + u.val 2 * v.val 2) ^ 2 =
          (u.val 1 - v.val 1) ^ 2 + (u.val 2 - v.val 2) ^ 2 +
          (u.val 1 * v.val 2 - u.val 2 * v.val 1) ^ 2 := by
        linear_combination -(v.val 0 ^ 2) * hu - (u.val 1 ^ 2 + u.val 2 ^ 2 + 1) * hv
      have h0 : u.val 0 * v.val 0 = 1 + u.val 1 * v.val 1 + u.val 2 * v.val 2 := by linarith
      rw [h0] at hid
      linarith
    have h1 : u.val 1 = v.val 1 := by
      nlinarith [sq_nonneg (u.val 1 - v.val 1), sq_nonneg (u.val 2 - v.val 2),
        sq_nonneg (u.val 1 * v.val 2 - u.val 2 * v.val 1)]
    have h2 : u.val 2 = v.val 2 := by
      nlinarith [sq_nonneg (u.val 1 - v.val 1), sq_nonneg (u.val 2 - v.val 2),
        sq_nonneg (u.val 1 * v.val 2 - u.val 2 * v.val 1)]
    have h0 : u.val 0 = v.val 0 := by
      have h0sq : u.val 0 ^ 2 = v.val 0 ^ 2 := by rw [h1, h2] at hu; linarith
      nlinarith
    apply h2_ext
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    subst h
    rw [u.on_hyperboloid]
    ring

private lemma cosh_h2Dist (u v : H2) :
    Real.cosh (h2Dist u v) = -minkowskiInner u.val v.val :=
  Real.cosh_arcosh (neg_minkowskiInner_ge_one u v)

private lemma h2Dist_nonneg (u v : H2) : 0 ≤ h2Dist u v :=
  Real.arcosh_nonneg (neg_minkowskiInner_ge_one u v)

private lemma h2Dist_self (u : H2) : h2Dist u u = 0 := by
  unfold h2Dist
  rw [u.on_hyperboloid]
  simp

private lemma h2Dist_comm (u v : H2) : h2Dist u v = h2Dist v u := by
  unfold h2Dist
  rw [minkowskiInner_comm]

private lemma h2Dist_eq_zero_iff (u v : H2) : h2Dist u v = 0 ↔ u = v := by
  unfold h2Dist
  rw [Real.arcosh_eq_zero_iff (neg_minkowskiInner_ge_one u v), neg_minkowskiInner_eq_one_iff]

private lemma h2Dist_le_iff (u v : H2) {r : ℝ} (hr : 0 ≤ r) :
    h2Dist u v ≤ r ↔ -minkowskiInner u.val v.val ≤ Real.cosh r := by
  rw [← cosh_h2Dist u v, cosh_le_cosh_iff (h2Dist_nonneg u v) hr]

private lemma h2Dist_lt_iff (u v : H2) {r : ℝ} (hr : 0 ≤ r) :
    h2Dist u v < r ↔ -minkowskiInner u.val v.val < Real.cosh r := by
  rw [← cosh_h2Dist u v, cosh_lt_cosh_iff (h2Dist_nonneg u v) hr]

private lemma h2Dist_le_h2Dist_iff (u₁ v₁ u₂ v₂ : H2) :
    h2Dist u₁ v₁ ≤ h2Dist u₂ v₂ ↔ -minkowskiInner u₁.val v₁.val ≤ -minkowskiInner u₂.val v₂.val := by
  rw [h2Dist_le_iff u₁ v₁ (h2Dist_nonneg u₂ v₂), cosh_h2Dist]

private lemma h2_coord_bound (u v : H2) :
    v.val 0 ≤ 2 * u.val 0 * (-minkowskiInner u.val v.val) ∧
    |v.val 1| ≤ v.val 0 ∧ |v.val 2| ≤ v.val 0 := by
  have hu := u.on_hyperboloid
  have hv := v.on_hyperboloid
  have hpu := u.pos_time
  have hpv := v.pos_time
  unfold minkowskiInner at hu hv ⊢
  have h0 : v.val 0 ≤ 2 * u.val 0 * -(-(u.val 0 * v.val 0) + u.val 1 * v.val 1 + u.val 2 * v.val 2) := by
    have hid : v.val 0 * (2 * u.val 0 * -(-(u.val 0 * v.val 0) + u.val 1 * v.val 1 + u.val 2 * v.val 2) - v.val 0) =
        u.val 0 ^ 2 + (u.val 0 * v.val 1 - v.val 0 * u.val 1) ^ 2 +
        (u.val 0 * v.val 2 - v.val 0 * u.val 2) ^ 2 := by
      linear_combination -(v.val 0 ^ 2) * hu - u.val 0 ^ 2 * hv
    nlinarith [sq_nonneg (u.val 0), sq_nonneg (u.val 0 * v.val 1 - v.val 0 * u.val 1),
      sq_nonneg (u.val 0 * v.val 2 - v.val 0 * u.val 2)]
  have h1 : |v.val 1| ≤ v.val 0 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v.val 2)]
  have h2 : |v.val 2| ≤ v.val 0 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v.val 1)]
  exact ⟨h0, h1, h2⟩

private lemma h2Geodesic_zero (u v : H2) : h2Geodesic u v 0 = u := by
  unfold h2Geodesic
  split_ifs with h
  · apply h2_ext
    funext i
    have hsinh : Real.sinh (h2Dist u v) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr h.1)
    simp [div_self hsinh]
  · rfl

private lemma h2Geodesic_end (u v : H2) : h2Geodesic u v (h2Dist u v) = v := by
  unfold h2Geodesic
  split_ifs with h
  · apply h2_ext
    funext i
    have hsinh : Real.sinh (h2Dist u v) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr h.1)
    simp [div_self hsinh]
  · have hD0 : h2Dist u v = 0 := by
      have hnn := h2Dist_nonneg u v
      by_contra hne
      have hpos : 0 < h2Dist u v := lt_of_le_of_ne hnn (Ne.symm hne)
      exact h ⟨hpos, hnn, le_refl _⟩
    exact (h2Dist_eq_zero_iff u v).mp hD0

private lemma h2Geodesic_stewart (u v w : H2) {t : ℝ} (ht : t ∈ Set.Icc 0 (h2Dist u v)) :
    Real.sinh (h2Dist u v) * Real.cosh (h2Dist (h2Geodesic u v t) w) =
      Real.sinh (h2Dist u v - t) * Real.cosh (h2Dist u w) +
      Real.sinh t * Real.cosh (h2Dist v w) := by
  by_cases hD : h2Dist u v = 0
  · have ht0 : t = 0 := le_antisymm (by linarith [ht.2]) ht.1
    subst ht0
    simp [hD]
  · have hDpos : 0 < h2Dist u v := lt_of_le_of_ne (h2Dist_nonneg u v) (Ne.symm hD)
    have hcond : 0 < h2Dist u v ∧ 0 ≤ t ∧ t ≤ h2Dist u v := ⟨hDpos, ht.1, ht.2⟩
    have hsinhD : Real.sinh (h2Dist u v) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hDpos)
    rw [cosh_h2Dist, cosh_h2Dist, cosh_h2Dist]
    unfold h2Geodesic
    rw [dif_pos hcond]
    dsimp only
    unfold minkowskiInner
    field_simp [hsinhD]
    ring

private lemma h2Geodesic_dist (u v : H2) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (h2Dist u v)) (ht : t ∈ Set.Icc 0 (h2Dist u v)) :
    h2Dist (h2Geodesic u v s) (h2Geodesic u v t) = |s - t| := by
  by_cases hD : h2Dist u v = 0
  · have hs0 : s = 0 := le_antisymm (by linarith [hs.2]) hs.1
    have ht0 : t = 0 := le_antisymm (by linarith [ht.2]) ht.1
    subst hs0; subst ht0
    simp [h2Dist_self]
  · have hDpos : 0 < h2Dist u v := lt_of_le_of_ne (h2Dist_nonneg u v) (Ne.symm hD)
    have hsinhD : Real.sinh (h2Dist u v) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hDpos)
    have hcs : 0 < h2Dist u v ∧ 0 ≤ s ∧ s ≤ h2Dist u v := ⟨hDpos, hs.1, hs.2⟩
    have hct : 0 < h2Dist u v ∧ 0 ≤ t ∧ t ≤ h2Dist u v := ⟨hDpos, ht.1, ht.2⟩
    have hcosh : Real.cosh (h2Dist (h2Geodesic u v s) (h2Geodesic u v t)) =
        Real.cosh |s - t| := by
      rw [Real.cosh_abs, cosh_h2Dist]
      unfold h2Geodesic
      rw [dif_pos hcs, dif_pos hct]
      dsimp only
      have hu := u.on_hyperboloid
      have hv := v.on_hyperboloid
      have huv := cosh_h2Dist u v
      have hsubs := Real.sinh_sub (h2Dist u v) s
      have hsubt := Real.sinh_sub (h2Dist u v) t
      have hcsD := Real.cosh_sq_sub_sinh_sq (h2Dist u v)
      have hsub_st := Real.cosh_sub s t
      unfold minkowskiInner at hu hv huv ⊢
      field_simp [hsinhD]
      rw [hsubs, hsubt, hsub_st]
      linear_combination
        -(Real.sinh (h2Dist u v) * Real.cosh s - Real.cosh (h2Dist u v) * Real.sinh s) *
          (Real.sinh (h2Dist u v) * Real.cosh t - Real.cosh (h2Dist u v) * Real.sinh t) * hu -
        Real.sinh s * Real.sinh t * hv -
        ((Real.sinh (h2Dist u v) * Real.cosh s - Real.cosh (h2Dist u v) * Real.sinh s) *
          Real.sinh t +
          Real.sinh s *
            (Real.sinh (h2Dist u v) * Real.cosh t - Real.cosh (h2Dist u v) * Real.sinh t)) *
          huv -
        Real.sinh s * Real.sinh t * hcsD
    exact cosh_inj_nonneg (h2Dist_nonneg _ _) (abs_nonneg _) hcosh

private lemma h2Geodesic_mem_h2Triangle_ab (a' b' c' : H2) {t : ℝ} :
    h2Geodesic a' b' t ∈ h2Triangle a' b' c' := by
  unfold h2Geodesic
  split_ifs with h
  · refine ⟨Real.sinh (h2Dist a' b' - t) / Real.sinh (h2Dist a' b'),
      Real.sinh t / Real.sinh (h2Dist a' b'), 0, ?_, ?_, le_refl 0, fun i => by simp⟩
    · exact div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr h.2.2))
        (le_of_lt (Real.sinh_pos_iff.mpr h.1))
    · exact div_nonneg (Real.sinh_nonneg_iff.mpr h.2.1)
        (le_of_lt (Real.sinh_pos_iff.mpr h.1))
  · exact ⟨1, 0, 0, zero_le_one, le_refl 0, le_refl 0, fun i => by simp⟩

private lemma h2Geodesic_mem_h2Triangle_bc (a' b' c' : H2) {t : ℝ} :
    h2Geodesic b' c' t ∈ h2Triangle a' b' c' := by
  unfold h2Geodesic
  split_ifs with h
  · refine ⟨0, Real.sinh (h2Dist b' c' - t) / Real.sinh (h2Dist b' c'),
      Real.sinh t / Real.sinh (h2Dist b' c'), le_refl 0, ?_, ?_, fun i => by simp⟩
    · exact div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr h.2.2))
        (le_of_lt (Real.sinh_pos_iff.mpr h.1))
    · exact div_nonneg (Real.sinh_nonneg_iff.mpr h.2.1)
        (le_of_lt (Real.sinh_pos_iff.mpr h.1))
  · exact ⟨0, 1, 0, le_refl 0, zero_le_one, le_refl 0, fun i => by simp⟩

private lemma h2Geodesic_mem_h2Triangle_ca (a' b' c' : H2) {t : ℝ} :
    h2Geodesic c' a' t ∈ h2Triangle a' b' c' := by
  unfold h2Geodesic
  split_ifs with h
  · refine ⟨Real.sinh t / Real.sinh (h2Dist c' a'), 0,
      Real.sinh (h2Dist c' a' - t) / Real.sinh (h2Dist c' a'), ?_, le_refl 0, ?_,
      fun i => by simp [add_comm]⟩
    · exact div_nonneg (Real.sinh_nonneg_iff.mpr h.2.1)
        (le_of_lt (Real.sinh_pos_iff.mpr h.1))
    · exact div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr h.2.2))
        (le_of_lt (Real.sinh_pos_iff.mpr h.1))
  · exact ⟨0, 0, 1, le_refl 0, le_refl 0, zero_le_one, fun i => by simp⟩

/-! ### Part 2: `CBB(-1)` Stewart inequality and `1`-Lipschitz boundary identification -/

private lemma hypCompAngle_nonneg {X : Type*} [MetricSpace X] (p x y : X) :
    0 ≤ hypCompAngle p x y :=
  Real.arccos_nonneg _

private lemma hypCompAngle_le_pi {X : Type*} [MetricSpace X] (p x y : X) :
    hypCompAngle p x y ≤ Real.pi :=
  Real.arccos_le_pi _

private lemma hypCompAngle_arg_mem {X : Type*} [MetricSpace X]
    (p x y : X) (hx : x ≠ p) (hy : y ≠ p) :
    (Real.cosh (dist p x) * Real.cosh (dist p y) - Real.cosh (dist x y)) /
      (Real.sinh (dist p x) * Real.sinh (dist p y)) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpx : 0 < dist p x := dist_pos.mpr hx.symm
  have hpy : 0 < dist p y := dist_pos.mpr hy.symm
  have hden : 0 < Real.sinh (dist p x) * Real.sinh (dist p y) :=
    mul_pos (Real.sinh_pos_iff.mpr hpx) (Real.sinh_pos_iff.mpr hpy)
  have htri_hi : dist x y ≤ dist p x + dist p y := by
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = dist p x + dist p y := by rw [dist_comm]
  have htri_lo : |dist p x - dist p y| ≤ dist x y := by
    rw [abs_le]
    constructor
    · linarith [dist_triangle p x y]
    · linarith [dist_triangle p y x, dist_comm y x]
  have hcosh_hi : Real.cosh (dist x y) ≤ Real.cosh (dist p x + dist p y) :=
    (cosh_le_cosh_iff dist_nonneg (by linarith)).mpr htri_hi
  have hcosh_lo : Real.cosh (dist p x - dist p y) ≤ Real.cosh (dist x y) := by
    rw [← Real.cosh_abs]
    exact (cosh_le_cosh_iff (abs_nonneg _) dist_nonneg).mpr htri_lo
  rw [Real.cosh_add] at hcosh_hi
  rw [Real.cosh_sub] at hcosh_lo
  constructor
  · rw [le_div_iff₀ hden]; linarith
  · rw [div_le_iff₀ hden]; linarith

private lemma cos_hypCompAngle {X : Type*} [MetricSpace X]
    (p x y : X) (hx : x ≠ p) (hy : y ≠ p) :
    Real.cos (hypCompAngle p x y) =
      (Real.cosh (dist p x) * Real.cosh (dist p y) - Real.cosh (dist x y)) /
        (Real.sinh (dist p x) * Real.sinh (dist p y)) := by
  unfold hypCompAngle
  have hmem := hypCompAngle_arg_mem p x y hx hy
  exact Real.cos_arccos hmem.1 hmem.2

private lemma hypCompAngle_geodesic_pi {X : Type*} [MetricSpace X]
    {a b p : X} (ha : a ≠ p) (hb : b ≠ p) (hmid : dist p a + dist p b = dist a b) :
    hypCompAngle p a b = Real.pi := by
  unfold hypCompAngle
  have hpa : 0 < dist p a := dist_pos.mpr ha.symm
  have hpb : 0 < dist p b := dist_pos.mpr hb.symm
  have hden : Real.sinh (dist p a) * Real.sinh (dist p b) ≠ 0 :=
    ne_of_gt (mul_pos (Real.sinh_pos_iff.mpr hpa) (Real.sinh_pos_iff.mpr hpb))
  have harg : (Real.cosh (dist p a) * Real.cosh (dist p b) - Real.cosh (dist a b)) /
      (Real.sinh (dist p a) * Real.sinh (dist p b)) = -1 := by
    rw [← hmid, Real.cosh_add]
    field_simp [hden]
    ring
  rw [harg, Real.arccos_neg_one]

private lemma cbb_stewart {X : Type*} [MetricSpace X] (hX : HasCurvatureGeNegOne X)
    {a b : X} {γ : ℝ → X} (hγ : IsGeodesicSegment a b γ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (dist a b)) (z : X) :
    Real.sinh (dist a b - t) * Real.cosh (dist a z) +
      Real.sinh t * Real.cosh (dist b z) ≤
      Real.sinh (dist a b) * Real.cosh (dist (γ t) z) := by
  rcases hγ with ⟨hγ0, hγ1, hγd⟩
  by_cases ht0 : t = 0
  · subst ht0; rw [hγ0]; simp
  by_cases ht1 : t = dist a b
  · subst ht1; rw [hγ1]; simp
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have ht_lt : t < dist a b := lt_of_le_of_ne ht.2 ht1
  have hD_pos : 0 < dist a b := lt_trans ht_pos ht_lt
  have hpa : dist (γ t) a = t := by
    calc dist (γ t) a = dist (γ t) (γ 0) := by rw [hγ0]
      _ = |t - 0| := hγd t ht 0 ⟨le_refl 0, le_of_lt hD_pos⟩
      _ = t := by rw [sub_zero, abs_of_pos ht_pos]
  have hpb : dist (γ t) b = dist a b - t := by
    calc dist (γ t) b = dist (γ t) (γ (dist a b)) := by rw [hγ1]
      _ = |t - dist a b| := hγd t ht (dist a b) ⟨le_of_lt hD_pos, le_refl _⟩
      _ = dist a b - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht_lt)]
  by_cases hz : z = γ t
  · subst hz
    rw [dist_self, Real.cosh_zero, mul_one, dist_comm a (γ t), hpa, dist_comm b (γ t), hpb]
    have := Real.sinh_add (dist a b - t) t
    have hsum : dist a b - t + t = dist a b := by ring
    rw [hsum] at this
    linarith
  have ha_ne : a ≠ γ t := by
    intro heq
    have : dist (γ t) a = 0 := by rw [heq, dist_self]
    linarith
  have hb_ne : b ≠ γ t := by
    intro heq
    have : dist (γ t) b = 0 := by rw [heq, dist_self]
    linarith
  have h4 := hX (γ t) a b z ha_ne hb_ne hz
  have hpi : hypCompAngle (γ t) a b = Real.pi :=
    hypCompAngle_geodesic_pi ha_ne hb_ne (by linarith)
  have hsum_le : hypCompAngle (γ t) b z + hypCompAngle (γ t) z a ≤ Real.pi := by linarith
  have hcos_sum : 0 ≤ Real.cos (hypCompAngle (γ t) b z) + Real.cos (hypCompAngle (γ t) z a) := by
    have h1 : hypCompAngle (γ t) b z ∈ Set.Icc 0 Real.pi :=
      ⟨hypCompAngle_nonneg _ _ _, hypCompAngle_le_pi _ _ _⟩
    have h2 : Real.pi - hypCompAngle (γ t) z a ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hypCompAngle_le_pi (γ t) z a], by linarith [hypCompAngle_nonneg (γ t) z a]⟩
    have hanti : Real.cos (Real.pi - hypCompAngle (γ t) z a) ≤
        Real.cos (hypCompAngle (γ t) b z) :=
      Real.strictAntiOn_cos.antitoneOn h1 h2 (by linarith)
    rw [Real.cos_pi_sub] at hanti
    linarith
  have hcos_bz := cos_hypCompAngle (γ t) b z hb_ne hz
  have hcos_za := cos_hypCompAngle (γ t) z a hz ha_ne
  have hdz_pos : 0 < dist (γ t) z := dist_pos.mpr (Ne.symm hz)
  have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
  have hsdt : 0 < Real.sinh (dist a b - t) := Real.sinh_pos_iff.mpr (sub_pos.mpr ht_lt)
  have hsdz : 0 < Real.sinh (dist (γ t) z) := Real.sinh_pos_iff.mpr hdz_pos
  rw [hpb] at hcos_bz
  rw [hpa, dist_comm z a] at hcos_za
  have hlaw_b : Real.cosh (dist b z) =
      Real.cosh (dist a b - t) * Real.cosh (dist (γ t) z) -
      Real.sinh (dist a b - t) * Real.sinh (dist (γ t) z) * Real.cos (hypCompAngle (γ t) b z) := by
    have hden : Real.sinh (dist a b - t) * Real.sinh (dist (γ t) z) ≠ 0 :=
      ne_of_gt (mul_pos hsdt hsdz)
    rw [hcos_bz]
    field_simp [hden]
    ring
  have hlaw_a : Real.cosh (dist a z) =
      Real.cosh t * Real.cosh (dist (γ t) z) -
      Real.sinh t * Real.sinh (dist (γ t) z) * Real.cos (hypCompAngle (γ t) z a) := by
    have hden : Real.sinh (dist (γ t) z) * Real.sinh t ≠ 0 :=
      ne_of_gt (mul_pos hsdz hst)
    rw [hcos_za]
    field_simp [hden]
    ring
  have hsinh_add : Real.sinh (dist a b - t) * Real.cosh t + Real.sinh t * Real.cosh (dist a b - t) =
      Real.sinh (dist a b) := by
    have := Real.sinh_add (dist a b - t) t
    have hsum : dist a b - t + t = dist a b := by ring
    rw [hsum] at this
    linarith
  have hprod_nonneg : 0 ≤ Real.sinh (dist a b - t) * Real.sinh t * Real.sinh (dist (γ t) z) *
      (Real.cos (hypCompAngle (γ t) b z) + Real.cos (hypCompAngle (γ t) z a)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hsdt) (le_of_lt hst)) (le_of_lt hsdz)) hcos_sum
  calc Real.sinh (dist a b - t) * Real.cosh (dist a z) + Real.sinh t * Real.cosh (dist b z)
      = (Real.sinh (dist a b - t) * Real.cosh t + Real.sinh t * Real.cosh (dist a b - t)) *
          Real.cosh (dist (γ t) z) -
        Real.sinh (dist a b - t) * Real.sinh t * Real.sinh (dist (γ t) z) *
          (Real.cos (hypCompAngle (γ t) b z) + Real.cos (hypCompAngle (γ t) z a)) := by
          rw [hlaw_a, hlaw_b]; ring
    _ ≤ Real.sinh (dist a b) * Real.cosh (dist (γ t) z) := by
          rw [hsinh_add]; linarith

private lemma side_vertex_comparison {X : Type*} [MetricSpace X] (hX : HasCurvatureGeNegOne X)
    {a b : X} {γ : ℝ → X} (hγ : IsGeodesicSegment a b γ)
    {a' b' w' : H2} {z : X}
    (hab : h2Dist a' b' = dist a b)
    (haz : h2Dist a' w' ≤ dist a z)
    (hbz : h2Dist b' w' ≤ dist b z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (dist a b)) :
    h2Dist (h2Geodesic a' b' t) w' ≤ dist (γ t) z := by
  by_cases hD : dist a b = 0
  · have ht0 : t = 0 := le_antisymm (by linarith [ht.2]) ht.1
    subst ht0
    rw [h2Geodesic_zero, hγ.1]
    exact haz
  · have hDpos : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm hD)
    have hsinhD : 0 < Real.sinh (dist a b) := Real.sinh_pos_iff.mpr hDpos
    have ht' : t ∈ Set.Icc 0 (h2Dist a' b') := by rwa [hab]
    have hst_h2 := h2Geodesic_stewart a' b' w' ht'
    rw [hab] at hst_h2
    have hst_X := cbb_stewart hX hγ ht z
    have hca : Real.cosh (h2Dist a' w') ≤ Real.cosh (dist a z) :=
      (cosh_le_cosh_iff (h2Dist_nonneg _ _) dist_nonneg).mpr haz
    have hcb : Real.cosh (h2Dist b' w') ≤ Real.cosh (dist b z) :=
      (cosh_le_cosh_iff (h2Dist_nonneg _ _) dist_nonneg).mpr hbz
    have h1 : 0 ≤ Real.sinh (dist a b - t) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.2)
    have h2 : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht.1
    have hcosh_le : Real.cosh (h2Dist (h2Geodesic a' b' t) w') ≤ Real.cosh (dist (γ t) z) := by
      have hmul : Real.sinh (dist a b) * Real.cosh (h2Dist (h2Geodesic a' b' t) w') ≤
          Real.sinh (dist a b) * Real.cosh (dist (γ t) z) := by
        calc Real.sinh (dist a b) * Real.cosh (h2Dist (h2Geodesic a' b' t) w')
            = Real.sinh (dist a b - t) * Real.cosh (h2Dist a' w') +
                Real.sinh t * Real.cosh (h2Dist b' w') := hst_h2
          _ ≤ Real.sinh (dist a b - t) * Real.cosh (dist a z) +
                Real.sinh t * Real.cosh (dist b z) := by nlinarith
          _ ≤ Real.sinh (dist a b) * Real.cosh (dist (γ t) z) := hst_X
      exact le_of_mul_le_mul_left hmul hsinhD
    exact (cosh_le_cosh_iff (h2Dist_nonneg _ _) dist_nonneg).mp hcosh_le

private lemma side_side_comparison {X : Type*} [MetricSpace X] (hX : HasCurvatureGeNegOne X)
    {a b c : X} {γab γbc : ℝ → X}
    (hγab : IsGeodesicSegment a b γab) (hγbc : IsGeodesicSegment b c γbc)
    {a' b' c' : H2}
    (hab : h2Dist a' b' = dist a b)
    (hbc : h2Dist b' c' = dist b c)
    (hca : h2Dist c' a' = dist c a)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (dist a b))
    {s : ℝ} (hs : s ∈ Set.Icc 0 (dist b c)) :
    h2Dist (h2Geodesic a' b' t) (h2Geodesic b' c' s) ≤ dist (γab t) (γbc s) := by
  have hpc : h2Dist (h2Geodesic a' b' t) c' ≤ dist (γab t) c :=
    side_vertex_comparison hX hγab hab
      (by rw [h2Dist_comm, hca, dist_comm]) (by rw [hbc]) ht
  have hpb : h2Dist (h2Geodesic a' b' t) b' = dist (γab t) b := by
    have ht' : t ∈ Set.Icc 0 (h2Dist a' b') := by rwa [hab]
    calc h2Dist (h2Geodesic a' b' t) b'
        = h2Dist (h2Geodesic a' b' t) (h2Geodesic a' b' (h2Dist a' b')) := by
            rw [h2Geodesic_end]
      _ = |t - h2Dist a' b'| := h2Geodesic_dist a' b' ht' ⟨h2Dist_nonneg _ _, le_refl _⟩
      _ = |t - dist a b| := by rw [hab]
      _ = dist (γab t) (γab (dist a b)) := (hγab.2.2 t ht (dist a b) ⟨dist_nonneg, le_refl _⟩).symm
      _ = dist (γab t) b := by rw [hγab.2.1]
  rw [h2Dist_comm, dist_comm]
  exact side_vertex_comparison hX hγbc hbc
    (by rw [h2Dist_comm, dist_comm, hpb])
    (by rw [h2Dist_comm, dist_comm]; exact hpc) hs

/-! ### Part 3: Kirszbraun's theorem from `CBB(-1)` to `ℍ²` -/

/-- General Lorentzian Parseval identity for any orthonormal basis `(e₀, e₁, e₂)` of `ℝ^{1,2}`,
proved via `Matrix.mul_eq_one_comm`. -/
private lemma lorentz_parseval (e₀ e₁ e₂ : Fin 3 → ℝ)
    (h00 : minkowskiInner e₀ e₀ = -1) (h11 : minkowskiInner e₁ e₁ = 1)
    (h22 : minkowskiInner e₂ e₂ = 1) (h01 : minkowskiInner e₀ e₁ = 0)
    (h02 : minkowskiInner e₀ e₂ = 0) (h12 : minkowskiInner e₁ e₂ = 0)
    (u v : Fin 3 → ℝ) :
    minkowskiInner u v =
      -(minkowskiInner u e₀ * minkowskiInner v e₀) +
        minkowskiInner u e₁ * minkowskiInner v e₁ +
        minkowskiInner u e₂ * minkowskiInner v e₂ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => match j with | 0 => e₀ i | 1 => e₁ i | 2 => e₂ i
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
  have hAB : (J * M.transpose * J) * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [M, J, Matrix.mul_apply, Fin.sum_univ_three]
      unfold minkowskiInner at h00 h11 h22 h01 h02 h12
      linarith
  have hBA : M * (J * M.transpose * J) = 1 := mul_eq_one_comm.mp hAB
  have hentry : ∀ i j : Fin 3, (M * (J * M.transpose * J)) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    fun i j => congr_fun (congr_fun hBA i) j
  have e00 := hentry 0 0; have e01 := hentry 0 1; have e02 := hentry 0 2
  have e10 := hentry 1 0; have e11 := hentry 1 1; have e12 := hentry 1 2
  have e20 := hentry 2 0; have e21 := hentry 2 1; have e22 := hentry 2 2
  simp [M, J, Matrix.mul_apply, Fin.sum_univ_three] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  unfold minkowskiInner
  linear_combination
    (u 0 * v 0) * e00 + (u 0 * v 1) * e01 + (u 0 * v 2) * e02 -
    (u 1 * v 0) * e10 - (u 1 * v 1) * e11 - (u 1 * v 2) * e12 -
    (u 2 * v 0) * e20 - (u 2 * v 1) * e21 - (u 2 * v 2) * e22

/-- Explicit orthonormal tangent frame `e1(y), e2(y) ∈ T_y ℍ²`. -/
private noncomputable def frameE1 (y : H2) : Fin 3 → ℝ :=
  let s := Real.sqrt (1 + y.val 2 ^ 2)
  ![y.val 1 / s, y.val 0 / s, 0]

private noncomputable def frameE2 (y : H2) : Fin 3 → ℝ :=
  let s := Real.sqrt (1 + y.val 2 ^ 2)
  ![y.val 0 * y.val 2 / s, y.val 1 * y.val 2 / s, s]

private lemma frame_s_pos (y : H2) : 0 < Real.sqrt (1 + y.val 2 ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma frame_s_sq (y : H2) :
    Real.sqrt (1 + y.val 2 ^ 2) ^ 2 = 1 + y.val 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma frame_y0_sq_sub_y1_sq (y : H2) :
    y.val 0 ^ 2 - y.val 1 ^ 2 = 1 + y.val 2 ^ 2 := by
  have hy := y.on_hyperboloid
  unfold minkowskiInner at hy
  linarith

private lemma frame_orthonormal (y : H2) :
    minkowskiInner y.val (frameE1 y) = 0 ∧
    minkowskiInner y.val (frameE2 y) = 0 ∧
    minkowskiInner (frameE1 y) (frameE2 y) = 0 ∧
    minkowskiInner (frameE1 y) (frameE1 y) = 1 ∧
    minkowskiInner (frameE2 y) (frameE2 y) = 1 := by
  have hs_ne : Real.sqrt (1 + y.val 2 ^ 2) ≠ 0 := ne_of_gt (frame_s_pos y)
  have hs_sq := frame_s_sq y
  have hs_mul : Real.sqrt (1 + y.val 2 ^ 2) * Real.sqrt (1 + y.val 2 ^ 2) = 1 + y.val 2 ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have hy := frame_y0_sq_sub_y1_sq y
  unfold frameE1 frameE2 minkowskiInner
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs_ne]
    linear_combination y.val 2 * hs_sq - y.val 2 * hy
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs_ne]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs_ne]
    linear_combination hy - hs_sq
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs_ne]
    have h4 : Real.sqrt (1 + y.val 2 ^ 2) ^ 4 = (1 + y.val 2 ^ 2) ^ 2 := by
      rw [show Real.sqrt (1 + y.val 2 ^ 2) ^ 4 = (Real.sqrt (1 + y.val 2 ^ 2) ^ 2) ^ 2 by ring, hs_sq]
    linear_combination -(y.val 2 ^ 2) * hy + h4 - hs_sq

private lemma frame_parseval (y : H2) (u v : Fin 3 → ℝ) :
    minkowskiInner u v =
      -(minkowskiInner u y.val * minkowskiInner v y.val) +
        minkowskiInner u (frameE1 y) * minkowskiInner v (frameE1 y) +
        minkowskiInner u (frameE2 y) * minkowskiInner v (frameE2 y) := by
  have ⟨hye1, hye2, he12, he11, he22⟩ := frame_orthonormal y
  exact lorentz_parseval y.val (frameE1 y) (frameE2 y)
    y.on_hyperboloid he11 he22 hye1 hye2 he12 u v

/-- Unit-speed geodesic ray in `ℍ²` starting at `y` in unit direction `(w1, w2)`. -/
private noncomputable def h2Ray (y : H2) (w1 w2 : ℝ) (hw : w1 ^ 2 + w2 ^ 2 = 1) (t : ℝ) : H2 where
  val := fun i =>
    Real.cosh t * y.val i + Real.sinh t * (w1 * frameE1 y i + w2 * frameE2 y i)
  on_hyperboloid := by
    have hy := y.on_hyperboloid
    have ⟨hye1, hye2, he12, he11, he22⟩ := frame_orthonormal y
    have hcs := Real.cosh_sq_sub_sinh_sq t
    unfold minkowskiInner at hy hye1 hye2 he12 he11 he22 ⊢
    linear_combination
      Real.cosh t ^ 2 * hy +
      2 * Real.cosh t * Real.sinh t * w1 * hye1 +
      2 * Real.cosh t * Real.sinh t * w2 * hye2 +
      2 * Real.sinh t ^ 2 * w1 * w2 * he12 +
      Real.sinh t ^ 2 * w1 ^ 2 * he11 +
      Real.sinh t ^ 2 * w2 ^ 2 * he22 +
      Real.sinh t ^ 2 * hw - hcs
  pos_time := by
    have hs_pos := frame_s_pos y
    have hs_ne : Real.sqrt (1 + y.val 2 ^ 2) ≠ 0 := ne_of_gt hs_pos
    have hs_sq := frame_s_sq y
    have hy := frame_y0_sq_sub_y1_sq y
    have hsum_sq : (frameE1 y 0) ^ 2 + (frameE2 y 0) ^ 2 = y.val 0 ^ 2 - 1 := by
      unfold frameE1 frameE2
      simp only [Matrix.cons_val_zero]
      field_simp [hs_ne]
      linear_combination (y.val 0 ^ 2 - 1) * (-hs_sq) - hy
    have hcs_w : (w1 * frameE1 y 0 + w2 * frameE2 y 0) ^ 2 ≤ y.val 0 ^ 2 - 1 := by
      nlinarith [sq_nonneg (w1 * frameE2 y 0 - w2 * frameE1 y 0), hw, hsum_sq]
    have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hsinh_lt : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq t]
    have hy0_pos : 0 < y.val 0 := y.pos_time
    have h1 : (Real.sinh t * (w1 * frameE1 y 0 + w2 * frameE2 y 0)) ^ 2 <
        (Real.cosh t * y.val 0) ^ 2 := by
      calc (Real.sinh t * (w1 * frameE1 y 0 + w2 * frameE2 y 0)) ^ 2
          = Real.sinh t ^ 2 * (w1 * frameE1 y 0 + w2 * frameE2 y 0) ^ 2 := by ring
        _ ≤ Real.sinh t ^ 2 * (y.val 0 ^ 2 - 1) :=
            mul_le_mul_of_nonneg_left hcs_w (sq_nonneg _)
        _ ≤ Real.sinh t ^ 2 * y.val 0 ^ 2 := by nlinarith [sq_nonneg (Real.sinh t)]
        _ < Real.cosh t ^ 2 * y.val 0 ^ 2 :=
            mul_lt_mul_of_pos_right hsinh_lt (sq_pos_of_pos hy0_pos)
        _ = (Real.cosh t * y.val 0) ^ 2 := by ring
    nlinarith [mul_pos hcosh_pos hy0_pos]

private lemma neg_minkowskiInner_h2Ray (y z : H2) (w1 w2 : ℝ) (hw : w1 ^ 2 + w2 ^ 2 = 1) (t : ℝ) :
    -minkowskiInner (h2Ray y w1 w2 hw t).val z.val =
      Real.cosh t * (-minkowskiInner y.val z.val) -
      Real.sinh t * (w1 * minkowskiInner (frameE1 y) z.val +
                     w2 * minkowskiInner (frameE2 y) z.val) := by
  unfold h2Ray minkowskiInner
  dsimp only
  ring

/-- Angle in `[0, 2π)` of a unit vector `(x, y)` in `ℝ²`. -/
private noncomputable def unitAngle (x y : ℝ) : ℝ :=
  if 0 ≤ Complex.arg ⟨x, y⟩ then Complex.arg ⟨x, y⟩ else Complex.arg ⟨x, y⟩ + 2 * Real.pi

private lemma unitAngle_mem {x y : ℝ} :
    0 ≤ unitAngle x y ∧ unitAngle x y < 2 * Real.pi := by
  unfold unitAngle
  have hmem := Complex.arg_mem_Ioc (⟨x, y⟩ : ℂ)
  split_ifs with h
  · exact ⟨h, by linarith [hmem.2, Real.pi_pos]⟩
  · push Not at h
    exact ⟨by linarith [hmem.1, Real.pi_pos], by linarith⟩

private lemma cos_sin_unitAngle {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    Real.cos (unitAngle x y) = x ∧ Real.sin (unitAngle x y) = y := by
  let z : ℂ := ⟨x, y⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    show Real.sqrt (x * x + y * y) = 1
    have : x * x + y * y = 1 := by linarith
    rw [this, Real.sqrt_one]
  have hzne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hcos : Real.cos (Complex.arg z) = x := by
    rw [Complex.cos_arg hzne, hnorm, div_one]
  have hsin : Real.sin (Complex.arg z) = y := by
    rw [Complex.sin_arg, hnorm, div_one]
  unfold unitAngle
  split_ifs
  · exact ⟨hcos, hsin⟩
  · rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    exact ⟨hcos, hsin⟩

/-- Circular angle trichotomy for a nonempty finite family of unit vectors in `ℝ²`. -/
private lemma unit_vectors_trichotomy {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (v : ι → ℝ × ℝ) (hv : ∀ i ∈ I, (v i).1 ^ 2 + (v i).2 ^ 2 = 1) :
    (∃ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = 1 ∧
      ∀ i ∈ I, 0 < w.1 * (v i).1 + w.2 * (v i).2) ∨
    (∃ i ∈ I, ∃ j ∈ I, (v i).1 * (v j).1 + (v i).2 * (v j).2 = -1) ∨
    (∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I, ∃ α β γ : ℝ,
      0 < α ∧ α < Real.pi ∧ 0 < β ∧ β < Real.pi ∧ 0 < γ ∧ γ < Real.pi ∧
      α + β + γ = 2 * Real.pi ∧
      Real.cos α = (v i).1 * (v j).1 + (v i).2 * (v j).2 ∧
      Real.cos β = (v j).1 * (v k).1 + (v j).2 * (v k).2 ∧
      Real.cos γ = (v k).1 * (v i).1 + (v k).2 * (v i).2) := by
  let ang : ι → ℝ := fun i => unitAngle (v i).1 (v i).2
  let S : Finset ℝ := I.image ang
  have hS : S.Nonempty := hI.image ang
  let k := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hS
  let φ : Fin k ↪o ℝ := S.orderEmbOfFin rfl
  have hφ_mem : ∀ m : Fin k, φ m ∈ S := fun m => Finset.orderEmbOfFin_mem S rfl m
  have hφ_range : ∀ i ∈ I, ∃ m : Fin k, φ m = ang i := by
    intro i hi
    have hmem : ang i ∈ (S : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_image_of_mem ang hi)
    rw [← Finset.range_orderEmbOfFin S rfl] at hmem
    exact hmem
  have hφ_bounds : ∀ m : Fin k, 0 ≤ φ m ∧ φ m < 2 * Real.pi := by
    intro m
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hφ_mem m)
    rw [← hi]
    exact unitAngle_mem
  have hdot : ∀ i ∈ I, ∀ j ∈ I,
      (v i).1 * (v j).1 + (v i).2 * (v j).2 = Real.cos (ang i - ang j) := by
    intro i hi j hj
    obtain ⟨hci, hsi⟩ := cos_sin_unitAngle (hv i hi)
    obtain ⟨hcj, hsj⟩ := cos_sin_unitAngle (hv j hj)
    rw [Real.cos_sub, hci, hsi, hcj, hsj]
  have from_dir : ∀ ψ : ℝ, (∀ m : Fin k, 0 < Real.cos (φ m - ψ)) →
      ∃ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = 1 ∧
        ∀ i ∈ I, 0 < w.1 * (v i).1 + w.2 * (v i).2 := by
    intro ψ hψ
    refine ⟨(Real.cos ψ, Real.sin ψ), by rw [Real.cos_sq_add_sin_sq], fun i hi => ?_⟩
    obtain ⟨hci, hsi⟩ := cos_sin_unitAngle (hv i hi)
    obtain ⟨m, hm⟩ := hφ_range i hi
    have heq : Real.cos ψ * (v i).1 + Real.sin ψ * (v i).2 = Real.cos (φ m - ψ) := by
      rw [hm, Real.cos_sub, hci, hsi]; ring
    rw [heq]
    exact hψ m
  let i0 : Fin k := ⟨0, hk_pos⟩
  let ilast : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩
  by_cases hwrap : φ ilast - φ i0 < Real.pi
  · left
    apply from_dir ((φ i0 + φ ilast) / 2)
    intro m
    have hlo : φ i0 ≤ φ m := φ.monotone (Nat.zero_le m.1)
    have hhi : φ m ≤ φ ilast := φ.monotone (Nat.le_sub_one_of_lt m.2)
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith
  by_cases hgap : ∃ j : Fin k, ∃ hj : j.1 + 1 < k, φ ⟨j.1 + 1, hj⟩ - φ j > Real.pi
  · left
    obtain ⟨j, hj, hgj⟩ := hgap
    apply from_dir ((φ j + φ ⟨j.1 + 1, hj⟩) / 2 + Real.pi)
    intro m
    by_cases hmj : m.1 ≤ j.1
    · have hle : φ m ≤ φ j := φ.monotone hmj
      have hge : 0 ≤ φ m := (hφ_bounds m).1
      have hlt : φ ⟨j.1 + 1, hj⟩ < 2 * Real.pi := (hφ_bounds ⟨j.1 + 1, hj⟩).2
      rw [show φ m - ((φ j + φ ⟨j.1 + 1, hj⟩) / 2 + Real.pi) =
          (φ m + Real.pi - (φ j + φ ⟨j.1 + 1, hj⟩) / 2) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi]
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith
    · have hge : φ ⟨j.1 + 1, hj⟩ ≤ φ m := φ.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmj))
      have hlt : φ m < 2 * Real.pi := (hφ_bounds m).2
      have h0j : 0 ≤ φ j := (hφ_bounds j).1
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith
  push Not at hwrap hgap
  by_cases hopp : ∃ a b : Fin k, φ b - φ a = Real.pi
  · right; left
    obtain ⟨a, b, hab⟩ := hopp
    obtain ⟨ia, hia, haeq⟩ := Finset.mem_image.mp (hφ_mem a)
    obtain ⟨ib, hib, hbeq⟩ := Finset.mem_image.mp (hφ_mem b)
    refine ⟨ia, hia, ib, hib, ?_⟩
    rw [hdot ia hia ib hib, haeq, hbeq]
    rw [show φ a - φ b = -(φ b - φ a) by ring, hab, Real.cos_neg, Real.cos_pi]
  push Not at hopp
  have hlast_gt : φ i0 + Real.pi < φ ilast := by
    have hgt : Real.pi < φ ilast - φ i0 := lt_of_le_of_ne hwrap (Ne.symm (hopp i0 ilast))
    linarith
  let P : Finset (Fin k) := Finset.univ.filter (fun m => φ m < φ i0 + Real.pi)
  have hP_ne : P.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [Real.pi_pos]⟩⟩
  let m : Fin k := P.max' hP_ne
  have hm_mem : m ∈ P := Finset.max'_mem P hP_ne
  have hm_lt : φ m < φ i0 + Real.pi := (Finset.mem_filter.mp hm_mem).2
  have hm_lt_last : m.1 < k - 1 := by
    by_contra hge
    have hm_eq : m = ilast := Fin.ext (le_antisymm (Nat.le_sub_one_of_lt m.2) (Nat.le_of_not_lt hge))
    rw [hm_eq] at hm_lt
    linarith
  have hm1_lt : m.1 + 1 < k := by omega
  let m1 : Fin k := ⟨m.1 + 1, hm1_lt⟩
  have hm1_ge : φ i0 + Real.pi ≤ φ m1 := by
    by_contra hlt
    push Not at hlt
    have hm1_in : m1 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hle : m1 ≤ m := Finset.le_max' P m1 hm1_in
    change m.1 + 1 ≤ m.1 at hle
    omega
  have hm1_gt : φ i0 + Real.pi < φ m1 := by
    have hgt : Real.pi < φ m1 - φ i0 := lt_of_le_of_ne (by linarith) (Ne.symm (hopp i0 m1))
    linarith
  have hgap_m : φ m1 - φ m < Real.pi :=
    lt_of_le_of_ne (hgap m hm1_lt) (hopp m m1)
  have hm_gt_0 : φ i0 < φ m := by
    have hne : m ≠ i0 := by
      intro heq
      have : φ m1 - φ i0 ≤ Real.pi := by rw [← heq]; exact hgap m hm1_lt
      linarith
    have hpos : 0 < m.1 := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
    exact φ.strictMono hpos
  right; right
  obtain ⟨ia, hia, haeq⟩ := Finset.mem_image.mp (hφ_mem i0)
  obtain ⟨ib, hib, hbeq⟩ := Finset.mem_image.mp (hφ_mem m)
  obtain ⟨ic, hic, hceq⟩ := Finset.mem_image.mp (hφ_mem m1)
  let α := φ m - φ i0
  let β := φ m1 - φ m
  let γ := 2 * Real.pi - (φ m1 - φ i0)
  refine ⟨ia, hia, ib, hib, ic, hic, α, β, γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith [φ.strictMono (show m < m1 from Nat.lt_succ_self m.1)]
  · linarith
  · linarith [(hφ_bounds m1).2, (hφ_bounds i0).1]
  · linarith
  · dsimp only [α, β, γ]; ring
  · rw [hdot ia hia ib hib, haeq, hbeq]
    dsimp only [α]; rw [show φ m - φ i0 = -(φ i0 - φ m) by ring, Real.cos_neg]
  · rw [hdot ib hib ic hic, hbeq, hceq]
    dsimp only [β]; rw [show φ m1 - φ m = -(φ m - φ m1) by ring, Real.cos_neg]
  · rw [hdot ic hic ia hia, hceq, haeq]
    dsimp only [γ]; rw [show 2 * Real.pi - (φ m1 - φ i0) = -(φ m1 - φ i0) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg]

/-- Strict monotonicity of hyperbolic angles under additive radius shift `rᵢ ↦ rᵢ + l`. -/
private lemma hyp_angle_strict_mono {r₁ r₂ l c c' θ' : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hl : 0 < l)
    (hc'0 : 0 ≤ c') (hc'c : c' ≤ c)
    (htri_lo : |r₁ - r₂| ≤ c) (htri_hi : c ≤ r₁ + r₂)
    (hθ'0 : 0 < θ') (hθ'pi : θ' < Real.pi)
    (hcos' : Real.cos θ' =
      (Real.cosh (r₁ + l) * Real.cosh (r₂ + l) - Real.cosh c') /
        (Real.sinh (r₁ + l) * Real.sinh (r₂ + l))) :
    θ' < Real.arccos
      ((Real.cosh r₁ * Real.cosh r₂ - Real.cosh c) / (Real.sinh r₁ * Real.sinh r₂)) := by
  have hd₁ : 0 < r₁ + l := by linarith
  have hd₂ : 0 < r₂ + l := by linarith
  have hs₁ : 0 < Real.sinh r₁ := Real.sinh_pos_iff.mpr hr₁
  have hs₂ : 0 < Real.sinh r₂ := Real.sinh_pos_iff.mpr hr₂
  have hsd₁ : 0 < Real.sinh (r₁ + l) := Real.sinh_pos_iff.mpr hd₁
  have hsd₂ : 0 < Real.sinh (r₂ + l) := Real.sinh_pos_iff.mpr hd₂
  have hs₁_lt : Real.sinh r₁ < Real.sinh (r₁ + l) := Real.sinh_strictMono (by linarith)
  have hs₂_lt : Real.sinh r₂ < Real.sinh (r₂ + l) := Real.sinh_strictMono (by linarith)
  have hden_lt : Real.sinh r₁ * Real.sinh r₂ < Real.sinh (r₁ + l) * Real.sinh (r₂ + l) :=
    mul_lt_mul'' hs₁_lt hs₂_lt (le_of_lt hs₁) (le_of_lt hs₂)
  have hden_pos : 0 < Real.sinh r₁ * Real.sinh r₂ := mul_pos hs₁ hs₂
  have hden'_pos : 0 < Real.sinh (r₁ + l) * Real.sinh (r₂ + l) := mul_pos hsd₁ hsd₂
  have harg_mem : (Real.cosh r₁ * Real.cosh r₂ - Real.cosh c) / (Real.sinh r₁ * Real.sinh r₂) ∈
      Set.Icc (-1 : ℝ) 1 := by
    have hhi : Real.cosh c ≤ Real.cosh (r₁ + r₂) :=
      (cosh_le_cosh_iff (by linarith) (by linarith)).mpr htri_hi
    have hlo : Real.cosh (r₁ - r₂) ≤ Real.cosh c := by
      rw [← Real.cosh_abs]
      exact (cosh_le_cosh_iff (abs_nonneg _) (by linarith)).mpr htri_lo
    rw [Real.cosh_add] at hhi
    rw [Real.cosh_sub] at hlo
    constructor
    · rw [le_div_iff₀ hden_pos]; linarith
    · rw [div_le_iff₀ hden_pos]; linarith
  let θ := Real.arccos
    ((Real.cosh r₁ * Real.cosh r₂ - Real.cosh c) / (Real.sinh r₁ * Real.sinh r₂))
  have hcos : Real.cos θ =
      (Real.cosh r₁ * Real.cosh r₂ - Real.cosh c) / (Real.sinh r₁ * Real.sinh r₂) :=
    Real.cos_arccos harg_mem.1 harg_mem.2
  have h1sub' : 1 - Real.cos θ' =
      (Real.cosh c' - Real.cosh (r₁ - r₂)) / (Real.sinh (r₁ + l) * Real.sinh (r₂ + l)) := by
    rw [hcos']
    have hsub : Real.cosh (r₁ + l) * Real.cosh (r₂ + l) -
        Real.sinh (r₁ + l) * Real.sinh (r₂ + l) = Real.cosh (r₁ - r₂) := by
      rw [← Real.cosh_sub]; congr 1; ring
    field_simp [ne_of_gt hden'_pos]
    linarith
  have h1sub : 1 - Real.cos θ =
      (Real.cosh c - Real.cosh (r₁ - r₂)) / (Real.sinh r₁ * Real.sinh r₂) := by
    rw [hcos]
    have hsub := Real.cosh_sub r₁ r₂
    field_simp [ne_of_gt hden_pos]
    linarith
  have hcos'_lt_one : Real.cos θ' < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
      ⟨le_of_lt hθ'0, le_of_lt hθ'pi⟩ hθ'0
  have hnum'_pos : 0 < Real.cosh c' - Real.cosh (r₁ - r₂) := by
    have : 0 < 1 - Real.cos θ' := by linarith
    rw [h1sub', div_pos_iff_of_pos_right hden'_pos] at this
    exact this
  have hnum_le : Real.cosh c' - Real.cosh (r₁ - r₂) ≤ Real.cosh c - Real.cosh (r₁ - r₂) := by
    have : Real.cosh c' ≤ Real.cosh c :=
      (cosh_le_cosh_iff hc'0 (by linarith)).mpr hc'c
    linarith
  have h1sub_lt : 1 - Real.cos θ' < 1 - Real.cos θ := by
    rw [h1sub', h1sub]
    calc (Real.cosh c' - Real.cosh (r₁ - r₂)) / (Real.sinh (r₁ + l) * Real.sinh (r₂ + l))
        < (Real.cosh c' - Real.cosh (r₁ - r₂)) / (Real.sinh r₁ * Real.sinh r₂) :=
          div_lt_div_of_pos_left hnum'_pos hden_pos hden_lt
      _ ≤ (Real.cosh c - Real.cosh (r₁ - r₂)) / (Real.sinh r₁ * Real.sinh r₂) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
  have hcos_lt : Real.cos θ < Real.cos θ' := by linarith
  by_contra hge
  push Not at hge
  have hle : Real.cos θ' ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨le_of_lt hθ'0, le_of_lt hθ'pi⟩ hge
  linarith

/-- The hyperboloid subset of `Fin 3 → ℝ`. -/
private def h2Set : Set (Fin 3 → ℝ) :=
  {v | minkowskiInner v v = -1 ∧ 1 ≤ v 0}

private lemma continuous_minkowskiInner_left (u : Fin 3 → ℝ) :
    Continuous (fun v : Fin 3 → ℝ => minkowskiInner u v) := by
  unfold minkowskiInner
  fun_prop

private lemma continuous_minkowskiInner_right (u : Fin 3 → ℝ) :
    Continuous (fun v : Fin 3 → ℝ => minkowskiInner v u) := by
  unfold minkowskiInner
  fun_prop

private lemma isClosed_h2Set : IsClosed h2Set := by
  have h1 : IsClosed {v : Fin 3 → ℝ | minkowskiInner v v = -1} :=
    isClosed_eq (by unfold minkowskiInner; fun_prop) continuous_const
  have h2 : IsClosed {v : Fin 3 → ℝ | (1 : ℝ) ≤ v 0} :=
    isClosed_le continuous_const (continuous_apply 0)
  exact h1.inter h2

/-- A closed hyperbolic ball `{v ∈ h2Set | -⟨v, u⟩ ≤ cosh r}` in `Fin 3 → ℝ`. -/
private noncomputable def h2ClosedBall (u : H2) (r : ℝ) : Set (Fin 3 → ℝ) :=
  {v ∈ h2Set | -minkowskiInner v u.val ≤ Real.cosh r}

private lemma isClosed_h2ClosedBall (u : H2) (r : ℝ) : IsClosed (h2ClosedBall u r) := by
  apply isClosed_h2Set.inter
  exact isClosed_le (continuous_minkowskiInner_right u.val).neg continuous_const

private lemma isCompact_h2ClosedBall (u : H2) (r : ℝ) : IsCompact (h2ClosedBall u r) := by
  let R : ℝ := 2 * u.val 0 * Real.cosh r
  refine (isCompact_closedBall (0 : Fin 3 → ℝ) R).of_isClosed_subset
    (isClosed_h2ClosedBall u r) ?_
  intro v ⟨⟨hv1, hv0⟩, hbd⟩
  let vh2 : H2 := ⟨v, hv1, by linarith⟩
  have ⟨hb0, hb1, hb2⟩ := h2_coord_bound u vh2
  have hv0_le : v 0 ≤ R := by
    have hcomm : -minkowskiInner u.val v ≤ Real.cosh r := by
      rw [minkowskiInner_comm]; exact hbd
    have h2u : 0 ≤ 2 * u.val 0 := by linarith [u.pos_time]
    calc v 0 ≤ 2 * u.val 0 * (-minkowskiInner u.val v) := hb0
      _ ≤ 2 * u.val 0 * Real.cosh r := mul_le_mul_of_nonneg_left hcomm h2u
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |v 0| ≤ R
    rw [abs_of_nonneg (by linarith)]
    exact hv0_le
  · change |v 1| ≤ R
    exact le_trans hb1 hv0_le
  · change |v 2| ≤ R
    exact le_trans hb2 hv0_le

/-- Finite ball intersection property in `ℍ²` for `CBB(-1)` spaces (Kirszbraun core lemma). -/
private lemma h2_finite_ball_inter {X : Type*} [MetricSpace X] (hX : HasCurvatureGeNegOne X)
    {n : ℕ} (hn : 0 < n) (p : X) (a : Fin n → X) (y : Fin n → H2)
    (hlip : ∀ i j : Fin n, h2Dist (y i) (y j) ≤ dist (a i) (a j)) :
    ∃ z : H2, ∀ i : Fin n, h2Dist z (y i) ≤ dist p (a i) := by
  let i0 : Fin n := ⟨0, hn⟩
  by_cases hhit : ∃ i : Fin n, dist p (a i) = 0
  · obtain ⟨i, hi⟩ := hhit
    have hpeq : p = a i := dist_eq_zero.mp hi
    refine ⟨y i, fun j => ?_⟩
    rw [hpeq]
    exact hlip i j
  push Not at hhit
  have hr_pos : ∀ i : Fin n, 0 < dist p (a i) := fun i =>
    lt_of_le_of_ne dist_nonneg (Ne.symm (hhit i))
  have ha_ne_p : ∀ i : Fin n, a i ≠ p := fun i h => hhit i (by rw [h, dist_self])
  let L : (Fin 3 → ℝ) → ℝ := fun v =>
    Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩
      (fun i => Real.arcosh (-minkowskiInner v (y i).val) - dist p (a i))
  have hL_cont : ContinuousOn L h2Set := by
    have hcomp : ∀ i : Fin n,
        ContinuousOn (fun v : Fin 3 → ℝ => Real.arcosh (-minkowskiInner v (y i).val) - dist p (a i))
          h2Set := by
      intro i
      refine ContinuousOn.sub ?_ continuousOn_const
      refine Real.continuousOn_arcosh.comp (continuous_minkowskiInner_right (y i).val).neg.continuousOn ?_
      intro v hv
      let vh2 : H2 := ⟨v, hv.1, by linarith [hv.2]⟩
      exact neg_minkowskiInner_ge_one vh2 (y i)
    have hsup : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
        ContinuousOn (fun v => s.sup' hs
          (fun i => Real.arcosh (-minkowskiInner v (y i).val) - dist p (a i))) h2Set := by
      intro s
      refine Finset.induction_on s (fun hs => (Finset.not_nonempty_empty hs).elim) ?_
      intro b s hbs ih _
      by_cases hs' : s.Nonempty
      · have heq : (fun v => (insert b s).sup' (Finset.insert_nonempty b s)
            (fun i => Real.arcosh (-minkowskiInner v (y i).val) - dist p (a i))) =
            (fun v => max (Real.arcosh (-minkowskiInner v (y b).val) - dist p (a b))
              (s.sup' hs' (fun i => Real.arcosh (-minkowskiInner v (y i).val) - dist p (a i)))) := by
          funext v; exact Finset.sup'_insert hs' _
        rw [heq]
        exact fun x hx => (hcomp b x hx).max (ih hs' x hx)
      · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        subst hs_empty
        simpa using hcomp b
    exact hsup Finset.univ ⟨i0, Finset.mem_univ _⟩
  let R₀ : ℝ := max 0 (L (y i0).val + dist p (a i0) + 1)
  let K : Set (Fin 3 → ℝ) := h2ClosedBall (y i0) R₀
  have hK_sub : K ⊆ h2Set := fun _ hv => hv.1
  have hK_ne : K.Nonempty := by
    refine ⟨(y i0).val, ⟨(y i0).on_hyperboloid, h2_val_zero_ge_one (y i0)⟩, ?_⟩
    rw [(y i0).on_hyperboloid, neg_neg]
    exact Real.one_le_cosh R₀
  have hK_comp : IsCompact K := isCompact_h2ClosedBall (y i0) R₀
  obtain ⟨vstar, hvstar_K, hvstar_min⟩ := hK_comp.exists_isMinOn hK_ne (hL_cont.mono hK_sub)
  let ystar : H2 := ⟨vstar, hvstar_K.1.1, by linarith [hvstar_K.1.2]⟩
  have hglobal_min : ∀ z : H2, L ystar.val ≤ L z.val := by
    intro z
    by_cases hzK : z.val ∈ K
    · exact hvstar_min hzK
    · have hy0K : (y i0).val ∈ K := by
        refine ⟨⟨(y i0).on_hyperboloid, h2_val_zero_ge_one (y i0)⟩, ?_⟩
        rw [(y i0).on_hyperboloid, neg_neg]; exact Real.one_le_cosh R₀
      have h1 : L ystar.val ≤ L (y i0).val := hvstar_min hy0K
      have hz_out : Real.cosh R₀ < -minkowskiInner z.val (y i0).val := by
        by_contra hle; push Not at hle
        exact hzK ⟨⟨z.on_hyperboloid, h2_val_zero_ge_one z⟩, hle⟩
      have hd_gt : R₀ < h2Dist z (y i0) := by
        rw [← cosh_h2Dist z (y i0)] at hz_out
        exact (cosh_lt_cosh_iff (le_max_left _ _) (h2Dist_nonneg _ _)).mp hz_out
      have h2 : L (y i0).val < L z.val := by
        have hle_sup : h2Dist z (y i0) - dist p (a i0) ≤ L z.val :=
          Finset.le_sup' (f := fun i => Real.arcosh (-minkowskiInner z.val (y i).val) - dist p (a i))
            (Finset.mem_univ i0)
        have hR : L (y i0).val + dist p (a i0) + 1 ≤ R₀ := le_max_right _ _
        linarith
      linarith
  let lstar : ℝ := L ystar.val
  have hdist_le : ∀ i : Fin n, h2Dist ystar (y i) - dist p (a i) ≤ lstar := fun i =>
    Finset.le_sup' (f := fun j => Real.arcosh (-minkowskiInner ystar.val (y j).val) - dist p (a j))
      (Finset.mem_univ i)
  by_cases hl : lstar ≤ 0
  · refine ⟨ystar, fun i => ?_⟩
    linarith [hdist_le i]
  exfalso
  push Not at hl
  let I : Finset (Fin n) := Finset.univ.filter (fun i => h2Dist ystar (y i) - dist p (a i) = lstar)
  have hI_ne : I.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨i0, Finset.mem_univ _⟩
      (fun j => Real.arcosh (-minkowskiInner ystar.val (y j).val) - dist p (a j))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
  have hdi_eq : ∀ i ∈ I, h2Dist ystar (y i) = dist p (a i) + lstar := by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    linarith
  have hdi_pos : ∀ i ∈ I, 0 < h2Dist ystar (y i) := fun i hi => by
    rw [hdi_eq i hi]; linarith [hr_pos i]
  let v : Fin n → ℝ × ℝ := fun i =>
    (minkowskiInner (frameE1 ystar) (y i).val / Real.sinh (h2Dist ystar (y i)),
     minkowskiInner (frameE2 ystar) (y i).val / Real.sinh (h2Dist ystar (y i)))
  have hv_unit : ∀ i ∈ I, (v i).1 ^ 2 + (v i).2 ^ 2 = 1 := by
    intro i hi
    have hs_ne : Real.sinh (h2Dist ystar (y i)) ≠ 0 :=
      ne_of_gt (Real.sinh_pos_iff.mpr (hdi_pos i hi))
    have hpar := frame_parseval ystar (y i).val (y i).val
    rw [(y i).on_hyperboloid, minkowskiInner_comm (y i).val ystar.val,
      minkowskiInner_comm (y i).val (frameE1 ystar),
      minkowskiInner_comm (y i).val (frameE2 ystar)] at hpar
    have hcosh := cosh_h2Dist ystar (y i)
    have hcs := Real.cosh_sq_sub_sinh_sq (h2Dist ystar (y i))
    dsimp only [v]
    field_simp [hs_ne]
    have hneg : minkowskiInner ystar.val (y i).val = -Real.cosh (h2Dist ystar (y i)) := by linarith
    rw [hneg] at hpar
    linarith
  have hv_dot : ∀ i ∈ I, ∀ j ∈ I,
      (v i).1 * (v j).1 + (v i).2 * (v j).2 =
        (Real.cosh (h2Dist ystar (y i)) * Real.cosh (h2Dist ystar (y j)) -
          Real.cosh (h2Dist (y i) (y j))) /
          (Real.sinh (h2Dist ystar (y i)) * Real.sinh (h2Dist ystar (y j))) := by
    intro i hi j hj
    have hsi : Real.sinh (h2Dist ystar (y i)) ≠ 0 :=
      ne_of_gt (Real.sinh_pos_iff.mpr (hdi_pos i hi))
    have hsj : Real.sinh (h2Dist ystar (y j)) ≠ 0 :=
      ne_of_gt (Real.sinh_pos_iff.mpr (hdi_pos j hj))
    have hpar := frame_parseval ystar (y i).val (y j).val
    rw [minkowskiInner_comm (y i).val ystar.val, minkowskiInner_comm (y j).val ystar.val,
      minkowskiInner_comm (y i).val (frameE1 ystar), minkowskiInner_comm (y j).val (frameE1 ystar),
      minkowskiInner_comm (y i).val (frameE2 ystar), minkowskiInner_comm (y j).val (frameE2 ystar)] at hpar
    have hci := cosh_h2Dist ystar (y i)
    have hcj := cosh_h2Dist ystar (y j)
    have hcij := cosh_h2Dist (y i) (y j)
    dsimp only [v]
    field_simp [hsi, hsj]
    linear_combination -hpar + hcij -
      Real.cosh (h2Dist ystar (y j)) * hci +
      minkowskiInner ystar.val (y i).val * hcj
  rcases unit_vectors_trichotomy I hI_ne v hv_unit with
    ⟨w, hw_unit, hw_pos⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, k, hk, α, β, γ,
      hα0, hαpi, hβ0, hβpi, hγ0, hγpi, hsum2pi, hcosα, hcosβ, hcosγ⟩
  · have hstep : ∀ idx : Fin n, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
        h2Dist (h2Ray ystar w.1 w.2 hw_unit t) (y idx) - dist p (a idx) < lstar := by
      intro idx
      by_cases hidx : idx ∈ I
      · have hd_pos : 0 < h2Dist ystar (y idx) := hdi_pos idx hidx
        have hsd_pos : 0 < Real.sinh (h2Dist ystar (y idx)) := Real.sinh_pos_iff.mpr hd_pos
        have hdot_pos : 0 < w.1 * minkowskiInner (frameE1 ystar) (y idx).val +
            w.2 * minkowskiInner (frameE2 ystar) (y idx).val := by
          have h1 := hw_pos idx hidx
          dsimp only [v] at h1
          have h2 : w.1 * (minkowskiInner (frameE1 ystar) (y idx).val / Real.sinh (h2Dist ystar (y idx))) +
              w.2 * (minkowskiInner (frameE2 ystar) (y idx).val / Real.sinh (h2Dist ystar (y idx))) =
              (w.1 * minkowskiInner (frameE1 ystar) (y idx).val +
                w.2 * minkowskiInner (frameE2 ystar) (y idx).val) / Real.sinh (h2Dist ystar (y idx)) := by ring
          rw [h2, div_pos_iff_of_pos_right hsd_pos] at h1
          exact h1
        let A := Real.cosh (h2Dist ystar (y idx))
        let B := w.1 * minkowskiInner (frameE1 ystar) (y idx).val +
            w.2 * minkowskiInner (frameE2 ystar) (y idx).val
        have hcont_f : Continuous (fun t : ℝ =>
            Real.sinh (t / 2) * A - Real.cosh (t / 2) * B) := by fun_prop
        have hf0 : Real.sinh (0 / 2) * A - Real.cosh (0 / 2) * B < 0 := by
          simp only [zero_div, Real.sinh_zero, zero_mul, Real.cosh_zero, one_mul, zero_sub]
          linarith
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_f.continuousAt
          (-(Real.sinh (0 / 2) * A - Real.cosh (0 / 2) * B)) (by linarith)
        refine ⟨δ, hδ_pos, fun t ht0 htδ => ?_⟩
        have hf_neg : Real.sinh (t / 2) * A - Real.cosh (t / 2) * B < 0 := by
          have hdist_t : dist t 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht0]
          have hclose := hδ hdist_t
          rw [Real.dist_eq] at hclose
          linarith [(abs_lt.mp hclose).2]
        have hsh_pos : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.mpr (by linarith)
        have hcosh_sub : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
          have h1 := Real.cosh_two_mul (t / 2)
          have h2 := Real.cosh_sq_sub_sinh_sq (t / 2)
          rw [show 2 * (t / 2) = t by ring] at h1
          linarith
        have hsinh_double : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
          have h1 := Real.sinh_two_mul (t / 2)
          rw [show 2 * (t / 2) = t by ring] at h1
          linarith
        have hinner_lt : -minkowskiInner (h2Ray ystar w.1 w.2 hw_unit t).val (y idx).val <
            Real.cosh (h2Dist ystar (y idx)) := by
          rw [neg_minkowskiInner_h2Ray, ← cosh_h2Dist]
          have hdiff : (Real.cosh t - 1) * A - Real.sinh t * B =
              2 * Real.sinh (t / 2) * (Real.sinh (t / 2) * A - Real.cosh (t / 2) * B) := by
            rw [hcosh_sub, hsinh_double]; ring
          have hneg : (Real.cosh t - 1) * A - Real.sinh t * B < 0 := by
            rw [hdiff]
            exact mul_neg_of_pos_of_neg (by linarith) hf_neg
          dsimp only [A, B] at hneg
          linarith
        have hlt_d : h2Dist (h2Ray ystar w.1 w.2 hw_unit t) (y idx) < h2Dist ystar (y idx) :=
          (h2Dist_lt_iff _ _ (h2Dist_nonneg _ _)).mpr hinner_lt
        linarith [hdi_eq idx hidx]
      · have hlt0 : h2Dist ystar (y idx) - dist p (a idx) < lstar :=
          lt_of_le_of_ne (hdist_le idx) (fun heq => hidx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
        have hr_l : 0 ≤ dist p (a idx) + lstar := by linarith [hr_pos idx]
        have hinner0 : -minkowskiInner ystar.val (y idx).val < Real.cosh (dist p (a idx) + lstar) :=
          (h2Dist_lt_iff ystar (y idx) hr_l).mp (by linarith)
        have hcont_g : Continuous (fun t : ℝ =>
            -minkowskiInner (h2Ray ystar w.1 w.2 hw_unit t).val (y idx).val) := by
          have heq : (fun t : ℝ => -minkowskiInner (h2Ray ystar w.1 w.2 hw_unit t).val (y idx).val) =
              (fun t : ℝ => Real.cosh t * (-minkowskiInner ystar.val (y idx).val) -
                Real.sinh t * (w.1 * minkowskiInner (frameE1 ystar) (y idx).val +
                  w.2 * minkowskiInner (frameE2 ystar) (y idx).val)) := by
            funext t; exact neg_minkowskiInner_h2Ray ystar (y idx) w.1 w.2 hw_unit t
          rw [heq]; fun_prop
        let ε := Real.cosh (dist p (a idx) + lstar) - (-minkowskiInner ystar.val (y idx).val)
        have hε : 0 < ε := by linarith
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_g.continuousAt ε hε
        refine ⟨δ, hδ_pos, fun t ht0 htδ => ?_⟩
        have hg0 : -minkowskiInner (h2Ray ystar w.1 w.2 hw_unit 0).val (y idx).val =
            -minkowskiInner ystar.val (y idx).val := by
          rw [neg_minkowskiInner_h2Ray]; simp
        have hdist_t : dist t 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht0]
        have hclose := hδ hdist_t
        rw [Real.dist_eq, hg0] at hclose
        have hinner_lt : -minkowskiInner (h2Ray ystar w.1 w.2 hw_unit t).val (y idx).val <
            Real.cosh (dist p (a idx) + lstar) := by
          linarith [(abs_lt.mp hclose).2]
        have hlt_d : h2Dist (h2Ray ystar w.1 w.2 hw_unit t) (y idx) < dist p (a idx) + lstar :=
          (h2Dist_lt_iff _ _ hr_l).mpr hinner_lt
        linarith
    choose δ hδ_pos hδ_lt using hstep
    let δmin : ℝ := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ δ
    have hδmin_pos : 0 < δmin := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨i0, Finset.mem_univ _⟩ δ
      dsimp only [δmin]
      rw [hj]
      exact hδ_pos j
    let t₀ := δmin / 2
    have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; linarith
    have hL_lt : L (h2Ray ystar w.1 w.2 hw_unit t₀).val < lstar := by
      obtain ⟨idx, _, hidx⟩ := Finset.exists_mem_eq_sup' ⟨i0, Finset.mem_univ _⟩
        (fun i => Real.arcosh (-minkowskiInner (h2Ray ystar w.1 w.2 hw_unit t₀).val (y i).val) -
          dist p (a i))
      dsimp only [L]
      rw [hidx]
      have ht₀_lt : t₀ < δ idx := by
        have hle : δmin ≤ δ idx := Finset.inf'_le δ (Finset.mem_univ idx)
        dsimp only [t₀]
        linarith
      exact hδ_lt idx t₀ ht₀_pos ht₀_lt
    linarith [hglobal_min (h2Ray ystar w.1 w.2 hw_unit t₀)]
  · rw [hv_dot i hi j hj] at hij
    have hsi : 0 < Real.sinh (h2Dist ystar (y i)) := Real.sinh_pos_iff.mpr (hdi_pos i hi)
    have hsj : 0 < Real.sinh (h2Dist ystar (y j)) := Real.sinh_pos_iff.mpr (hdi_pos j hj)
    have hden : Real.sinh (h2Dist ystar (y i)) * Real.sinh (h2Dist ystar (y j)) ≠ 0 :=
      ne_of_gt (mul_pos hsi hsj)
    have hcosh_eq : Real.cosh (h2Dist (y i) (y j)) =
        Real.cosh (h2Dist ystar (y i) + h2Dist ystar (y j)) := by
      rw [Real.cosh_add]
      field_simp [hden] at hij
      linarith
    have hd_eq : h2Dist (y i) (y j) = h2Dist ystar (y i) + h2Dist ystar (y j) :=
      cosh_inj_nonneg (h2Dist_nonneg _ _) (by linarith [hdi_pos i hi, hdi_pos j hj]) hcosh_eq
    have htri : dist (a i) (a j) ≤ dist p (a i) + dist p (a j) := by
      calc dist (a i) (a j) ≤ dist (a i) p + dist p (a j) := dist_triangle _ _ _
        _ = dist p (a i) + dist p (a j) := by rw [dist_comm]
    have h1 := hlip i j
    have h2 := hdi_eq i hi
    have h3 := hdi_eq j hj
    linarith
  · have hstep3 : ∀ (u w : Fin n) (hu : u ∈ I) (hw : w ∈ I) (θ : ℝ),
        0 < θ → θ < Real.pi →
        Real.cos θ = (v u).1 * (v w).1 + (v u).2 * (v w).2 →
        θ < hypCompAngle p (a u) (a w) := by
      intro u w hu hw θ hθ0 hθpi hcosθ
      rw [hv_dot u hu w hw, hdi_eq u hu, hdi_eq w hw] at hcosθ
      have htri_lo : |dist p (a u) - dist p (a w)| ≤ dist (a u) (a w) := by
        rw [abs_le]; constructor
        · linarith [dist_triangle p (a u) (a w)]
        · linarith [dist_triangle p (a w) (a u), dist_comm (a w) (a u)]
      have htri_hi : dist (a u) (a w) ≤ dist p (a u) + dist p (a w) := by
        calc dist (a u) (a w) ≤ dist (a u) p + dist p (a w) := dist_triangle _ _ _
          _ = dist p (a u) + dist p (a w) := by rw [dist_comm]
      exact hyp_angle_strict_mono (hr_pos u) (hr_pos w) hl (h2Dist_nonneg _ _) (hlip u w)
        htri_lo htri_hi hθ0 hθpi hcosθ
    have hα_lt := hstep3 i j hi hj α hα0 hαpi hcosα
    have hβ_lt := hstep3 j k hj hk β hβ0 hβpi hcosβ
    have hγ_lt := hstep3 k i hk hi γ hγ0 hγpi hcosγ
    have h4 := hX p (a i) (a j) (a k) (ha_ne_p i) (ha_ne_p j) (ha_ne_p k)
    linarith

/-- Infinite ball intersection property in `ℍ²` via compactness of closed hyperbolic balls. -/
private lemma h2_ball_inter {X : Type*} [MetricSpace X] (hX : HasCurvatureGeNegOne X)
    (G : Set (X × H2)) (hG_ne : G.Nonempty)
    (hG_lip : ∀ p ∈ G, ∀ q ∈ G, h2Dist p.2 q.2 ≤ dist p.1 q.1)
    (x : X) :
    ∃ z : H2, ∀ p ∈ G, h2Dist z p.2 ≤ dist x p.1 := by
  classical
  obtain ⟨p₀, hp₀⟩ := hG_ne
  let s : Set (Fin 3 → ℝ) := h2ClosedBall p₀.2 (dist x p₀.1)
  let t : G → Set (Fin 3 → ℝ) := fun q => h2ClosedBall q.1.2 (dist x q.1.1)
  have hs_comp : IsCompact s := isCompact_h2ClosedBall p₀.2 (dist x p₀.1)
  have ht_closed : ∀ q : G, IsClosed (t q) := fun q => isClosed_h2ClosedBall q.1.2 (dist x q.1.1)
  have hfin : ∀ u : Finset G, (s ∩ ⋂ q ∈ u, t q).Nonempty := by
    intro u
    let p₀' : G := ⟨p₀, hp₀⟩
    let u' : Finset G := insert p₀' u
    have hu'_pos : 0 < u'.card := Finset.card_pos.mpr (Finset.insert_nonempty _ _)
    let e : Fin u'.card ≃ u' := (Fintype.equivFinOfCardEq (Fintype.card_coe u')).symm
    let a : Fin u'.card → X := fun k => (e k).1.1.1
    let y : Fin u'.card → H2 := fun k => (e k).1.1.2
    have hlip : ∀ i j : Fin u'.card, h2Dist (y i) (y j) ≤ dist (a i) (a j) := fun i j =>
      hG_lip (e i).1.1 (e i).1.2 (e j).1.1 (e j).1.2
    obtain ⟨z, hz⟩ := h2_finite_ball_inter hX hu'_pos x a y hlip
    refine ⟨z.val, ?_, ?_⟩
    · have hp0_mem : p₀' ∈ u' := Finset.mem_insert_self _ _
      let k₀ := e.symm ⟨p₀', hp0_mem⟩
      have hk₀ := hz k₀
      simp only [a, y, k₀, Equiv.apply_symm_apply] at hk₀
      exact ⟨⟨z.on_hyperboloid, h2_val_zero_ge_one z⟩, (h2Dist_le_iff z p₀.2 dist_nonneg).mp hk₀⟩
    · rw [Set.mem_iInter₂]
      intro q hqu
      have hq_mem : q ∈ u' := Finset.mem_insert_of_mem hqu
      let kq := e.symm ⟨q, hq_mem⟩
      have hkq := hz kq
      simp only [a, y, kq, Equiv.apply_symm_apply] at hkq
      exact ⟨⟨z.on_hyperboloid, h2_val_zero_ge_one z⟩, (h2Dist_le_iff z q.1.2 dist_nonneg).mp hkq⟩
  obtain ⟨v, hv_s, hv_inter⟩ := hs_comp.inter_iInter_nonempty t ht_closed hfin
  let z : H2 := ⟨v, hv_s.1.1, by linarith [hv_s.1.2]⟩
  refine ⟨z, fun q hq => ?_⟩
  have hv_q : v ∈ t ⟨q, hq⟩ := Set.mem_iInter.mp hv_inter ⟨q, hq⟩
  exact (h2Dist_le_iff z q.2 dist_nonneg).mpr hv_q.2

/-- Kirszbraun's extension theorem from a `CBB(-1)` metric space to `ℍ²`. -/
private lemma kirszbraun_h2 {X : Type*} [MetricSpace X] (hX : HasCurvatureGeNegOne X)
    (G₀ : Set (X × H2)) (hG₀_ne : G₀.Nonempty)
    (hG₀_lip : ∀ p ∈ G₀, ∀ q ∈ G₀, h2Dist p.2 q.2 ≤ dist p.1 q.1) :
    ∃ F : X → H2,
      (∀ x y : X, h2Dist (F x) (F y) ≤ dist x y) ∧
      (∀ p ∈ G₀, F p.1 = p.2) := by
  let Valid : Set (Set (X × H2)) :=
    {G | G₀ ⊆ G ∧ ∀ p ∈ G, ∀ q ∈ G, h2Dist p.2 q.2 ≤ dist p.1 q.1}
  have hG₀_valid : G₀ ∈ Valid := ⟨Set.Subset.refl _, hG₀_lip⟩
  have hchain : ∀ c ⊆ Valid, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ Valid, ∀ G ∈ c, G ⊆ ub := by
    intro c hc hch hc_ne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun G hG => Set.subset_sUnion_of_mem hG⟩
    · obtain ⟨G, hG⟩ := hc_ne
      exact Set.Subset.trans (hc hG).1 (Set.subset_sUnion_of_mem hG)
    · intro p hp q hq
      obtain ⟨G₁, hG₁c, hpG₁⟩ := Set.mem_sUnion.mp hp
      obtain ⟨G₂, hG₂c, hqG₂⟩ := Set.mem_sUnion.mp hq
      rcases hch.total hG₁c hG₂c with h12 | h21
      · exact (hc hG₂c).2 p (h12 hpG₁) q hqG₂
      · exact (hc hG₁c).2 p hpG₁ q (h21 hqG₂)
  obtain ⟨G, hG_sub0, hG_max⟩ := zorn_subset_nonempty Valid hchain G₀ hG₀_valid
  have hG_mem : G ∈ Valid := hG_max.prop
  have htotal : ∀ x : X, ∃ y : H2, (x, y) ∈ G := by
    intro x
    by_contra hnone
    push Not at hnone
    have hG_ne : G.Nonempty := hG₀_ne.mono hG_sub0
    obtain ⟨z, hz⟩ := h2_ball_inter hX G hG_ne hG_mem.2 x
    let G' : Set (X × H2) := insert (x, z) G
    have hG'_valid : G' ∈ Valid := by
      refine ⟨Set.Subset.trans hG_sub0 (Set.subset_insert _ _), ?_⟩
      intro p hp q hq
      rcases hp with rfl | hpG <;> rcases hq with rfl | hqG
      · simp [h2Dist_self]
      · exact hz q hqG
      · rw [h2Dist_comm, dist_comm]; exact hz p hpG
      · exact hG_mem.2 p hpG q hqG
    have hsub : G ⊆ G' := Set.subset_insert _ _
    have hG'sub : G' ⊆ G := hG_max.le_of_ge hG'_valid hsub
    exact hnone z (hG'sub (Set.mem_insert _ _))
  let F : X → H2 := fun x => Classical.choose (htotal x)
  have hF_mem : ∀ x : X, (x, F x) ∈ G := fun x => Classical.choose_spec (htotal x)
  refine ⟨F, fun x y => hG_mem.2 (x, F x) (hF_mem x) (y, F y) (hF_mem y), fun p hp => ?_⟩
  have h0 : h2Dist (F p.1) p.2 ≤ dist p.1 p.1 :=
    hG_mem.2 (p.1, F p.1) (hF_mem p.1) p (hG_sub0 hp)
  rw [dist_self] at h0
  exact (h2Dist_eq_zero_iff (F p.1) p.2).mp (le_antisymm h0 (h2Dist_nonneg _ _))

/-! ### Part 4: `1`-Lipschitz nearest-point projection onto `h2Triangle a' b' c'` -/

private def h2TriangleVec (a' b' c' : H2) : Set (Fin 3 → ℝ) :=
  {v ∈ h2Set | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
    ∀ i : Fin 3, v i = α * a'.val i + β * b'.val i + γ * c'.val i}

private lemma h2TriangleVec_compact (a' b' c' : H2) :
    IsCompact (h2TriangleVec a' b' c') := by
  let f : (ℝ × ℝ × ℝ) → (Fin 3 → ℝ) := fun t i =>
    t.1 * a'.val i + t.2.1 * b'.val i + t.2.2 * c'.val i
  have hf_cont : Continuous f := by
    refine continuous_pi fun i => ?_
    fun_prop
  let S : Set (ℝ × ℝ × ℝ) :=
    {t | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧ t.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ t.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      minkowskiInner (f t) (f t) = -1}
  have hcube : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {t : ℝ × ℝ × ℝ | t.1 ∈ Set.Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {t : ℝ × ℝ × ℝ | t.2.1 ∈ Set.Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage (continuous_fst.comp continuous_snd)
    have h3 : IsClosed {t : ℝ × ℝ × ℝ | t.2.2 ∈ Set.Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage (continuous_snd.comp continuous_snd)
    have h4 : IsClosed {t : ℝ × ℝ × ℝ | minkowskiInner (f t) (f t) = -1} :=
      isClosed_eq (by unfold minkowskiInner; fun_prop) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hS_comp : IsCompact S := hcube.of_isClosed_subset hS_closed fun t ht =>
    ⟨ht.1, ht.2.1, ht.2.2.1⟩
  have himg : h2TriangleVec a' b' c' = f '' S := by
    ext v
    constructor
    · rintro ⟨⟨hv1, _⟩, α, β, γ, hα, hβ, hγ, hv⟩
      have hfv : f (α, β, γ) = v := funext fun i => (hv i).symm
      have hab := neg_minkowskiInner_ge_one a' b'
      have hbc := neg_minkowskiInner_ge_one b' c'
      have hca := neg_minkowskiInner_ge_one c' a'
      have haa := a'.on_hyperboloid
      have hbb := b'.on_hyperboloid
      have hcc := c'.on_hyperboloid
      have hsum_sq : (α + β + γ) ^ 2 ≤ 1 := by
        have hvv : -minkowskiInner v v = 1 := by rw [hv1]; ring
        have hexp : -minkowskiInner v v =
            α ^ 2 + β ^ 2 + γ ^ 2 +
            2 * α * β * (-minkowskiInner a'.val b'.val) +
            2 * β * γ * (-minkowskiInner b'.val c'.val) +
            2 * γ * α * (-minkowskiInner c'.val a'.val) := by
          rw [← hfv]
          unfold f minkowskiInner at haa hbb hcc ⊢
          linear_combination -α ^ 2 * haa - β ^ 2 * hbb - γ ^ 2 * hcc
        nlinarith [mul_nonneg hα hβ, mul_nonneg hβ hγ, mul_nonneg hγ hα]
      have hsum_le : α + β + γ ≤ 1 := by nlinarith
      refine ⟨(α, β, γ), ⟨⟨hα, by linarith⟩, ⟨hβ, by linarith⟩, ⟨hγ, by linarith⟩, ?_⟩, hfv⟩
      rw [hfv]; exact hv1
    · rintro ⟨⟨α, β, γ⟩, ⟨⟨hα, _⟩, ⟨hβ, _⟩, ⟨hγ, _⟩, h1⟩, rfl⟩
      refine ⟨⟨h1, ?_⟩, α, β, γ, hα, hβ, hγ, fun _ => rfl⟩
      have hv0_pos : 0 < f (α, β, γ) 0 := by
        have hsum_pos : 0 < α + β + γ := by
          by_contra hle; push Not at hle
          have hα0 : α = 0 := by linarith
          have hβ0 : β = 0 := by linarith
          have hγ0 : γ = 0 := by linarith
          subst hα0; subst hβ0; subst hγ0
          simp [f, minkowskiInner] at h1
        have ha0 := h2_val_zero_ge_one a'
        have hb0 := h2_val_zero_ge_one b'
        have hc0 := h2_val_zero_ge_one c'
        dsimp only [f]
        nlinarith
      unfold minkowskiInner at h1
      nlinarith [sq_nonneg (f (α, β, γ) 1), sq_nonneg (f (α, β, γ) 2)]
  rw [himg]
  exact hS_comp.image hf_cont

private lemma h2TriangleVec_nonempty (a' b' c' : H2) :
    (h2TriangleVec a' b' c').Nonempty :=
  ⟨a'.val, ⟨a'.on_hyperboloid, h2_val_zero_ge_one a'⟩, 1, 0, 0,
    zero_le_one, le_refl 0, le_refl 0, fun i => by simp⟩

private lemma h2Triangle_geodesic_convex (a' b' c' : H2) {p q : H2}
    (hp : p ∈ h2Triangle a' b' c') (hq : q ∈ h2Triangle a' b' c')
    {t : ℝ} :
    h2Geodesic p q t ∈ h2Triangle a' b' c' := by
  unfold h2Geodesic
  split_ifs with h
  · obtain ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hpv⟩ := hp
    obtain ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hqv⟩ := hq
    have hs1 : 0 ≤ Real.sinh (h2Dist p q - t) / Real.sinh (h2Dist p q) :=
      div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr h.2.2))
        (le_of_lt (Real.sinh_pos_iff.mpr h.1))
    have hs2 : 0 ≤ Real.sinh t / Real.sinh (h2Dist p q) :=
      div_nonneg (Real.sinh_nonneg_iff.mpr h.2.1)
        (le_of_lt (Real.sinh_pos_iff.mpr h.1))
    refine ⟨(Real.sinh (h2Dist p q - t) / Real.sinh (h2Dist p q)) * α₁ +
        (Real.sinh t / Real.sinh (h2Dist p q)) * α₂,
      (Real.sinh (h2Dist p q - t) / Real.sinh (h2Dist p q)) * β₁ +
        (Real.sinh t / Real.sinh (h2Dist p q)) * β₂,
      (Real.sinh (h2Dist p q - t) / Real.sinh (h2Dist p q)) * γ₁ +
        (Real.sinh t / Real.sinh (h2Dist p q)) * γ₂,
      by positivity, by positivity, by positivity, fun i => ?_⟩
    dsimp only
    rw [hpv i, hqv i]
    ring
  · exact hp

/-- Nearest-point projection onto `h2Triangle a' b' c'`. -/
private noncomputable def h2TriangleProj (a' b' c' : H2) (x : H2) : H2 :=
  let hmin := (h2TriangleVec_compact a' b' c').exists_isMinOn
    (h2TriangleVec_nonempty a' b' c')
    ((continuous_minkowskiInner_left x.val).neg.continuousOn)
  let v := Classical.choose hmin
  let hv := (Classical.choose_spec hmin).1
  ⟨v, hv.1.1, by linarith [hv.1.2]⟩

private lemma h2TriangleProj_mem (a' b' c' x : H2) :
    h2TriangleProj a' b' c' x ∈ h2Triangle a' b' c' := by
  let hmin := (h2TriangleVec_compact a' b' c').exists_isMinOn
    (h2TriangleVec_nonempty a' b' c')
    ((continuous_minkowskiInner_left x.val).neg.continuousOn)
  exact (Classical.choose_spec hmin).1.2

private lemma h2TriangleProj_min (a' b' c' x z : H2) (hz : z ∈ h2Triangle a' b' c') :
    -minkowskiInner x.val (h2TriangleProj a' b' c' x).val ≤ -minkowskiInner x.val z.val := by
  let hmin := (h2TriangleVec_compact a' b' c').exists_isMinOn
    (h2TriangleVec_nonempty a' b' c')
    ((continuous_minkowskiInner_left x.val).neg.continuousOn)
  have hz' : z.val ∈ h2TriangleVec a' b' c' := ⟨⟨z.on_hyperboloid, h2_val_zero_ge_one z⟩, hz⟩
  exact (Classical.choose_spec hmin).2 hz'

private lemma h2TriangleProj_self (a' b' c' x : H2) (hx : x ∈ h2Triangle a' b' c') :
    h2TriangleProj a' b' c' x = x := by
  have hle := h2TriangleProj_min a' b' c' x x hx
  rw [x.on_hyperboloid, neg_neg] at hle
  have hge := neg_minkowskiInner_ge_one x (h2TriangleProj a' b' c' x)
  exact ((neg_minkowskiInner_eq_one_iff x (h2TriangleProj a' b' c' x)).mp (le_antisymm hle hge)).symm

/-- First-order optimality condition for nearest-point projection onto `h2Triangle`:
the angle at `p = π x` toward any `q ∈ h2Triangle` is obtuse (`⟨x, v⟩ ≤ 0`). -/
private lemma h2TriangleProj_obtuse (a' b' c' x q : H2)
    (hq : q ∈ h2Triangle a' b' c') (hne : h2TriangleProj a' b' c' x ≠ q) :
    let p := h2TriangleProj a' b' c' x
    let D := h2Dist p q
    let v : Fin 3 → ℝ := fun i => (q.val i - Real.cosh D * p.val i) / Real.sinh D
    minkowskiInner x.val v ≤ 0 := by
  intro p D v
  have hp : p ∈ h2Triangle a' b' c' := h2TriangleProj_mem a' b' c' x
  have hD_pos : 0 < D := lt_of_le_of_ne (h2Dist_nonneg p q)
    (Ne.symm (fun h => hne ((h2Dist_eq_zero_iff p q).mp h)))
  have hsinhD : Real.sinh (h2Dist p q) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hD_pos)
  have hle_t : ∀ t : ℝ, 0 < t → t ≤ D →
      minkowskiInner x.val v ≤
        ((Real.cosh t - 1) / Real.sinh t) * (-minkowskiInner x.val p.val) := by
    intro t ht0 htD
    have hγ_mem : h2Geodesic p q t ∈ h2Triangle a' b' c' :=
      h2Triangle_geodesic_convex a' b' c' hp hq
    have hmin := h2TriangleProj_min a' b' c' x (h2Geodesic p q t) hγ_mem
    have hcond : 0 < h2Dist p q ∧ 0 ≤ t ∧ t ≤ h2Dist p q := ⟨hD_pos, le_of_lt ht0, htD⟩
    have hγ_val : ∀ i : Fin 3, (h2Geodesic p q t).val i =
        Real.cosh t * p.val i + Real.sinh t * v i := by
      intro i
      unfold h2Geodesic
      rw [dif_pos hcond]
      dsimp only [v, D]
      rw [Real.sinh_sub]
      field_simp [hsinhD]
      ring
    have hinner_eq : -minkowskiInner x.val (h2Geodesic p q t).val =
        Real.cosh t * (-minkowskiInner x.val p.val) - Real.sinh t * minkowskiInner x.val v := by
      unfold minkowskiInner
      rw [hγ_val 0, hγ_val 1, hγ_val 2]
      ring
    rw [hinner_eq] at hmin
    have hst_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht0
    rw [div_mul_eq_mul_div, le_div_iff₀ hst_pos]
    linarith
  by_contra hpos
  push Not at hpos
  let A := -minkowskiInner x.val p.val
  let B := minkowskiInner x.val v
  have hcont : Continuous (fun t : ℝ => Real.sinh (t / 2) * A - Real.cosh (t / 2) * B) := by
    fun_prop
  have hf0 : Real.sinh (0 / 2) * A - Real.cosh (0 / 2) * B < 0 := by
    simp only [zero_div, Real.sinh_zero, zero_mul, Real.cosh_zero, one_mul, zero_sub]
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (-(Real.sinh (0 / 2) * A - Real.cosh (0 / 2) * B)) (by linarith)
  let t := min D (δ / 2)
  have ht0 : 0 < t := lt_min hD_pos (by linarith)
  have htD : t ≤ D := min_le_left _ _
  have htδ : t < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclose := hδ (show dist t 0 < δ by rwa [Real.dist_eq, sub_zero, abs_of_pos ht0])
  rw [Real.dist_eq] at hclose
  have hf_neg : Real.sinh (t / 2) * A - Real.cosh (t / 2) * B < 0 := by
    linarith [(abs_lt.mp hclose).2]
  have hsh_pos : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hcosh_sub : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
    have h1 := Real.cosh_two_mul (t / 2)
    have h2 := Real.cosh_sq_sub_sinh_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1
    linarith
  have hsinh_double : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
    have h1 := Real.sinh_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1
    linarith
  have hbound := hle_t t ht0 htD
  have hst_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht0
  rw [div_mul_eq_mul_div, le_div_iff₀ hst_pos] at hbound
  have hdiff : (Real.cosh t - 1) * A - Real.sinh t * B =
      2 * Real.sinh (t / 2) * (Real.sinh (t / 2) * A - Real.cosh (t / 2) * B) := by
    rw [hcosh_sub, hsinh_double]; ring
  have hneg : (Real.cosh t - 1) * A - Real.sinh t * B < 0 := by
    rw [hdiff]; exact mul_neg_of_pos_of_neg (by linarith) hf_neg
  dsimp only [A, B] at hneg
  linarith

/-- Pure algebraic boost inequality on the hyperboloid for `h2TriangleProj_one_lip`. -/
private lemma hyperboloid_boost_ineq {D x₀ x₁ x₂ y₀ y₁ y₂ : ℝ}
    (hD_pos : 0 < D) (hx0_ge : 1 ≤ x₀) (hx1_le : x₁ ≤ 0)
    (hy0'_ge : 1 ≤ y₀ * Real.cosh D - y₁ * Real.sinh D)
    (hy1'_ge : 0 ≤ -y₀ * Real.sinh D + y₁ * Real.cosh D)
    (hx_norm : x₀ ^ 2 - x₁ ^ 2 - x₂ ^ 2 = 1)
    (hy_norm : y₀ ^ 2 - y₁ ^ 2 - y₂ ^ 2 = 1) :
    Real.cosh D ≤ x₀ * y₀ - x₁ * y₁ - x₂ * y₂ := by
  set y₀' := y₀ * Real.cosh D - y₁ * Real.sinh D
  set y₁' := -y₀ * Real.sinh D + y₁ * Real.cosh D
  have hcs := Real.cosh_sq_sub_sinh_sq D
  have hsinhD_pos : 0 < Real.sinh D := Real.sinh_pos_iff.mpr hD_pos
  have hcoshD_ge : 1 ≤ Real.cosh D := Real.one_le_cosh D
  have hy'_norm : y₀' ^ 2 - y₁' ^ 2 - y₂ ^ 2 = 1 := by
    dsimp only [y₀', y₁']
    linear_combination hy_norm + (y₀ ^ 2 - y₁ ^ 2) * hcs
  have hy0_from : y₀ = y₀' * Real.cosh D + y₁' * Real.sinh D := by
    dsimp only [y₀', y₁']
    linear_combination -y₀ * hcs
  have hy1_from : y₁ = y₀' * Real.sinh D + y₁' * Real.cosh D := by
    dsimp only [y₀', y₁']
    linear_combination -y₁ * hcs
  have hxy_eq : x₀ * y₀ - x₁ * y₁ - x₂ * y₂ =
      (x₀ * y₀' - x₁ * y₁') * Real.cosh D + (x₀ * y₁' - x₁ * y₀') * Real.sinh D - x₂ * y₂ := by
    linear_combination x₀ * hy0_from - x₁ * hy1_from
  have hcs_xy : 1 + |x₂ * y₂| ≤ x₀ * y₀' := by
    have h1 : 1 + x₂ ^ 2 ≤ x₀ ^ 2 := by nlinarith [sq_nonneg x₁]
    have h2 : 1 + y₂ ^ 2 ≤ y₀' ^ 2 := by nlinarith [sq_nonneg y₁']
    have hprod : (1 + |x₂ * y₂|) ^ 2 ≤ (x₀ * y₀') ^ 2 := by
      have hmid : (1 + x₂ ^ 2) * (1 + y₂ ^ 2) =
          (1 + |x₂ * y₂|) ^ 2 + (|x₂| - |y₂|) ^ 2 := by
        rw [abs_mul]; nlinarith [sq_abs x₂, sq_abs y₂]
      calc (1 + |x₂ * y₂|) ^ 2
          ≤ (1 + x₂ ^ 2) * (1 + y₂ ^ 2) := by nlinarith [sq_nonneg (|x₂| - |y₂|)]
        _ ≤ x₀ ^ 2 * y₀' ^ 2 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (x₀ * y₀') ^ 2 := by ring
    have hxy0_nn : 0 ≤ x₀ * y₀' := mul_nonneg (by linarith) (by linarith)
    exact (sq_le_sq₀ (by positivity) hxy0_nn).mp hprod
  rw [hxy_eq]
  have hterm1 : Real.cosh D ≤ x₀ * y₀' * Real.cosh D - x₂ * y₂ := by
    have h1 : (1 + |x₂ * y₂|) * Real.cosh D ≤ x₀ * y₀' * Real.cosh D :=
      mul_le_mul_of_nonneg_right hcs_xy (by linarith)
    have h2 : 0 ≤ |x₂ * y₂| * (Real.cosh D - 1) :=
      mul_nonneg (abs_nonneg _) (by linarith)
    have h3 : x₂ * y₂ ≤ |x₂ * y₂| := le_abs_self _
    linarith
  have hterm2 : 0 ≤ (-x₁ * y₁') * Real.cosh D := by
    have h1 : 0 ≤ (-x₁) * y₁' := mul_nonneg (by linarith) hy1'_ge
    exact mul_nonneg (by linarith) (by linarith)
  have hterm3 : 0 ≤ (x₀ * y₁' - x₁ * y₀') * Real.sinh D := by
    have h1 : 0 ≤ x₀ * y₁' := mul_nonneg (by linarith) hy1'_ge
    have h2 : 0 ≤ (-x₁) * y₀' := mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg (by linarith) (le_of_lt hsinhD_pos)
  linarith

/-- Nearest-point projection onto `h2Triangle a' b' c'` is `1`-Lipschitz. -/
private lemma h2TriangleProj_one_lip (a' b' c' x y : H2) :
    h2Dist (h2TriangleProj a' b' c' x) (h2TriangleProj a' b' c' y) ≤ h2Dist x y := by
  let p := h2TriangleProj a' b' c' x
  let q := h2TriangleProj a' b' c' y
  by_cases hpq : p = q
  · change h2Dist p q ≤ h2Dist x y
    rw [hpq, h2Dist_self]
    exact h2Dist_nonneg x y
  change h2Dist p q ≤ h2Dist x y
  rw [h2Dist_le_h2Dist_iff]
  let D := h2Dist p q
  have hD_pos : 0 < D := lt_of_le_of_ne (h2Dist_nonneg p q)
    (Ne.symm (fun h => hpq ((h2Dist_eq_zero_iff p q).mp h)))
  have hsinhD_pos : 0 < Real.sinh D := Real.sinh_pos_iff.mpr hD_pos
  have hsinhD_ne : Real.sinh D ≠ 0 := ne_of_gt hsinhD_pos
  let e₀ : Fin 3 → ℝ := p.val
  let e₁ : Fin 3 → ℝ := fun i => (q.val i - Real.cosh D * p.val i) / Real.sinh D
  let e₂ : Fin 3 → ℝ := ![
    e₀ 1 * e₁ 2 - e₀ 2 * e₁ 1,
    e₀ 0 * e₁ 2 - e₀ 2 * e₁ 0,
    e₀ 1 * e₁ 0 - e₀ 0 * e₁ 1]
  have he00 : minkowskiInner e₀ e₀ = -1 := p.on_hyperboloid
  have he01 : minkowskiInner e₀ e₁ = 0 := by
    have hpp := p.on_hyperboloid
    have hpq_c : Real.cosh D = -minkowskiInner p.val q.val := cosh_h2Dist p q
    dsimp only [e₀, e₁]
    unfold minkowskiInner at hpp hpq_c ⊢
    field_simp [hsinhD_ne]
    linear_combination hpq_c - Real.cosh D * hpp
  have he11 : minkowskiInner e₁ e₁ = 1 := by
    have hpp := p.on_hyperboloid
    have hqq := q.on_hyperboloid
    have hpq_c : Real.cosh D = -minkowskiInner p.val q.val := cosh_h2Dist p q
    have hcs := Real.cosh_sq_sub_sinh_sq D
    dsimp only [e₁]
    unfold minkowskiInner at hpp hqq hpq_c ⊢
    field_simp [hsinhD_ne]
    linear_combination hqq + Real.cosh D ^ 2 * hpp - 2 * Real.cosh D * hpq_c + hcs
  have he02 : minkowskiInner e₀ e₂ = 0 := by
    dsimp only [e₂]; unfold minkowskiInner
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have he12 : minkowskiInner e₁ e₂ = 0 := by
    dsimp only [e₂]; unfold minkowskiInner
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have he22 : minkowskiInner e₂ e₂ = 1 := by
    have hdet : -(minkowskiInner e₀ e₀ * minkowskiInner e₁ e₁ - minkowskiInner e₀ e₁ ^ 2) = 1 := by
      rw [he00, he11, he01]; ring
    dsimp only [e₂]; unfold minkowskiInner at hdet ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [show -(e₀ 1 * e₁ 2 - e₀ 2 * e₁ 1) ^ 2 + (e₀ 0 * e₁ 2 - e₀ 2 * e₁ 0) ^ 2 +
        (e₀ 1 * e₁ 0 - e₀ 0 * e₁ 1) ^ 2 =
        -((-(e₀ 0 * e₀ 0) + e₀ 1 * e₀ 1 + e₀ 2 * e₀ 2) *
          (-(e₁ 0 * e₁ 0) + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2) -
          (-(e₀ 0 * e₁ 0) + e₀ 1 * e₁ 1 + e₀ 2 * e₁ 2) ^ 2) by ring]
  have hparseval : ∀ u v : Fin 3 → ℝ,
      minkowskiInner u v =
        -(minkowskiInner u e₀ * minkowskiInner v e₀) +
          minkowskiInner u e₁ * minkowskiInner v e₁ +
          minkowskiInner u e₂ * minkowskiInner v e₂ :=
    lorentz_parseval e₀ e₁ e₂ he00 he11 he22 he01 he02 he12
  let x₀ := -minkowskiInner x.val e₀
  let x₁ := minkowskiInner x.val e₁
  let x₂ := minkowskiInner x.val e₂
  let y₀ := -minkowskiInner y.val e₀
  let y₁ := minkowskiInner y.val e₁
  let y₂ := minkowskiInner y.val e₂
  have hx0_ge : 1 ≤ x₀ := neg_minkowskiInner_ge_one x p
  have hx1_le : x₁ ≤ 0 := h2TriangleProj_obtuse a' b' c' x q (h2TriangleProj_mem a' b' c' y) hpq
  have hy0'_eq : y₀ * Real.cosh D - y₁ * Real.sinh D = -minkowskiInner y.val q.val := by
    dsimp only [y₀, y₁, e₀, e₁]
    unfold minkowskiInner
    field_simp [hsinhD_ne]
    ring
  have hy0'_ge : 1 ≤ y₀ * Real.cosh D - y₁ * Real.sinh D := by
    rw [hy0'_eq]; exact neg_minkowskiInner_ge_one y q
  have hy1'_ge : 0 ≤ -y₀ * Real.sinh D + y₁ * Real.cosh D := by
    have hobt := h2TriangleProj_obtuse a' b' c' y p (h2TriangleProj_mem a' b' c' x) (Ne.symm hpq)
    dsimp only at hobt
    have hDc : h2Dist q p = D := h2Dist_comm q p
    rw [hDc] at hobt
    have heq : -y₀ * Real.sinh D + y₁ * Real.cosh D = -minkowskiInner y.val
        (fun i => (p.val i - Real.cosh D * q.val i) / Real.sinh D) := by
      dsimp only [y₀, y₁, e₀, e₁]
      have hcs := Real.cosh_sq_sub_sinh_sq D
      unfold minkowskiInner
      field_simp [hsinhD_ne]
      linear_combination -(-(y.val 0 * p.val 0) + y.val 1 * p.val 1 + y.val 2 * p.val 2) * hcs
    linarith
  have hx_norm : x₀ ^ 2 - x₁ ^ 2 - x₂ ^ 2 = 1 := by
    have hp := hparseval x.val x.val
    rw [x.on_hyperboloid] at hp
    dsimp only [x₀, x₁, x₂]
    linarith
  have hy_norm : y₀ ^ 2 - y₁ ^ 2 - y₂ ^ 2 = 1 := by
    have hp := hparseval y.val y.val
    rw [y.on_hyperboloid] at hp
    dsimp only [y₀, y₁, y₂]
    linarith
  have hxy_par : -minkowskiInner x.val y.val = x₀ * y₀ - x₁ * y₁ - x₂ * y₂ := by
    have hp := hparseval x.val y.val
    dsimp only [x₀, x₁, x₂, y₀, y₁, y₂]
    linarith
  rw [← cosh_h2Dist p q, hxy_par]
  exact hyperboloid_boost_ineq hD_pos hx0_ge hx1_le hy0'_ge hy1'_ge hx_norm hy_norm

/-! ### Part 5: Assembly of the main theorem -/

private lemma main_proof :
    ∀ (X : Type*) [MetricSpace X], HasCurvatureGeNegOne X →
      ∀ (a b c : X) (γab γbc γca : ℝ → X),
        IsGeodesicSegment a b γab →
        IsGeodesicSegment b c γbc →
        IsGeodesicSegment c a γca →
        ∀ (a' b' c' : H2),
          h2Dist a' b' = dist a b →
          h2Dist b' c' = dist b c →
          h2Dist c' a' = dist c a →
          ∃ φ : X → H2,
            (∀ x y : X, h2Dist (φ x) (φ y) ≤ dist x y) ∧
            (∀ x : X, φ x ∈ h2Triangle a' b' c') ∧
            (∀ t ∈ Set.Icc 0 (dist a b), φ (γab t) = h2Geodesic a' b' t) ∧
            (∀ t ∈ Set.Icc 0 (dist b c), φ (γbc t) = h2Geodesic b' c' t) ∧
            (∀ t ∈ Set.Icc 0 (dist c a), φ (γca t) = h2Geodesic c' a' t) := by
  intro X _ hX a b c γab γbc γca hγab hγbc hγca a' b' c' hab hbc hca
  let G₀ : Set (X × H2) :=
    {p | (∃ t ∈ Set.Icc 0 (dist a b), p = (γab t, h2Geodesic a' b' t)) ∨
         (∃ t ∈ Set.Icc 0 (dist b c), p = (γbc t, h2Geodesic b' c' t)) ∨
         (∃ t ∈ Set.Icc 0 (dist c a), p = (γca t, h2Geodesic c' a' t))}
  have hG₀_ne : G₀.Nonempty :=
    ⟨(γab 0, h2Geodesic a' b' 0), Or.inl ⟨0, ⟨le_refl 0, dist_nonneg⟩, rfl⟩⟩
  have hG₀_lip : ∀ p ∈ G₀, ∀ q ∈ G₀, h2Dist p.2 q.2 ≤ dist p.1 q.1 := by
    intro p hp q hq
    rcases hp with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
    rcases hq with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [h2Geodesic_dist a' b' (by rwa [hab]) (by rwa [hab]), hγab.2.2 t ht s hs]
    · exact side_side_comparison hX hγab hγbc hab hbc hca ht hs
    · rw [h2Dist_comm, dist_comm]
      exact side_side_comparison hX hγca hγab hca hab hbc hs ht
    · rw [h2Dist_comm, dist_comm]
      exact side_side_comparison hX hγab hγbc hab hbc hca hs ht
    · rw [h2Geodesic_dist b' c' (by rwa [hbc]) (by rwa [hbc]), hγbc.2.2 t ht s hs]
    · exact side_side_comparison hX hγbc hγca hbc hca hab ht hs
    · exact side_side_comparison hX hγca hγab hca hab hbc ht hs
    · rw [h2Dist_comm, dist_comm]
      exact side_side_comparison hX hγbc hγca hbc hca hab hs ht
    · rw [h2Geodesic_dist c' a' (by rwa [hca]) (by rwa [hca]), hγca.2.2 t ht s hs]
  obtain ⟨F, hF_lip, hF_ext⟩ := kirszbraun_h2 hX G₀ hG₀_ne hG₀_lip
  refine ⟨fun x => h2TriangleProj a' b' c' (F x), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact le_trans (h2TriangleProj_one_lip a' b' c' (F x) (F y)) (hF_lip x y)
  · intro x
    exact h2TriangleProj_mem a' b' c' (F x)
  · intro t ht
    dsimp only
    have hFt : F (γab t) = h2Geodesic a' b' t :=
      hF_ext (γab t, h2Geodesic a' b' t) (Or.inl ⟨t, ht, rfl⟩)
    rw [hFt]
    exact h2TriangleProj_self a' b' c' _ (h2Geodesic_mem_h2Triangle_ab a' b' c')
  · intro t ht
    dsimp only
    have hFt : F (γbc t) = h2Geodesic b' c' t :=
      hF_ext (γbc t, h2Geodesic b' c' t) (Or.inr (Or.inl ⟨t, ht, rfl⟩))
    rw [hFt]
    exact h2TriangleProj_self a' b' c' _ (h2Geodesic_mem_h2Triangle_bc a' b' c')
  · intro t ht
    dsimp only
    have hFt : F (γca t) = h2Geodesic c' a' t :=
      hF_ext (γca t, h2Geodesic c' a' t) (Or.inr (Or.inr ⟨t, ht, rfl⟩))
    rw [hFt]
    exact h2TriangleProj_self a' b' c' _ (h2Geodesic_mem_h2Triangle_ca a' b' c')

end OMA.P_mo_89866

theorem OMA.solution : type_of% @OMA.S_mo_89866.main :=
  fun X _ hX a b c γab γbc γca hγab hγbc hγca a' b' c' hab hbc hca =>
    OMA.P_mo_89866.main_proof X hX a b c γab γbc γca hγab hγbc hγca a' b' c' hab hbc hca
