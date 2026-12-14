import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2

-- Proof of wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R2.H1
-- Credit: @bigdegenenergy

/-!
# Periodic Billiard Paths in Non-Obtuse Triangles

We prove `H1`: every non-obtuse triangle in the plane has a periodic billiard path.
* **Acute case** (all three vertex inner products strictly positive): Fagnano's 1775 orthic
  triangle, whose bounce points are the feet of the three altitudes, forms a period-3 billiard
  path. All reflection identities are proved purely via inner-product algebra with explicit
  positive scaling factors.
* **Right case** (one vertex inner product equals zero): after cycling and translating the right
  angle to the origin (using the invariance lemmas from the reduction), we construct an explicit
  period-6 billiard path bouncing perpendicularly off the hypotenuse and reflecting across both
  legs.
-/

namespace OMA.P_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H1

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path
open OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2

private lemma reflectDir_smul_right (u w : Plane) (c : ℝ) :
    reflectDir u (c • w) = c • reflectDir u w := by
  unfold reflectDir
  rw [real_inner_smul_left]
  have h : 2 * (c * inner ℝ w u) / inner ℝ u u = c * (2 * inner ℝ w u / inner ℝ u u) := by ring
  rw [h, mul_smul, smul_sub]

private lemma reflectDir_perp {u w : Plane} (hw : inner ℝ w u = 0) :
    reflectDir u w = -w := by
  simp [reflectDir, hw]

private lemma reflectDir_ortho_left {a b : Plane} (hab : inner ℝ a b = 0) (ha : a ≠ 0) (x y : ℝ) :
    reflectDir a (x • a + y • b) = x • a - y • b := by
  unfold reflectDir
  have haa : inner ℝ a a ≠ 0 := ne_of_gt (real_inner_self_pos.mpr ha)
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact hab
  have hdot : inner ℝ (x • a + y • b) a = x * inner ℝ a a := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hba, mul_zero, add_zero]
  rw [hdot]
  have hdiv : 2 * (x * inner ℝ a a) / inner ℝ a a = 2 * x := by
    field_simp [haa]
  rw [hdiv]
  module

private lemma reflectDir_ortho_right {a b : Plane} (hab : inner ℝ a b = 0) (hb : b ≠ 0) (x y : ℝ) :
    reflectDir (-b) (x • a + y • b) = -(x • a) + y • b := by
  unfold reflectDir
  have hbb : inner ℝ b b ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hb)
  have hdot : inner ℝ (x • a + y • b) (-b) = -(y * inner ℝ b b) := by
    rw [inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hab, mul_zero, zero_add]
  have hden : inner ℝ (-b) (-b) = inner ℝ b b := by
    rw [inner_neg_left, inner_neg_right, neg_neg]
  rw [hdot, hden]
  have hdiv : 2 * -(y * inner ℝ b b) / inner ℝ b b = -(2 * y) := by
    field_simp [hbb]
  rw [hdiv]
  module

/-- Acute case: Fagnano's orthic 3-cycle of altitude feet. -/
private lemma hasPeriodicBilliardPath_acute (v : Fin 3 → Plane)
    (hacute : ∀ j : Fin 3, 0 < inner ℝ (v (j + 1) - v j) (v (j + 2) - v j)) :
    HasPeriodicBilliardPath v := by
  let d : Fin 3 → ℝ := fun j => inner ℝ (v (j + 1) - v j) (v (j + 2) - v j)
  let S : Fin 3 → ℝ := fun j => d (j + 1) + d (j + 2)
  let f : Fin 3 → Plane := fun j =>
    (d (j + 2) / S j) • v (j + 1) + (d (j + 1) / S j) • v (j + 2)
  have hd_pos : ∀ j : Fin 3, 0 < d j := hacute
  have hS_pos : ∀ j : Fin 3, 0 < S j := fun j => add_pos (hd_pos (j + 1)) (hd_pos (j + 2))
  let s : ℕ → Fin 3 := fun i => ⟨i % 3, Nat.mod_lt i (by omega)⟩
  let q : ℕ → Plane := fun i => f (s i)
  refine ⟨3, q, s, by omega, ?_, ?_, ?_, ?_⟩
  · intro i
    have hs : s (i + 3) = s i := Fin.ext (Nat.add_mod_right i 3)
    exact ⟨congrArg f hs, hs⟩
  · intro i
    set j := s i
    refine ⟨d (j + 2) / S j, d (j + 1) / S j, div_pos (hd_pos (j + 2)) (hS_pos j),
      div_pos (hd_pos (j + 1)) (hS_pos j), ?_, rfl⟩
    have hS0 : S j ≠ 0 := ne_of_gt (hS_pos j)
    dsimp only [S] at hS0 ⊢
    field_simp [hS0]
    ring
  · intro i h
    have hval := congrArg Fin.val h
    dsimp [s] at hval
    omega
  · intro i
    set j : Fin 3 := s (i + 1)
    have hsi : s i = j + 2 := by
      apply Fin.ext
      change i % 3 = ((i + 1) % 3 + 2) % 3
      omega
    have hsi2 : s (i + 2) = j + 1 := by
      apply Fin.ext
      change (i + 2) % 3 = ((i + 1) % 3 + 1) % 3
      omega
    change ∃ t : ℝ, 0 < t ∧ f (s (i + 2)) - f j =
      t • reflectDir (v (j + 2) - v (j + 1)) (f j - f (s i))
    rw [hsi, hsi2]
    set a : Plane := v (j + 1) - v j
    set b : Plane := v (j + 2) - v j
    set p : ℝ := d j
    set r₁ : ℝ := d (j + 1)
    set r₂ : ℝ := d (j + 2)
    have hp : 0 < p := hd_pos j
    have hr₁ : 0 < r₁ := hd_pos (j + 1)
    have hr₂ : 0 < r₂ := hd_pos (j + 2)
    have hpq : p + r₁ ≠ 0 := ne_of_gt (add_pos hp hr₁)
    have hpr : p + r₂ ≠ 0 := ne_of_gt (add_pos hp hr₂)
    have hqr : r₁ + r₂ ≠ 0 := ne_of_gt (add_pos hr₁ hr₂)
    have hj11 : j + 1 + 1 = j + 2 := by
      have h2 : (1 : Fin 3) + 1 = 2 := rfl
      rw [add_assoc, h2]
    have hj12 : j + 1 + 2 = j := by
      have h3 : (1 : Fin 3) + 2 = 0 := rfl
      rw [add_assoc, h3, add_zero]
    have hj21 : j + 2 + 1 = j := by
      have h3 : (2 : Fin 3) + 1 = 0 := rfl
      rw [add_assoc, h3, add_zero]
    have hj22 : j + 2 + 2 = j + 1 := by
      have h4 : (2 : Fin 3) + 2 = 1 := rfl
      rw [add_assoc, h4]
    have hab : inner ℝ a b = p := rfl
    have hba : inner ℝ b a = p := by rw [real_inner_comm]
    have hu : v (j + 2) - v (j + 1) = b - a := by simp only [a, b]; abel
    have hr₁_eq : r₁ = inner ℝ (b - a) (-a) := by
      change inner ℝ (v (j + 1 + 1) - v (j + 1)) (v (j + 1 + 2) - v (j + 1)) = _
      rw [hj11, hj12, hu]
      have hneg : v j - v (j + 1) = -a := by simp only [a]; abel
      rw [hneg]
    have hr₂_eq : r₂ = inner ℝ (-b) (a - b) := by
      change inner ℝ (v (j + 2 + 1) - v (j + 2)) (v (j + 2 + 2) - v (j + 2)) = _
      rw [hj21, hj22]
      have h1 : v j - v (j + 2) = -b := by simp only [b]; abel
      have h2 : v (j + 1) - v (j + 2) = a - b := by simp only [a, b]; abel
      rw [h1, h2]
    have haa : inner ℝ a a = p + r₁ := by
      have h : inner ℝ (b - a) (-a) = inner ℝ a a - inner ℝ b a := by
        rw [inner_neg_right, inner_sub_left]; ring
      linarith [hr₁_eq, h, hba]
    have hbb : inner ℝ b b = p + r₂ := by
      have h : inner ℝ (-b) (a - b) = inner ℝ b b - inner ℝ b a := by
        rw [inner_neg_left, inner_sub_right]; ring
      linarith [hr₂_eq, h, hba]
    have ha_u : inner ℝ a (b - a) = -r₁ := by
      rw [inner_sub_right, hab, haa]; ring
    have hb_u : inner ℝ b (b - a) = r₂ := by
      rw [inner_sub_right, hbb, hba]; ring
    have hu_u : inner ℝ (b - a) (b - a) = r₁ + r₂ := by
      rw [inner_sub_left, hb_u, ha_u]; ring
    have hfj : f j - v j = (r₂ / (r₁ + r₂)) • a + (r₁ / (r₁ + r₂)) • b := by
      have hcoef : r₂ / (r₁ + r₂) + r₁ / (r₁ + r₂) = 1 := by field_simp [hqr]; ring
      change (r₂ / (r₁ + r₂)) • v (j + 1) + (r₁ / (r₁ + r₂)) • v (j + 2) - v j = _
      have hvj : v j = (r₂ / (r₁ + r₂)) • v j + (r₁ / (r₁ + r₂)) • v j := by
        rw [← add_smul, hcoef, one_smul]
      conv_lhs => rw [hvj]
      simp only [a, b, smul_sub]
      abel
    have hfj1 : f (j + 1) - v j = (p / (p + r₂)) • b := by
      have hS1 : S (j + 1) = r₂ + p := by dsimp only [S]; rw [hj11, hj12]
      have hcoef : r₂ / (p + r₂) - 1 = -(p / (p + r₂)) := by field_simp [hpr]; ring
      change (d (j + 1 + 2) / S (j + 1)) • v (j + 1 + 1) +
        (d (j + 1 + 1) / S (j + 1)) • v (j + 1 + 2) - v j = _
      rw [hj11, hj12, hS1, add_comm r₂ p]
      change (p / (p + r₂)) • v (j + 2) + (r₂ / (p + r₂)) • v j - v j = _
      calc
        (p / (p + r₂)) • v (j + 2) + (r₂ / (p + r₂)) • v j - v j
            = (p / (p + r₂)) • v (j + 2) + (r₂ / (p + r₂) - 1) • v j := by module
        _ = (p / (p + r₂)) • v (j + 2) + (-(p / (p + r₂))) • v j := by rw [hcoef]
        _ = (p / (p + r₂)) • b := by dsimp only [b]; module
    have hfj2 : f (j + 2) - v j = (p / (p + r₁)) • a := by
      have hS2 : S (j + 2) = p + r₁ := by dsimp only [S]; rw [hj21, hj22]
      have hcoef : r₁ / (p + r₁) - 1 = -(p / (p + r₁)) := by field_simp [hpq]; ring
      change (d (j + 2 + 2) / S (j + 2)) • v (j + 2 + 1) +
        (d (j + 2 + 1) / S (j + 2)) • v (j + 2 + 2) - v j = _
      rw [hj21, hj22, hS2]
      change (r₁ / (p + r₁)) • v j + (p / (p + r₁)) • v (j + 1) - v j = _
      calc
        (r₁ / (p + r₁)) • v j + (p / (p + r₁)) • v (j + 1) - v j
            = (p / (p + r₁)) • v (j + 1) + (r₁ / (p + r₁) - 1) • v j := by module
        _ = (p / (p + r₁)) • v (j + 1) + (-(p / (p + r₁))) • v j := by rw [hcoef]
        _ = (p / (p + r₁)) • a := by dsimp only [a]; module
    have hout : f (j + 1) - f j =
        (r₂ / ((p + r₂) * (r₁ + r₂))) • ((-(p + r₂)) • a + (p - r₁) • b) := by
      have hsub : f (j + 1) - f j = (f (j + 1) - v j) - (f j - v j) := by abel
      rw [hsub, hfj1, hfj]
      have hc1 : -(r₂ / (r₁ + r₂)) = (r₂ / ((p + r₂) * (r₁ + r₂))) * (-(p + r₂)) := by
        field_simp [hpr, hqr]
      have hc2 : p / (p + r₂) - r₁ / (r₁ + r₂) = (r₂ / ((p + r₂) * (r₁ + r₂))) * (p - r₁) := by
        field_simp [hpr, hqr]; ring
      rw [smul_add, smul_smul, smul_smul, ← hc1, ← hc2]
      module
    have hinc : f j - f (j + 2) =
        (r₁ / ((p + r₁) * (r₁ + r₂))) • ((r₂ - p) • a + (p + r₁) • b) := by
      have hsub : f j - f (j + 2) = (f j - v j) - (f (j + 2) - v j) := by abel
      rw [hsub, hfj, hfj2]
      have hc1 : r₂ / (r₁ + r₂) - p / (p + r₁) = (r₁ / ((p + r₁) * (r₁ + r₂))) * (r₂ - p) := by
        field_simp [hpq, hqr]; ring
      have hc2 : r₁ / (r₁ + r₂) = (r₁ / ((p + r₁) * (r₁ + r₂))) * (p + r₁) := by
        field_simp [hpq, hqr]
      rw [smul_add, smul_smul, smul_smul, ← hc1, ← hc2]
      module
    have hrefl_core :
        reflectDir (b - a) ((r₂ - p) • a + (p + r₁) • b) = (-(p + r₂)) • a + (p - r₁) • b := by
      unfold reflectDir
      have hdot : inner ℝ ((r₂ - p) • a + (p + r₁) • b) (b - a) = p * (r₁ + r₂) := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ha_u, hb_u]
        ring
      rw [hdot, hu_u]
      have hdiv : 2 * (p * (r₁ + r₂)) / (r₁ + r₂) = 2 * p := by
        field_simp [hqr]
      rw [hdiv]
      module
    refine ⟨(r₂ * (p + r₁)) / (r₁ * (p + r₂)),
      div_pos (mul_pos hr₂ (add_pos hp hr₁)) (mul_pos hr₁ (add_pos hp hr₂)), ?_⟩
    rw [hu, hout, hinc, reflectDir_smul_right, hrefl_core, smul_smul]
    congr 1
    have hr₁0 : r₁ ≠ 0 := ne_of_gt hr₁
    field_simp [hr₁0, hpq, hpr, hqr]

/-- Right-triangle case normalized with the right angle at `v 0 = 0`. -/
private lemma hasPeriodicBilliardPath_right_origin (v : Fin 3 → Plane)
    (hv : AffineIndependent ℝ v) (hv0 : v 0 = 0) (horth : inner ℝ (v 1) (v 2) = 0) :
    HasPeriodicBilliardPath v := by
  set a : Plane := v 1
  set b : Plane := v 2
  have ha : a ≠ 0 := by
    intro h
    have h10 : v 1 = v 0 := by rw [hv0]; exact h
    exact absurd (hv.injective h10) (by decide)
  have hb : b ≠ 0 := by
    intro h
    have h20 : v 2 = v 0 := by rw [hv0]; exact h
    exact absurd (hv.injective h20) (by decide)
  set A : ℝ := inner ℝ a a
  set B : ℝ := inner ℝ b b
  have hA : 0 < A := real_inner_self_pos.mpr ha
  have hB : 0 < B := real_inner_self_pos.mpr hb
  have hAB : 0 < A + B := add_pos hA hB
  set α : ℝ := A / (A + B)
  set β : ℝ := B / (A + B)
  have hα : 0 < α := div_pos hA hAB
  have hβ : 0 < β := div_pos hB hAB
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hαβ : α + β = 1 := by
    dsimp only [α, β]
    have hAB0 : A + B ≠ 0 := ne_of_gt hAB
    field_simp [hAB0]
  have hβA : β * A = α * B := by
    dsimp only [α, β]
    have hAB0 : A + B ≠ 0 := ne_of_gt hAB
    field_simp [hAB0]
  set P₀ : Plane := (β * (1 + α)) • a + (α ^ 2) • b
  set P₁ : Plane := β • a
  set P₂ : Plane := α • b
  set P₃ : Plane := (β ^ 2) • a + (α * (1 + β)) • b
  set n : Plane := β • a + α • b
  have hn_perp : inner ℝ n (b - a) = 0 := by
    have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact horth
    dsimp only [n]
    rw [inner_sub_right, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      horth, hba]
    change β * 0 + α * B - (β * A + α * 0) = 0
    linarith [hβA]
  have h10 : P₁ - P₀ = (-α) • n := by
    dsimp only [P₁, P₀, n]
    module
  have h21 : P₂ - P₁ = (-β) • a + α • b := by
    dsimp only [P₂, P₁]
    module
  have h32 : P₃ - P₂ = β • n := by
    dsimp only [P₃, P₂, n]
    module
  have h23 : P₂ - P₃ = (-β) • n := by
    dsimp only [P₂, P₃, n]
    module
  have h12 : P₁ - P₂ = β • a + (-α) • b := by
    dsimp only [P₁, P₂]
    module
  have h01 : P₀ - P₁ = α • n := by
    dsimp only [P₀, P₁, n]
    module
  have hdir0 : (sideEnds v 0).2 - (sideEnds v 0).1 = b - a := rfl
  have hdir1 : (sideEnds v 1).2 - (sideEnds v 1).1 = -b := by
    simp only [sideEnds]
    change v 0 - v 2 = -b
    rw [hv0, zero_sub]
  have hdir2 : (sideEnds v 2).2 - (sideEnds v 2).1 = a := by
    simp only [sideEnds]
    change v 1 - v 0 = a
    rw [hv0, sub_zero]
  let s : ℕ → Fin 3 := fun i =>
    match i % 6 with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 0
    | 4 => 1
    | _ => 2
  let q : ℕ → Plane := fun i =>
    match i % 6 with
    | 0 => P₀
    | 1 => P₁
    | 2 => P₂
    | 3 => P₃
    | 4 => P₂
    | _ => P₁
  have hP0_mem : P₀ ∈ openSegment ℝ (sideEnds v 0).1 (sideEnds v 0).2 := by
    refine ⟨β * (1 + α), α ^ 2, mul_pos hβ (by linarith), sq_pos_of_pos hα, ?_, rfl⟩
    nlinarith [hαβ]
  have hP3_mem : P₃ ∈ openSegment ℝ (sideEnds v 0).1 (sideEnds v 0).2 := by
    refine ⟨β ^ 2, α * (1 + β), sq_pos_of_pos hβ, mul_pos hα (by linarith), ?_, rfl⟩
    nlinarith [hαβ]
  have hP2_mem : P₂ ∈ openSegment ℝ (sideEnds v 1).1 (sideEnds v 1).2 := by
    refine ⟨α, β, hα, hβ, hαβ, ?_⟩
    simp only [sideEnds]
    change α • b + β • v 0 = α • b
    rw [hv0, smul_zero, add_zero]
  have hP1_mem : P₁ ∈ openSegment ℝ (sideEnds v 2).1 (sideEnds v 2).2 := by
    refine ⟨α, β, hα, hβ, hαβ, ?_⟩
    simp only [sideEnds]
    change α • v 0 + β • a = β • a
    rw [hv0, smul_zero, zero_add]
  refine ⟨6, q, s, by omega, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [q, s, Nat.add_mod_right]
  · intro i
    have hm : i % 6 < 6 := Nat.mod_lt i (by omega)
    interval_cases h : i % 6
    · simpa [q, s, h] using hP0_mem
    · simpa [q, s, h] using hP1_mem
    · simpa [q, s, h] using hP2_mem
    · simpa [q, s, h] using hP3_mem
    · simpa [q, s, h] using hP2_mem
    · simpa [q, s, h] using hP1_mem
  · intro i
    have hm : i % 6 < 6 := Nat.mod_lt i (by omega)
    interval_cases h : i % 6
    · have h1 : (i + 1) % 6 = 1 := by omega
      simp [s, h, h1]
    · have h1 : (i + 1) % 6 = 2 := by omega
      simp [s, h, h1]
    · have h1 : (i + 1) % 6 = 3 := by omega
      simp [s, h, h1]
    · have h1 : (i + 1) % 6 = 4 := by omega
      simp [s, h, h1]
    · have h1 : (i + 1) % 6 = 5 := by omega
      simp [s, h, h1]
    · have h1 : (i + 1) % 6 = 0 := by omega
      simp [s, h, h1]
  · intro i
    have hm : i % 6 < 6 := Nat.mod_lt i (by omega)
    interval_cases h : i % 6
    · have h1 : (i + 1) % 6 = 1 := by omega
      have h2 : (i + 2) % 6 = 2 := by omega
      simp only [q, s, h, h1, h2]
      refine ⟨α⁻¹, inv_pos.mpr hα, ?_⟩
      rw [hdir2, h21, h10, reflectDir_smul_right, reflectDir_ortho_left horth ha, smul_smul]
      have hinv : α⁻¹ * (-α) = -1 := by field_simp [hα0]
      rw [hinv]
      module
    · have h1 : (i + 1) % 6 = 2 := by omega
      have h2 : (i + 2) % 6 = 3 := by omega
      simp only [q, s, h, h1, h2]
      refine ⟨β, hβ, ?_⟩
      rw [hdir1, h32, h21, reflectDir_ortho_right horth hb]
      dsimp only [n]
      module
    · have h1 : (i + 1) % 6 = 3 := by omega
      have h2 : (i + 2) % 6 = 4 := by omega
      simp only [q, s, h, h1, h2]
      refine ⟨1, one_pos, ?_⟩
      rw [hdir0, h23, h32, reflectDir_smul_right, reflectDir_perp hn_perp]
      module
    · have h1 : (i + 1) % 6 = 4 := by omega
      have h2 : (i + 2) % 6 = 5 := by omega
      simp only [q, s, h, h1, h2]
      refine ⟨β⁻¹, inv_pos.mpr hβ, ?_⟩
      rw [hdir1, h12, h23, reflectDir_smul_right, reflectDir_ortho_right horth hb, smul_smul]
      have hinv : β⁻¹ * (-β) = -1 := by field_simp [hβ0]
      rw [hinv]
      module
    · have h1 : (i + 1) % 6 = 5 := by omega
      have h2 : (i + 2) % 6 = 0 := by omega
      simp only [q, s, h, h1, h2]
      refine ⟨α, hα, ?_⟩
      rw [hdir2, h01, h12, reflectDir_ortho_left horth ha]
      dsimp only [n]
      module
    · have h1 : (i + 1) % 6 = 0 := by omega
      have h2 : (i + 2) % 6 = 1 := by omega
      simp only [q, s, h, h1, h2]
      refine ⟨1, one_pos, ?_⟩
      rw [hdir0, h10, h01, reflectDir_smul_right, reflectDir_perp hn_perp]
      module

end OMA.P_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H1

open OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2 in
open OMA.P_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H1 in
theorem OMA.solution :
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2.H1 := by
  intro v hv hnonobt
  by_cases hacute : ∀ j : Fin 3, 0 < inner ℝ (v (j + 1) - v j) (v (j + 2) - v j)
  · exact hasPeriodicBilliardPath_acute v hacute
  · obtain ⟨j, hj⟩ := not_forall.mp hacute
    have hzero : inner ℝ (v (j + 1) - v j) (v (j + 2) - v j) = 0 :=
      le_antisymm (le_of_not_gt hj) (hnonobt j)
    let v₁ : Fin 3 → OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path.Plane :=
      fun i => v (i + j)
    have hv₁ : AffineIndependent ℝ v₁ := affineIndependent_cycle hv j
    have hzero₁ : inner ℝ (v₁ 1 - v₁ 0) (v₁ 2 - v₁ 0) = 0 := by
      have h0 : (0 : Fin 3) + j = j := zero_add j
      have h1 : (1 : Fin 3) + j = j + 1 := add_comm 1 j
      have h2 : (2 : Fin 3) + j = j + 2 := add_comm 2 j
      simpa only [v₁, h0, h1, h2] using hzero
    let v₂ : Fin 3 → OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path.Plane :=
      fun i => v₁ i - v₁ 0
    have hv₂ : AffineIndependent ℝ v₂ := affineIndependent_sub_const hv₁ (v₁ 0)
    have hv₂0 : v₂ 0 = 0 := by simp [v₂]
    have hzero₂ : inner ℝ (v₂ 1) (v₂ 2) = 0 := hzero₁
    have hpath₂ := hasPeriodicBilliardPath_right_origin v₂ hv₂ hv₂0 hzero₂
    have hpath₁ := hasPeriodicBilliardPath_of_sub_const (v₁ 0) hpath₂
    exact hasPeriodicBilliardPath_cycle j hpath₁
