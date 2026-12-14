import OMAStatements.S_mo_277671

namespace OMA.P_mo_277671

open OMA.S_mo_277671

/-! ### Core Euclidean Geometry and Cauchy-Schwarz Helpers -/

private lemma sqNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ sqNorm x := by
  unfold sqNorm dot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

private lemma eucDist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ eucDist x y :=
  Real.sqrt_nonneg _

private lemma eucDist_self {d : ℕ} (x : Fin d → ℝ) : eucDist x x = 0 := by
  simp [eucDist, sqNorm, dot]

private lemma eucDist_comm {d : ℕ} (x y : Fin d → ℝ) : eucDist x y = eucDist y x := by
  unfold eucDist sqNorm dot
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma dot_comm {d : ℕ} (x y : Fin d → ℝ) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma dot_add_left {d : ℕ} (x y z : Fin d → ℝ) :
    dot (fun i => x i + y i) z = dot x z + dot y z := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma dot_sub_left {d : ℕ} (x y z : Fin d → ℝ) :
    dot (fun i => x i - y i) z = dot x z - dot y z := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma dot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    dot (fun i => c * x i) y = c * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma dot_neg_left {d : ℕ} (x y : Fin d → ℝ) :
    dot (fun i => -x i) y = -dot x y := by
  have h := dot_smul_left (-1) x y
  simpa using h

private lemma sqNorm_add {d : ℕ} (x y : Fin d → ℝ) :
    sqNorm (fun i => x i + y i) = sqNorm x + 2 * dot x y + sqNorm y := by
  unfold sqNorm dot
  have h1 : ∀ i : Fin d,
      (x i + y i) * (x i + y i) = x i * x i + 2 * (x i * y i) + y i * y i := by
    intro i; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma sqNorm_sub {d : ℕ} (x y : Fin d → ℝ) :
    sqNorm (fun i => x i - y i) = sqNorm x - 2 * dot x y + sqNorm y := by
  unfold sqNorm dot
  have h1 : ∀ i : Fin d,
      (x i - y i) * (x i - y i) = x i * x i - 2 * (x i * y i) + y i * y i := by
    intro i; ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma sqNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    sqNorm (fun i => c * x i) = c ^ 2 * sqNorm x := by
  unfold sqNorm dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sqNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    sqNorm x = 0 ↔ ∀ i : Fin d, x i = 0 := by
  constructor
  · intro h i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ x j * x j :=
      fun j _ => mul_self_nonneg (x j)
    have hi : x i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · intro h
    unfold sqNorm dot
    exact Finset.sum_eq_zero (fun i _ => by simp [h i])

private lemma dot_sq_le {d : ℕ} (x y : Fin d → ℝ) :
    (dot x y) ^ 2 ≤ sqNorm x * sqNorm y := by
  by_cases hy : sqNorm y = 0
  · have hy0 : ∀ i, y i = 0 := (sqNorm_eq_zero_iff y).mp hy
    have hdot : dot x y = 0 := Finset.sum_eq_zero (fun i _ => by simp [hy0 i])
    rw [hdot, hy]
    norm_num
  · have hypos : 0 < sqNorm y := lt_of_le_of_ne (sqNorm_nonneg y) (Ne.symm hy)
    set t : ℝ := -(dot x y) / sqNorm y
    have h0 : 0 ≤ sqNorm (fun i => x i + t * y i) := sqNorm_nonneg _
    have hexp : sqNorm (fun i => x i + t * y i) =
        sqNorm x + 2 * t * dot x y + t ^ 2 * sqNorm y := by
      rw [sqNorm_add, sqNorm_smul]
      have hdm : dot x (fun i => t * y i) = t * dot x y := by
        rw [dot_comm, dot_smul_left, dot_comm]
      rw [hdm]
      ring
    rw [hexp] at h0
    have hmul : 0 ≤ (sqNorm x + 2 * t * dot x y + t ^ 2 * sqNorm y) * sqNorm y :=
      mul_nonneg h0 (le_of_lt hypos)
    have hsimp : (sqNorm x + 2 * t * dot x y + t ^ 2 * sqNorm y) * sqNorm y =
        sqNorm x * sqNorm y - (dot x y) ^ 2 := by
      dsimp only [t]
      field_simp [ne_of_gt hypos]
      ring
    linarith

private lemma dot_le_sqrt_mul {d : ℕ} (x y : Fin d → ℝ) :
    dot x y ≤ Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y) := by
  have h1 : dot x y ≤ Real.sqrt ((dot x y) ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]
    exact le_abs_self _
  have h2 : Real.sqrt ((dot x y) ^ 2) ≤ Real.sqrt (sqNorm x * sqNorm y) :=
    Real.sqrt_le_sqrt (dot_sq_le x y)
  rw [Real.sqrt_mul (sqNorm_nonneg x)] at h2
  exact le_trans h1 h2

private lemma dot_unit_le_eucDist {d : ℕ} (a b p : Fin d → ℝ) (hp : sqNorm p = 1) :
    dot a p - dot b p ≤ eucDist a b := by
  rw [← dot_sub_left]
  have h := dot_le_sqrt_mul (fun i => a i - b i) p
  rw [hp, Real.sqrt_one, mul_one] at h
  exact h

private lemma eucDist_triangle {d : ℕ} (x y z : Fin d → ℝ) :
    eucDist x z ≤ eucDist x y + eucDist y z := by
  have hsum : (fun i => x i - z i) = (fun i => (x i - y i) + (y i - z i)) := by
    funext i; ring
  have hsq : sqNorm (fun i => x i - z i) ≤ (eucDist x y + eucDist y z) ^ 2 := by
    rw [hsum, sqNorm_add]
    have hcs := dot_le_sqrt_mul (fun i => x i - y i) (fun i => y i - z i)
    have hxy : Real.sqrt (sqNorm (fun i => x i - y i)) = eucDist x y := rfl
    have hyz : Real.sqrt (sqNorm (fun i => y i - z i)) = eucDist y z := rfl
    rw [hxy, hyz] at hcs
    have hsq1 : sqNorm (fun i => x i - y i) = (eucDist x y) ^ 2 :=
      (Real.sq_sqrt (sqNorm_nonneg _)).symm
    have hsq2 : sqNorm (fun i => y i - z i) = (eucDist y z) ^ 2 :=
      (Real.sq_sqrt (sqNorm_nonneg _)).symm
    nlinarith
  have hnn : 0 ≤ eucDist x y + eucDist y z := add_nonneg (eucDist_nonneg _ _) (eucDist_nonneg _ _)
  calc eucDist x z = Real.sqrt (sqNorm (fun i => x i - z i)) := rfl
    _ ≤ Real.sqrt ((eucDist x y + eucDist y z) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = eucDist x y + eucDist y z := Real.sqrt_sq hnn

/-! ### Point-to-Tube Distance and Unified Path Lower Bound -/

private lemma ptTubeDist_nonneg {d : ℕ} (x : Fin d → ℝ) (L : Tube d) :
    0 ≤ ptTubeDist x L :=
  Real.sqrt_nonneg _

private lemma ptTubeDist_eq_eucDist_proj {d : ℕ} (x : Fin d → ℝ) (L : Tube d) :
    let proj : ℝ := dot (fun i => x i - L.base i) L.dir
    let q : Fin d → ℝ := fun i => L.base i + proj * L.dir i
    L.Mem q ∧ ptTubeDist x L = eucDist x q := by
  dsimp only
  refine ⟨⟨dot (fun i => x i - L.base i) L.dir, fun i => rfl⟩, ?_⟩
  unfold ptTubeDist eucDist
  dsimp only
  congr 1
  unfold sqNorm dot
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma ptTubeDist_le_eucDist {d : ℕ} (x p : Fin d → ℝ) (L : Tube d) (hp : L.Mem p) :
    ptTubeDist x L ≤ eucDist x p := by
  rcases hp with ⟨t, ht⟩
  unfold ptTubeDist eucDist
  apply Real.sqrt_le_sqrt
  set diff : Fin d → ℝ := fun i => x i - L.base i
  set s : ℝ := dot diff L.dir
  have hxp : (fun i => x i - p i) =
      (fun i => (diff i - s * L.dir i) + (s - t) * L.dir i) := by
    funext i
    rw [ht i]
    dsimp only [diff]
    ring
  rw [hxp, sqNorm_add, sqNorm_smul, L.dir_unit]
  have horth : dot (fun i => diff i - s * L.dir i) (fun i => (s - t) * L.dir i) = 0 := by
    rw [dot_comm, dot_smul_left, dot_comm, dot_sub_left, dot_smul_left]
    change (s - t) * (s - s * sqNorm L.dir) = 0
    rw [L.dir_unit]
    ring
  rw [horth]
  nlinarith [sq_nonneg (s - t)]

private lemma ptTubeDist_eq_zero_of_mem {d : ℕ} {x : Fin d → ℝ} {L : Tube d} (hx : L.Mem x) :
    ptTubeDist x L = 0 := by
  have h1 : ptTubeDist x L ≤ eucDist x x := ptTubeDist_le_eucDist x x L hx
  rw [eucDist_self] at h1
  linarith [ptTubeDist_nonneg x L]

private lemma ptTubeDist_triangle {d : ℕ} (a b : Fin d → ℝ) (L : Tube d) :
    ptTubeDist a L ≤ eucDist a b + ptTubeDist b L := by
  have hq := ptTubeDist_eq_eucDist_proj b L
  set q : Fin d → ℝ := fun i => L.base i + dot (fun j => b j - L.base j) L.dir * L.dir i
  have hmem : L.Mem q := hq.1
  have hdist : ptTubeDist b L = eucDist b q := hq.2
  calc ptTubeDist a L ≤ eucDist a q := ptTubeDist_le_eucDist a q L hmem
    _ ≤ eucDist a b + eucDist b q := eucDist_triangle a b q
    _ = eucDist a b + ptTubeDist b L := by rw [hdist]

private lemma ptTubeDist_origin_sq {d : ℕ} (x u : Fin d → ℝ) (hu : sqNorm u = 1) :
    ptTubeDist x (originTube u hu) = Real.sqrt (sqNorm x - (dot x u) ^ 2) := by
  unfold ptTubeDist originTube
  dsimp only
  congr 1
  simp only [sub_zero]
  rw [sqNorm_sub, sqNorm_smul, hu]
  have hdm : dot x (fun i => dot x u * u i) = (dot x u) ^ 2 := by
    rw [dot_comm, dot_smul_left, dot_comm]
    ring
  rw [hdm]
  ring

private lemma path_cost_ge_or_tube {d m : ℕ} {L : Fin m → Tube d} {a b : Fin d → ℝ}
    (γ : TubePath L a b) :
    eucDist a b ≤ γ.cost ∨
      ∃ r₁ r₂ : Fin m, ptTubeDist a (L r₁) + ptTubeDist b (L r₂) ≤ γ.cost := by
  induction γ with
  | nil x =>
    left
    simp [TubePath.cost, eucDist_self]
  | @cons x y z s p ih =>
    cases s with
    | walk _ _ =>
      rcases ih with hwalk | ⟨r₁, r₂, htube⟩
      · left
        simp only [TubePath.cost, Step.cost]
        linarith [eucDist_triangle x y z]
      · right
        refine ⟨r₁, r₂, ?_⟩
        simp only [TubePath.cost, Step.cost]
        have htri := ptTubeDist_triangle x y (L r₁)
        linarith
    | ride r _ _ ha hb =>
      right
      have hza : ptTubeDist x (L r) = 0 := ptTubeDist_eq_zero_of_mem ha
      rcases ih with hwalk | ⟨r₁, r₂, htube⟩
      · refine ⟨r, r, ?_⟩
        simp only [TubePath.cost, Step.cost, hza, zero_add]
        have hcr : ptTubeDist z (L r) ≤ eucDist z y := ptTubeDist_le_eucDist z y (L r) hb
        rw [eucDist_comm] at hcr
        exact le_trans hcr hwalk
      · refine ⟨r, r₂, ?_⟩
        simp only [TubePath.cost, Step.cost, hza, zero_add]
        have hnn : 0 ≤ ptTubeDist y (L r₁) := ptTubeDist_nonneg y (L r₁)
        linarith

private lemma antipodal_path_cost_ge {d m : ℕ} {L : Fin m → Tube d} {x : Fin d → ℝ}
    {R : ℝ} (hx : onSphere x) (hR1 : R ≤ 1)
    (hpt : ∀ r : Fin m, R ≤ ptTubeDist x (L r))
    (hptNeg : ∀ r : Fin m, R ≤ ptTubeDist (fun i => -x i) (L r))
    (γ : TubePath L x (fun i => -x i)) :
    2 * R ≤ γ.cost := by
  rcases path_cost_ge_or_tube γ with hwalk | ⟨r₁, r₂, htube⟩
  · have h2 : eucDist x (fun i => -x i) = 2 := by
      unfold eucDist
      have hsub : (fun i => x i - -x i) = (fun i => 2 * x i) := by funext i; ring
      rw [hsub, sqNorm_smul, hx]
      have h4 : (2 : ℝ) ^ 2 * 1 = (2 : ℝ) ^ 2 := by ring
      rw [h4, Real.sqrt_sq (by norm_num)]
    linarith
  · linarith [hpt r₁, hptNeg r₂]

/-! ### Part 1: General-$d$ Orthogonal-Direction Impossibility -/

private lemma path_dot_diff_le {d m : ℕ} {L : Fin m → Tube d} {p a b : Fin d → ℝ}
    (hp : sqNorm p = 1) (horth : ∀ r : Fin m, dot (L r).dir p = 0)
    (γ : TubePath L a b) :
    dot a p - dot b p ≤ γ.cost := by
  induction γ with
  | nil x =>
    simp [TubePath.cost]
  | @cons x y z s q ih =>
    cases s with
    | walk _ _ =>
      simp only [TubePath.cost, Step.cost]
      have hstep := dot_unit_le_eucDist x y p hp
      linarith
    | ride r _ _ ha hb =>
      simp only [TubePath.cost, Step.cost, zero_add]
      rcases ha with ⟨t₁, ht₁⟩
      rcases hb with ⟨t₂, ht₂⟩
      have hab : dot x p - dot y p = 0 := by
        rw [← dot_sub_left]
        have hdiff : (fun i => x i - y i) = (fun i => (t₁ - t₂) * (L r).dir i) := by
          funext i
          rw [ht₁ i, ht₂ i]
          ring
        rw [hdiff, dot_smul_left, horth r, mul_zero]
      linarith

private lemma part1_orth_lower_bound (d m : ℕ) (L : Fin m → Tube d) (p : Fin d → ℝ)
    (hp : onSphere p) (horth : ∀ r : Fin m, dot (L r).dir p = 0)
    (γ : TubePath L p (fun i => -p i)) : 2 ≤ γ.cost := by
  have h := path_dot_diff_le hp horth γ
  rw [dot_neg_left] at h
  change sqNorm p - -sqNorm p ≤ γ.cost at h
  rw [hp] at h
  linarith

/-! ### Part 2: Explicit 3D Cross Product and 2-Tube Impossibility -/

private lemma sum_fin3 (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have h : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h]
  simp [add_assoc]

private def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

private lemma dot_cross3_left (u v : Fin 3 → ℝ) : dot u (cross3 u v) = 0 := by
  simp [dot, cross3, sum_fin3]
  ring

private lemma dot_cross3_right (u v : Fin 3 → ℝ) : dot v (cross3 u v) = 0 := by
  simp [dot, cross3, sum_fin3]
  ring

private lemma sqNorm_cross3 (u v : Fin 3 → ℝ) :
    sqNorm (cross3 u v) = sqNorm u * sqNorm v - (dot u v) ^ 2 := by
  simp [sqNorm, dot, cross3, sum_fin3]
  ring

private lemma exists_unit_orth_one (u : Fin 3 → ℝ) :
    ∃ p : Fin 3 → ℝ, onSphere p ∧ dot u p = 0 := by
  by_cases h01 : (u 0) ^ 2 + (u 1) ^ 2 = 0
  · have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    refine ⟨stdBasis 0, ?_, ?_⟩
    · simp [onSphere, sqNorm, dot, stdBasis]
    · simp [dot, stdBasis, hu0]
  · have hpos : 0 < (u 0) ^ 2 + (u 1) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h01)
    set s : ℝ := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2)
    have hspos : 0 < s := Real.sqrt_pos.mpr hpos
    have hssq : s ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    let p : Fin 3 → ℝ := fun i =>
      match i with
      | ⟨0, _⟩ => -(u 1) / s
      | ⟨1, _⟩ => (u 0) / s
      | ⟨2, _⟩ => 0
    refine ⟨p, ?_, ?_⟩
    · simp only [onSphere, sqNorm, dot, sum_fin3, p]
      have hne : s ≠ 0 := ne_of_gt hspos
      field_simp [hne]
      linarith
    · simp only [dot, sum_fin3, p]
      ring

private lemma exists_unit_orth_two (u₀ u₁ : Fin 3 → ℝ)
    (hu₀ : sqNorm u₀ = 1) (hu₁ : sqNorm u₁ = 1) :
    ∃ p : Fin 3 → ℝ, onSphere p ∧ dot u₀ p = 0 ∧ dot u₁ p = 0 := by
  by_cases hc : sqNorm (cross3 u₀ u₁) = 0
  · rcases exists_unit_orth_one u₀ with ⟨p, hp, hp0⟩
    refine ⟨p, hp, hp0, ?_⟩
    have hlag : (dot u₀ u₁) ^ 2 = 1 := by
      have h := sqNorm_cross3 u₀ u₁
      rw [hc, hu₀, hu₁] at h
      linarith
    have hcol : sqNorm (fun i => u₁ i - dot u₀ u₁ * u₀ i) = 0 := by
      rw [sqNorm_sub, sqNorm_smul, hu₀, hu₁]
      have hdm : dot u₁ (fun i => dot u₀ u₁ * u₀ i) = (dot u₀ u₁) ^ 2 := by
        rw [dot_comm, dot_smul_left]
        ring
      rw [hdm]
      linarith
    have hu1eq : ∀ i : Fin 3, u₁ i = dot u₀ u₁ * u₀ i := by
      intro i
      have hi := (sqNorm_eq_zero_iff _).mp hcol i
      linarith
    have hdot1 : dot u₁ p = dot u₀ u₁ * dot u₀ p := by
      have hfun : u₁ = fun i => dot u₀ u₁ * u₀ i := funext hu1eq
      conv_lhs => rw [hfun]
      exact dot_smul_left _ _ _
    rw [hdot1, hp0, mul_zero]
  · have hpos : 0 < sqNorm (cross3 u₀ u₁) :=
      lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hc)
    set s : ℝ := Real.sqrt (sqNorm (cross3 u₀ u₁))
    have hspos : 0 < s := Real.sqrt_pos.mpr hpos
    have hssq : s ^ 2 = sqNorm (cross3 u₀ u₁) := Real.sq_sqrt (le_of_lt hpos)
    let p : Fin 3 → ℝ := fun i => (1 / s) * cross3 u₀ u₁ i
    refine ⟨p, ?_, ?_, ?_⟩
    · simp only [onSphere, p, sqNorm_smul]
      have hne : s ≠ 0 := ne_of_gt hspos
      rw [← hssq]
      field_simp [hne]
    · simp only [p]
      rw [dot_comm, dot_smul_left, dot_comm, dot_cross3_left, mul_zero]
    · simp only [p]
      rw [dot_comm, dot_smul_left, dot_comm, dot_cross3_right, mul_zero]

private lemma part2_two_tubes_3d (L : Fin 2 → Tube 3) :
    ∃ p : Fin 3 → ℝ, onSphere p ∧
      ∀ γ : TubePath L p (fun i => -p i), 2 ≤ γ.cost := by
  rcases exists_unit_orth_two (L 0).dir (L 1).dir (L 0).dir_unit (L 1).dir_unit with
    ⟨p, hp, h0, h1⟩
  refine ⟨p, hp, fun γ => part1_orth_lower_bound 3 2 L p hp ?_ γ⟩
  intro r
  match r with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

/-! ### Part 3 & Part 4: Coordinate Axes Upper Bound and Exact Attainment -/

private lemma exists_large_coord {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℝ) (hx : onSphere x) :
    ∃ k : Fin d, 1 / (d : ℝ) ≤ (x k) ^ 2 := by
  by_contra h
  push Not at h
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  have hsum : ∑ i : Fin d, (x i) ^ 2 < ∑ _i : Fin d, (1 / (d : ℝ)) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, lt_of_lt_of_le (by norm_num) hd⟩, Finset.mem_univ _⟩
    · intro i _; exact h i
  have hsq : ∑ i : Fin d, (x i) ^ 2 = 1 := by
    have h1 : ∑ i : Fin d, (x i) ^ 2 = sqNorm x := by
      unfold sqNorm dot
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [h1, hx]
  have hrhs : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    field_simp [ne_of_gt hdpos]
  linarith

private lemma dot_stdBasis {d : ℕ} (x : Fin d → ℝ) (k : Fin d) :
    dot x (stdBasis k) = x k := by
  unfold dot stdBasis
  simp

private lemma ptTubeDist_coordAxis {d : ℕ} (x : Fin d → ℝ) (hx : onSphere x) (k : Fin d) :
    ptTubeDist x (coordAxes d k) = Real.sqrt (1 - (x k) ^ 2) := by
  have h := ptTubeDist_origin_sq x (stdBasis k) (coordAxes d k).dir_unit
  change ptTubeDist x (coordAxes d k) = Real.sqrt (sqNorm x - (dot x (stdBasis k)) ^ 2) at h
  rw [h, hx, dot_stdBasis]

private lemma part3_coord_axes_upper (d : ℕ) (hd : 2 ≤ d) :
    2 * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) < 2 ∧
    ∀ x y : Fin d → ℝ, onSphere x → onSphere y →
      ∃ γ : TubePath (coordAxes d) x y,
        γ.cost ≤ 2 * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlt1 : ((d : ℝ) - 1) / (d : ℝ) < 1 := by
    rw [div_lt_one hdpos]
    linarith
  have hsqrt_lt : Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) < 1 := by
    calc Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (div_nonneg (by linarith) (le_of_lt hdpos)) hlt1
      _ = 1 := Real.sqrt_one
  refine ⟨by linarith, fun x y hx hy => ?_⟩
  rcases exists_large_coord hd x hx with ⟨kx, hkx⟩
  rcases exists_large_coord hd y hy with ⟨ky, hky⟩
  let px : Fin d → ℝ := fun i => x kx * stdBasis kx i
  let py : Fin d → ℝ := fun i => y ky * stdBasis ky i
  let z0 : Fin d → ℝ := fun _ => 0
  have hpx_mem : (coordAxes d kx).Mem px := ⟨x kx, fun i => by simp [coordAxes, px]⟩
  have hpy_mem : (coordAxes d ky).Mem py := ⟨y ky, fun i => by simp [coordAxes, py]⟩
  have hz0_kx : (coordAxes d kx).Mem z0 := ⟨0, fun i => by simp [coordAxes, z0]⟩
  have hz0_ky : (coordAxes d ky).Mem z0 := ⟨0, fun i => by simp [coordAxes, z0]⟩
  let γ : TubePath (coordAxes d) x y :=
    TubePath.cons (Step.walk x px)
      (TubePath.cons (Step.ride kx px z0 hpx_mem hz0_kx)
        (TubePath.cons (Step.ride ky z0 py hz0_ky hpy_mem)
          (TubePath.cons (Step.walk py y) (TubePath.nil y))))
  refine ⟨γ, ?_⟩
  have hcost : γ.cost = eucDist x px + eucDist py y := by
    simp [γ, TubePath.cost, Step.cost]
  have hpx_eq : eucDist x px = ptTubeDist x (coordAxes d kx) := by
    have hq := (ptTubeDist_eq_eucDist_proj x (coordAxes d kx)).2
    have hproj : (fun i => (coordAxes d kx).base i +
        dot (fun j => x j - (coordAxes d kx).base j) (coordAxes d kx).dir *
          (coordAxes d kx).dir i) = px := by
      funext i
      simp only [coordAxes, sub_zero, zero_add, dot_stdBasis, px]
    rw [hq, hproj]
  have hpy_eq : eucDist py y = ptTubeDist y (coordAxes d ky) := by
    rw [eucDist_comm]
    have hq := (ptTubeDist_eq_eucDist_proj y (coordAxes d ky)).2
    have hproj : (fun i => (coordAxes d ky).base i +
        dot (fun j => y j - (coordAxes d ky).base j) (coordAxes d ky).dir *
          (coordAxes d ky).dir i) = py := by
      funext i
      simp only [coordAxes, sub_zero, zero_add, dot_stdBasis, py]
    rw [hq, hproj]
  have hfrac : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by
    field_simp [ne_of_gt hdpos]
  have hdx : ptTubeDist x (coordAxes d kx) ≤ Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) := by
    rw [ptTubeDist_coordAxis x hx kx, ← hfrac]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdy : ptTubeDist y (coordAxes d ky) ≤ Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) := by
    rw [ptTubeDist_coordAxis y hy ky, ← hfrac]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma part4_coord_axes_attainment (d : ℕ) (hd : 2 ≤ d) :
    let c : Fin d → ℝ := fun _ => 1 / Real.sqrt (d : ℝ)
    onSphere c ∧
    (∀ k : Fin d, ptTubeDist c (coordAxes d k) = Real.sqrt (((d : ℝ) - 1) / (d : ℝ))) ∧
    (∀ γ : TubePath (coordAxes d) c (fun i => -c i),
      2 * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ γ.cost) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  have hsqd : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hdpos)
  have hne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdpos)
  let c : Fin d → ℝ := fun _ => 1 / Real.sqrt (d : ℝ)
  have hc : onSphere c := by
    unfold onSphere sqNorm dot
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hne]
    linarith
  have hcNeg : onSphere (fun i => -c i) := by
    unfold onSphere sqNorm dot
    have h1 : ∀ i : Fin d, (-c i) * (-c i) = c i * c i := fun i => by ring
    simp_rw [h1]
    exact hc
  have hfrac : 1 - (1 / Real.sqrt (d : ℝ)) ^ 2 = ((d : ℝ) - 1) / (d : ℝ) := by
    field_simp [hne, ne_of_gt hdpos]
    nlinarith
  have hpt : ∀ k : Fin d, ptTubeDist c (coordAxes d k) = Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) := by
    intro k
    rw [ptTubeDist_coordAxis c hc k]
    simp only [c, hfrac]
  have hptNeg : ∀ k : Fin d,
      ptTubeDist (fun i => -c i) (coordAxes d k) = Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) := by
    intro k
    rw [ptTubeDist_coordAxis (fun i => -c i) hcNeg k]
    have hsqneg : (-c k) ^ 2 = (1 / Real.sqrt (d : ℝ)) ^ 2 := by simp only [c]; ring
    rw [hsqneg, hfrac]
  have hR1 : Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ 1 := by
    calc Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ Real.sqrt 1 := by
          apply Real.sqrt_le_sqrt
          rw [div_le_one hdpos]
          linarith
      _ = 1 := Real.sqrt_one
  refine ⟨hc, hpt, fun γ => antipodal_path_cost_ge hc hR1 (fun r => le_of_eq (hpt r).symm)
    (fun r => le_of_eq (hptNeg r).symm) γ⟩

/-! ### Part 5: Pairwise Disjoint $\varepsilon$-Perturbed Axes in $\mathbb{R}^3$ -/

private def skewAxes (δ : ℝ) : Fin 3 → Tube 3
  | ⟨0, _⟩ => { base := fun i => if i = 1 then δ else 0
                dir := stdBasis 0
                dir_unit := (coordAxes 3 0).dir_unit }
  | ⟨1, _⟩ => { base := fun i => if i = 2 then δ else 0
                dir := stdBasis 1
                dir_unit := (coordAxes 3 1).dir_unit }
  | ⟨2, _⟩ => { base := fun i => if i = 0 then δ else 0
                dir := stdBasis 2
                dir_unit := (coordAxes 3 2).dir_unit }

private lemma skewAxes_disjoint {δ : ℝ} (hδ : 0 < δ) (i j : Fin 3) (hij : i ≠ j)
    (p : Fin 3 → ℝ) : ¬ ((skewAxes δ i).Mem p ∧ (skewAxes δ j).Mem p) := by
  rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact hij rfl
  | ⟨0, _⟩, ⟨1, _⟩ =>
    have h1 := ht₁ 2; have h2 := ht₂ 2
    simp [skewAxes, stdBasis] at h1 h2; linarith
  | ⟨0, _⟩, ⟨2, _⟩ =>
    have h1 := ht₁ 1; have h2 := ht₂ 1
    simp [skewAxes, stdBasis] at h1 h2; linarith
  | ⟨1, _⟩, ⟨0, _⟩ =>
    have h1 := ht₁ 2; have h2 := ht₂ 2
    simp [skewAxes, stdBasis] at h1 h2; linarith
  | ⟨1, _⟩, ⟨1, _⟩ => exact hij rfl
  | ⟨1, _⟩, ⟨2, _⟩ =>
    have h1 := ht₁ 0; have h2 := ht₂ 0
    simp [skewAxes, stdBasis] at h1 h2; linarith
  | ⟨2, _⟩, ⟨0, _⟩ =>
    have h1 := ht₁ 1; have h2 := ht₂ 1
    simp [skewAxes, stdBasis] at h1 h2; linarith
  | ⟨2, _⟩, ⟨1, _⟩ =>
    have h1 := ht₁ 0; have h2 := ht₂ 0
    simp [skewAxes, stdBasis] at h1 h2; linarith
  | ⟨2, _⟩, ⟨2, _⟩ => exact hij rfl

private lemma fin3_eq (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨n, hn⟩
  match n with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; rfl

private lemma skewAxes_hits_sphere {δ : ℝ} (hδ : δ ≤ 1 / 2) (hδpos : 0 < δ) (i : Fin 3) :
    ∃ q : Fin 3 → ℝ, onSphere q ∧ (skewAxes δ i).Mem q := by
  have h1 : 0 ≤ 1 - δ ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - δ ^ 2)
  have hssq : s ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt h1
  rcases fin3_eq i with rfl | rfl | rfl
  · refine ⟨fun k => (skewAxes δ 0).base k + s * (skewAxes δ 0).dir k, ?_, ⟨s, fun _ => rfl⟩⟩
    simp [onSphere, sqNorm, dot, sum_fin3, skewAxes, stdBasis]; nlinarith
  · refine ⟨fun k => (skewAxes δ 1).base k + s * (skewAxes δ 1).dir k, ?_, ⟨s, fun _ => rfl⟩⟩
    simp [onSphere, sqNorm, dot, sum_fin3, skewAxes, stdBasis]; nlinarith
  · refine ⟨fun k => (skewAxes δ 2).base k + s * (skewAxes δ 2).dir k, ?_, ⟨s, fun _ => rfl⟩⟩
    simp [onSphere, sqNorm, dot, sum_fin3, skewAxes, stdBasis]; nlinarith

private lemma skewAxes_base_norm {δ : ℝ} (hδ : 0 ≤ δ) (i : Fin 3) :
    Real.sqrt (sqNorm (skewAxes δ i).base) = δ := by
  rcases fin3_eq i with rfl | rfl | rfl <;>
    (simp [sqNorm, dot, skewAxes]; rw [← sq, Real.sqrt_sq hδ])

private lemma skewAxes_transfer {δ : ℝ} (hδ : 0 ≤ δ) (i j : Fin 3) :
    ∃ a b : Fin 3 → ℝ, (skewAxes δ i).Mem a ∧ (skewAxes δ j).Mem b ∧ eucDist a b ≤ δ := by
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
  · refine ⟨(skewAxes δ 0).base, (skewAxes δ 0).base, ⟨0, by simp⟩, ⟨0, by simp⟩, ?_⟩
    rw [eucDist_self]; exact hδ
  · refine ⟨fun k => (skewAxes δ 0).base k + 0 * (skewAxes δ 0).dir k,
            fun k => (skewAxes δ 1).base k + δ * (skewAxes δ 1).dir k,
            ⟨0, fun _ => rfl⟩, ⟨δ, fun _ => rfl⟩, ?_⟩
    simp [eucDist, sqNorm, dot, skewAxes, stdBasis]; rw [← sq, Real.sqrt_sq hδ]
  · refine ⟨fun k => (skewAxes δ 0).base k + δ * (skewAxes δ 0).dir k,
            fun k => (skewAxes δ 2).base k + 0 * (skewAxes δ 2).dir k,
            ⟨δ, fun _ => rfl⟩, ⟨0, fun _ => rfl⟩, ?_⟩
    simp [eucDist, sqNorm, dot, skewAxes, stdBasis]; rw [← sq, Real.sqrt_sq hδ]
  · refine ⟨fun k => (skewAxes δ 1).base k + δ * (skewAxes δ 1).dir k,
            fun k => (skewAxes δ 0).base k + 0 * (skewAxes δ 0).dir k,
            ⟨δ, fun _ => rfl⟩, ⟨0, fun _ => rfl⟩, ?_⟩
    simp [eucDist, sqNorm, dot, skewAxes, stdBasis]; rw [← sq, Real.sqrt_sq hδ]
  · refine ⟨(skewAxes δ 1).base, (skewAxes δ 1).base, ⟨0, by simp⟩, ⟨0, by simp⟩, ?_⟩
    rw [eucDist_self]; exact hδ
  · refine ⟨fun k => (skewAxes δ 1).base k + 0 * (skewAxes δ 1).dir k,
            fun k => (skewAxes δ 2).base k + δ * (skewAxes δ 2).dir k,
            ⟨0, fun _ => rfl⟩, ⟨δ, fun _ => rfl⟩, ?_⟩
    simp [eucDist, sqNorm, dot, skewAxes, stdBasis]; rw [← sq, Real.sqrt_sq hδ]
  · refine ⟨fun k => (skewAxes δ 2).base k + 0 * (skewAxes δ 2).dir k,
            fun k => (skewAxes δ 0).base k + δ * (skewAxes δ 0).dir k,
            ⟨0, fun _ => rfl⟩, ⟨δ, fun _ => rfl⟩, ?_⟩
    simp [eucDist, sqNorm, dot, skewAxes, stdBasis]; rw [← sq, Real.sqrt_sq hδ]
  · refine ⟨fun k => (skewAxes δ 2).base k + δ * (skewAxes δ 2).dir k,
            fun k => (skewAxes δ 1).base k + 0 * (skewAxes δ 1).dir k,
            ⟨δ, fun _ => rfl⟩, ⟨0, fun _ => rfl⟩, ?_⟩
    simp [eucDist, sqNorm, dot, skewAxes, stdBasis]; rw [← sq, Real.sqrt_sq hδ]
  · refine ⟨(skewAxes δ 2).base, (skewAxes δ 2).base, ⟨0, by simp⟩, ⟨0, by simp⟩, ?_⟩
    rw [eucDist_self]; exact hδ

private lemma skewAxes_point_dist {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin 3 → ℝ) (hx : onSphere x) :
    ∃ i : Fin 3, ∃ px : Fin 3 → ℝ,
      (skewAxes δ i).Mem px ∧ eucDist x px ≤ Real.sqrt (2 / 3 : ℝ) + δ := by
  rcases exists_large_coord (d := 3) (by norm_num) x hx with ⟨i, hi⟩
  let px0 : Fin 3 → ℝ := fun k => x i * stdBasis i k
  let px : Fin 3 → ℝ := fun k => (skewAxes δ i).base k + x i * (skewAxes δ i).dir k
  have hmem : (skewAxes δ i).Mem px := ⟨x i, fun _ => rfl⟩
  have hdir : (skewAxes δ i).dir = stdBasis i := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  have hdist1 : eucDist x px0 ≤ Real.sqrt (2 / 3 : ℝ) := by
    have hq := (ptTubeDist_eq_eucDist_proj x (coordAxes 3 i)).2
    have hproj : (fun k => (coordAxes 3 i).base k +
        dot (fun j => x j - (coordAxes 3 i).base j) (coordAxes 3 i).dir *
          (coordAxes 3 i).dir k) = px0 := by
      funext k
      simp only [coordAxes, sub_zero, zero_add, dot_stdBasis, px0]
    rw [hproj] at hq
    rw [← hq, ptTubeDist_coordAxis x hx i]
    apply Real.sqrt_le_sqrt
    norm_num at hi ⊢
    linarith
  have hdist2 : eucDist px0 px = δ := by
    have hsub : (fun k => px0 k - px k) = (fun k => -((skewAxes δ i).base k)) := by
      funext k
      simp only [px0, px, hdir]
      ring
    unfold eucDist
    rw [hsub]
    have hsq : sqNorm (fun k => -((skewAxes δ i).base k)) = sqNorm (skewAxes δ i).base := by
      unfold sqNorm dot
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hsq, skewAxes_base_norm hδ i]
  refine ⟨i, px, hmem, ?_⟩
  calc eucDist x px ≤ eucDist x px0 + eucDist px0 px := eucDist_triangle x px0 px
    _ ≤ Real.sqrt (2 / 3 : ℝ) + δ := by linarith

private lemma part5_disjoint_perturbed_3d (ε : ℝ) (hε : 0 < ε) :
    ∃ L : Fin 3 → Tube 3,
      (∀ i j : Fin 3, i ≠ j → ∀ p : Fin 3 → ℝ, ¬ ((L i).Mem p ∧ (L j).Mem p)) ∧
      (∀ i : Fin 3, ∃ q : Fin 3 → ℝ, onSphere q ∧ (L i).Mem q) ∧
      (∀ x y : Fin 3 → ℝ, onSphere x → onSphere y →
        ∃ γ : TubePath L x y, γ.cost ≤ 2 * Real.sqrt (2 / 3 : ℝ) + ε) := by
  set δ : ℝ := min (ε / 3) (1 / 2)
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδnn : 0 ≤ δ := le_of_lt hδpos
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  have h3δ : 3 * δ ≤ ε := by linarith [min_le_left (ε / 3) (1 / 2)]
  refine ⟨skewAxes δ, skewAxes_disjoint hδpos, skewAxes_hits_sphere hδhalf hδpos, ?_⟩
  intro x y hx hy
  rcases skewAxes_point_dist hδnn x hx with ⟨ix, px, hpx, hdx⟩
  rcases skewAxes_point_dist hδnn y hy with ⟨iy, py, hpy, hdy⟩
  rcases skewAxes_transfer hδnn ix iy with ⟨a, b, ha, hb, hab⟩
  let γ : TubePath (skewAxes δ) x y :=
    TubePath.cons (Step.walk x px)
      (TubePath.cons (Step.ride ix px a hpx ha)
        (TubePath.cons (Step.walk a b)
          (TubePath.cons (Step.ride iy b py hb hpy)
            (TubePath.cons (Step.walk py y) (TubePath.nil y)))))
  refine ⟨γ, ?_⟩
  have hcost : γ.cost = eucDist x px + eucDist a b + eucDist py y := by
    simp only [γ, TubePath.cost, Step.cost]
    ring
  rw [eucDist_comm py y] at hcost
  linarith

/-! ### Part 7: General-$d$ Dual-Basis Rademacher Optimality -/

private def bSign (b : Bool) : ℝ := if b then 1 else -1

private lemma bSign_mul_self (b : Bool) : bSign b * bSign b = 1 := by
  cases b <;> norm_num [bSign]

private lemma bSign_not (b : Bool) : bSign (!b) = -bSign b := by
  cases b <;> norm_num [bSign]

private lemma sum_sign_prod_ne {d : ℕ} {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂) :
    ∑ σ : Fin d → Bool, bSign (σ j₁) * bSign (σ j₂) = 0 := by
  let flip : (Fin d → Bool) → (Fin d → Bool) := fun σ k => if k = j₁ then !(σ k) else σ k
  have hinv : ∀ σ, flip (flip σ) = σ := by
    intro σ; funext k; by_cases hk : k = j₁ <;> simp [flip, hk]
  have hbij : Function.Bijective flip :=
    Function.bijective_iff_has_inverse.mpr ⟨flip, hinv, hinv⟩
  have hsum : ∑ σ : Fin d → Bool, bSign (σ j₁) * bSign (σ j₂) =
      ∑ σ : Fin d → Bool, bSign (flip σ j₁) * bSign (flip σ j₂) :=
    (Fintype.sum_bijective flip hbij _ _ (fun _ => rfl)).symm
  have hneg : ∀ σ : Fin d → Bool,
      bSign (flip σ j₁) * bSign (flip σ j₂) = -(bSign (σ j₁) * bSign (σ j₂)) := by
    intro σ
    simp only [flip, ↓reduceIte, Ne.symm hne, bSign_not]
    ring
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  linarith

private lemma sum_sign_prod_eq {d : ℕ} (j : Fin d) :
    ∑ σ : Fin d → Bool, bSign (σ j) * bSign (σ j) = (2 : ℝ) ^ d := by
  simp_rw [bSign_mul_self]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]

private lemma rademacher_sqNorm_sum {d : ℕ} (v : Fin d → Fin d → ℝ) :
    ∑ σ : Fin d → Bool, sqNorm (fun k => ∑ j : Fin d, bSign (σ j) * v j k) =
      (2 : ℝ) ^ d * ∑ j : Fin d, sqNorm (v j) := by
  have hexp : ∀ σ : Fin d → Bool,
      sqNorm (fun k => ∑ j : Fin d, bSign (σ j) * v j k) =
        ∑ j₁ : Fin d, ∑ j₂ : Fin d, (bSign (σ j₁) * bSign (σ j₂)) * dot (v j₁) (v j₂) := by
    intro σ
    unfold sqNorm dot
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j₂ _
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hstep : ∀ j₁ : Fin d,
      ∑ σ : Fin d → Bool, ∑ j₂ : Fin d, (bSign (σ j₁) * bSign (σ j₂)) * dot (v j₁) (v j₂) =
        (2 : ℝ) ^ d * sqNorm (v j₁) := by
    intro j₁
    rw [Finset.sum_comm]
    have hinner : ∀ j₂ : Fin d,
        ∑ σ : Fin d → Bool, (bSign (σ j₁) * bSign (σ j₂)) * dot (v j₁) (v j₂) =
          if j₂ = j₁ then (2 : ℝ) ^ d * sqNorm (v j₁) else 0 := by
      intro j₂
      rw [← Finset.sum_mul]
      by_cases h : j₂ = j₁
      · subst h
        simp only [↓reduceIte, sum_sign_prod_eq, sqNorm]
      · simp only [h, ↓reduceIte, sum_sign_prod_ne (Ne.symm h), zero_mul]
    simp_rw [hinner]
    simp
  simp_rw [hstep, ← Finset.mul_sum]

private lemma part7_dual_basis_opt (d : ℕ) (hd : 2 ≤ d)
    (u v : Fin d → Fin d → ℝ) (hu : ∀ i : Fin d, sqNorm (u i) = 1)
    (hdual : ∀ i j : Fin d, dot (v j) (u i) = if i = j then 1 else 0) :
    ∃ x : Fin d → ℝ, onSphere x ∧
      ∀ γ : TubePath (fun i => originTube (u i) (hu i)) x (fun k => -x k),
        2 * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ γ.cost := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  have hv_ge : ∀ j : Fin d, 1 ≤ sqNorm (v j) := by
    intro j
    have hcs := dot_sq_le (v j) (u j)
    simp only [hdual j j, ↓reduceIte, hu j] at hcs
    linarith
  have hsum_v : (d : ℝ) ≤ ∑ j : Fin d, sqNorm (v j) := by
    calc (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ j : Fin d, sqNorm (v j) := Finset.sum_le_sum (fun j _ => hv_ge j)
  let w : (Fin d → Bool) → (Fin d → ℝ) := fun σ k => ∑ j : Fin d, bSign (σ j) * v j k
  have havg : (2 : ℝ) ^ d * (d : ℝ) ≤ ∑ σ : Fin d → Bool, sqNorm (w σ) := by
    rw [rademacher_sqNorm_sum]
    exact mul_le_mul_of_nonneg_left hsum_v (by positivity)
  have hex_σ : ∃ σ : Fin d → Bool, (d : ℝ) ≤ sqNorm (w σ) := by
    by_contra h
    push Not at h
    have hlt : ∑ σ : Fin d → Bool, sqNorm (w σ) < ∑ _σ : Fin d → Bool, (d : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨fun _ => true, Finset.mem_univ _⟩
      · intro σ _; exact h σ
    have hrhs : ∑ _σ : Fin d → Bool, (d : ℝ) = (2 : ℝ) ^ d * (d : ℝ) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    linarith
  rcases hex_σ with ⟨σ, hσ⟩
  have hwpos : 0 < sqNorm (w σ) := lt_of_lt_of_le hdpos hσ
  set s : ℝ := Real.sqrt (sqNorm (w σ))
  have hspos : 0 < s := Real.sqrt_pos.mpr hwpos
  have hssq : s ^ 2 = sqNorm (w σ) := Real.sq_sqrt (le_of_lt hwpos)
  let x : Fin d → ℝ := fun k => (1 / s) * w σ k
  have hx : onSphere x := by
    simp only [onSphere, x, sqNorm_smul]
    rw [← hssq]
    field_simp [ne_of_gt hspos]
  have hxNeg : onSphere (fun k => -x k) := by
    unfold onSphere sqNorm dot
    have h1 : ∀ k : Fin d, (-x k) * (-x k) = x k * x k := fun k => by ring
    simp_rw [h1]
    exact hx
  have hdot_w : ∀ i : Fin d, dot (w σ) (u i) = bSign (σ i) := by
    intro i
    unfold dot
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin d,
        ∑ k : Fin d, bSign (σ j) * v j k * u i k = bSign (σ j) * dot (v j) (u i) := by
      intro j
      unfold dot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _; ring
    simp_rw [hterm, hdual i]
    simp
  have hdot_x_sq : ∀ i : Fin d, (dot x (u i)) ^ 2 ≤ 1 / (d : ℝ) := by
    intro i
    have hdx : dot x (u i) = (1 / s) * bSign (σ i) := by
      simp only [x, dot_smul_left, hdot_w i]
    rw [hdx]
    have hsq1 : ((1 / s) * bSign (σ i)) ^ 2 = 1 / sqNorm (w σ) := by
      have hbs : (bSign (σ i)) ^ 2 = 1 := by
        rw [sq, bSign_mul_self]
      rw [mul_pow, hbs, mul_one, div_pow, one_pow, hssq]
    rw [hsq1]
    exact one_div_le_one_div_of_le hdpos hσ
  have hfrac : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by
    field_simp [ne_of_gt hdpos]
  have hpt : ∀ i : Fin d,
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ ptTubeDist x (originTube (u i) (hu i)) := by
    intro i
    rw [ptTubeDist_origin_sq x (u i) (hu i), hx, ← hfrac]
    exact Real.sqrt_le_sqrt (by linarith [hdot_x_sq i])
  have hptNeg : ∀ i : Fin d,
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤
        ptTubeDist (fun k => -x k) (originTube (u i) (hu i)) := by
    intro i
    rw [ptTubeDist_origin_sq (fun k => -x k) (u i) (hu i), hxNeg, dot_neg_left, neg_sq, ← hfrac]
    exact Real.sqrt_le_sqrt (by linarith [hdot_x_sq i])
  have hR1 : Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ 1 := by
    calc Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ Real.sqrt 1 := by
          apply Real.sqrt_le_sqrt
          rw [div_le_one hdpos]
          linarith
      _ = 1 := Real.sqrt_one
  exact ⟨x, hx, fun γ => antipodal_path_cost_ge hx hR1 hpt hptNeg γ⟩

/-! ### Part 6: Unconditional $\mathbb{R}^3$ Optimality Among Lines Through the Origin -/

private lemma part6_origin_3d_opt (u : Fin 3 → Fin 3 → ℝ) (hu : ∀ i : Fin 3, sqNorm (u i) = 1) :
    ∃ x : Fin 3 → ℝ, onSphere x ∧
      ∀ γ : TubePath (fun i => originTube (u i) (hu i)) x (fun k => -x k),
        2 * Real.sqrt (2 / 3 : ℝ) ≤ γ.cost := by
  have h23 : 2 * Real.sqrt (2 / 3 : ℝ) ≤ 2 := by
    have h1 : Real.sqrt (2 / 3 : ℝ) ≤ 1 := by
      calc Real.sqrt (2 / 3 : ℝ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
        _ = 1 := Real.sqrt_one
    linarith
  set Δ : ℝ := dot (u 0) (cross3 (u 1) (u 2))
  by_cases hΔ : Δ = 0
  · by_cases hc : sqNorm (cross3 (u 1) (u 2)) = 0
    · rcases exists_unit_orth_two (u 0) (u 1) (hu 0) (hu 1) with ⟨p, hp, h0, h1⟩
      have hlag : (dot (u 1) (u 2)) ^ 2 = 1 := by
        have h := sqNorm_cross3 (u 1) (u 2)
        rw [hc, hu 1, hu 2] at h
        linarith
      have hcol : sqNorm (fun k => u 2 k - dot (u 1) (u 2) * u 1 k) = 0 := by
        rw [sqNorm_sub, sqNorm_smul, hu 1, hu 2]
        have hdm : dot (u 2) (fun k => dot (u 1) (u 2) * u 1 k) = (dot (u 1) (u 2)) ^ 2 := by
          rw [dot_comm, dot_smul_left]
          ring
        rw [hdm]
        linarith
      have hu2eq : u 2 = fun k => dot (u 1) (u 2) * u 1 k := by
        funext k
        have hk := (sqNorm_eq_zero_iff _).mp hcol k
        linarith
      have h2 : dot (u 2) p = 0 := by
        rw [hu2eq, dot_smul_left, h1, mul_zero]
      refine ⟨p, hp, fun γ => ?_⟩
      have hge2 := part1_orth_lower_bound 3 3 (fun i => originTube (u i) (hu i)) p hp (fun r => by
        match r with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1
        | ⟨2, _⟩ => exact h2) γ
      linarith
    · have hpos : 0 < sqNorm (cross3 (u 1) (u 2)) :=
        lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hc)
      set s : ℝ := Real.sqrt (sqNorm (cross3 (u 1) (u 2)))
      have hspos : 0 < s := Real.sqrt_pos.mpr hpos
      have hssq : s ^ 2 = sqNorm (cross3 (u 1) (u 2)) := Real.sq_sqrt (le_of_lt hpos)
      let p : Fin 3 → ℝ := fun k => (1 / s) * cross3 (u 1) (u 2) k
      have hp : onSphere p := by
        simp only [onSphere, p, sqNorm_smul]
        rw [← hssq]
        field_simp [ne_of_gt hspos]
      have h0 : dot (u 0) p = 0 := by
        simp only [p]
        rw [dot_comm, dot_smul_left, dot_comm]
        change (1 / s) * Δ = 0
        rw [hΔ, mul_zero]
      have h1 : dot (u 1) p = 0 := by
        simp only [p]
        rw [dot_comm, dot_smul_left, dot_comm, dot_cross3_left, mul_zero]
      have h2 : dot (u 2) p = 0 := by
        simp only [p]
        rw [dot_comm, dot_smul_left, dot_comm, dot_cross3_right, mul_zero]
      refine ⟨p, hp, fun γ => ?_⟩
      have hge2 := part1_orth_lower_bound 3 3 (fun i => originTube (u i) (hu i)) p hp (fun r => by
        match r with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1
        | ⟨2, _⟩ => exact h2) γ
      linarith
  · let v : Fin 3 → Fin 3 → ℝ := fun j k =>
      match j with
      | ⟨0, _⟩ => (1 / Δ) * cross3 (u 1) (u 2) k
      | ⟨1, _⟩ => (1 / Δ) * cross3 (u 2) (u 0) k
      | ⟨2, _⟩ => (1 / Δ) * cross3 (u 0) (u 1) k
    have hcyc1 : dot (cross3 (u 2) (u 0)) (u 1) = Δ := by
      simp only [dot, cross3, sum_fin3, Δ]; ring
    have hcyc2 : dot (cross3 (u 0) (u 1)) (u 2) = Δ := by
      simp only [dot, cross3, sum_fin3, Δ]; ring
    have hdual : ∀ i j : Fin 3, dot (v j) (u i) = if i = j then 1 else 0 := by
      have fin3_eq : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by
        rintro ⟨n, hn⟩
        match n with
        | 0 => left; rfl
        | 1 => right; left; rfl
        | 2 => right; right; rfl
      intro i j
      rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
      · rw [if_pos rfl]
        change dot (fun k => (1 / Δ) * cross3 (u 1) (u 2) k) (u 0) = 1
        rw [dot_smul_left, dot_comm]
        exact one_div_mul_cancel hΔ
      · rw [if_neg (by decide)]
        change dot (fun k => (1 / Δ) * cross3 (u 2) (u 0) k) (u 0) = 0
        rw [dot_smul_left, dot_comm, dot_cross3_right, mul_zero]
      · rw [if_neg (by decide)]
        change dot (fun k => (1 / Δ) * cross3 (u 0) (u 1) k) (u 0) = 0
        rw [dot_smul_left, dot_comm, dot_cross3_left, mul_zero]
      · rw [if_neg (by decide)]
        change dot (fun k => (1 / Δ) * cross3 (u 1) (u 2) k) (u 1) = 0
        rw [dot_smul_left, dot_comm, dot_cross3_left, mul_zero]
      · rw [if_pos rfl]
        change dot (fun k => (1 / Δ) * cross3 (u 2) (u 0) k) (u 1) = 1
        rw [dot_smul_left, hcyc1]
        exact one_div_mul_cancel hΔ
      · rw [if_neg (by decide)]
        change dot (fun k => (1 / Δ) * cross3 (u 0) (u 1) k) (u 1) = 0
        rw [dot_smul_left, dot_comm, dot_cross3_right, mul_zero]
      · rw [if_neg (by decide)]
        change dot (fun k => (1 / Δ) * cross3 (u 1) (u 2) k) (u 2) = 0
        rw [dot_smul_left, dot_comm, dot_cross3_right, mul_zero]
      · rw [if_neg (by decide)]
        change dot (fun k => (1 / Δ) * cross3 (u 2) (u 0) k) (u 2) = 0
        rw [dot_smul_left, dot_comm, dot_cross3_left, mul_zero]
      · rw [if_pos rfl]
        change dot (fun k => (1 / Δ) * cross3 (u 0) (u 1) k) (u 2) = 1
        rw [dot_smul_left, hcyc2]
        exact one_div_mul_cancel hΔ
    have hres := part7_dual_basis_opt 3 (by norm_num) u v hu hdual
    have hnum : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = (2 / 3 : ℝ) := by norm_num
    simpa only [hnum] using hres

theorem main_proof : type_of% @OMA.S_mo_277671.main :=
  ⟨part1_orth_lower_bound,
   part2_two_tubes_3d,
   part3_coord_axes_upper,
   part4_coord_axes_attainment,
   part5_disjoint_perturbed_3d,
   part6_origin_3d_opt,
   part7_dual_basis_opt⟩

end OMA.P_mo_277671

theorem OMA.solution : type_of% @OMA.S_mo_277671.main :=
  OMA.P_mo_277671.main_proof
