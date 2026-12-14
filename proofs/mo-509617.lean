import OMAStatements.S_mo_509617
import Mathlib

/-!
# Disproof for MathOverflow 509617

Disproves `OMA.S_mo_509617.main` in dimension `n + 1 = 3` (`n = 2`) using the square bipyramid
`P0 = convexHull ℝ {(±4/5, 0, 0), (0, ±1, ±1)}`.

Every proper face of `P0` lies either in `{x | x 0 = 0}` (slope `0`) or in one of the eight facet
hyperplanes `(5/4) * s₀ * x 0 + s₁ * x k = 1` (`s₀, s₁ = ±1`, `k ∈ {1, 2}`), all of which have
spacelike slope at most `4/5 < 1`, while `(0, 0, 0)` lies in the interior of `P0`.

Suppose `P0` is covered by finitely many affinely independent spacelike `3`-simplices. By finite
pigeonhole on the vertical approach `(4/5 - 1/(k+2), 0, 0)` and closedness of a simplex, some
simplex `Δᵢ` contains both the apex `vP = (4/5, 0, 0)` (forcing `vP` to be one of its vertices)
and an interior apex point `(4/5 - δ, 0, 0)` with `δ > 0`. Writing the remaining three vertices as
`w j = vP + s j • (-1, px j, py j)` (`s j > 0`), the bounds on `P0` force
`px j ^ 2 + py j ^ 2 ≤ 25/8`, while the spacelike `2`-faces `{vP, w j, w k}` force every
midpoint to satisfy `((px j + px k)/2)^2 + ((py j + py k)/2)^2 > 1`. Yet any three vectors in the
plane whose convex hull contains `0` (as enforced by `(4/5 - δ, 0, 0) ∈ Δᵢ`) must contain a pair
with cosine at most `-1/2`, whose midpoint then has squared norm at most `25/32 < 1`, contradiction.
-/

namespace OMA.P_mo_509617

open OMA.S_mo_509617

private noncomputable def pt (x y z : ℝ) : Space 2 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

@[simp] private lemma pt_zero (x y z : ℝ) : (pt x y z) 0 = x := by simp [pt]
@[simp] private lemma pt_one (x y z : ℝ) : (pt x y z) 1 = y := by simp [pt]
@[simp] private lemma pt_two (x y z : ℝ) : (pt x y z) 2 = z := by simp [pt]

private lemma inner_eq (u x : Space 2) :
    inner ℝ u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private lemma spatialNorm_eq (v : Space 2) :
    spatialNorm v = Real.sqrt (v 1 ^ 2 + v 2 ^ 2) := by
  simp [spatialNorm, Fin.sum_univ_three]

private lemma fin3_mem_of_ne {j k l t : Fin 3} (hjk : j ≠ k) (hlj : l ≠ j) (hlk : l ≠ k) :
    t = j ∨ t = k ∨ t = l := by
  by_contra h
  rw [not_or, not_or] at h
  have h1 := Fin.val_ne_of_ne hjk
  have h2 := Fin.val_ne_of_ne hlj
  have h3 := Fin.val_ne_of_ne hlk
  have h4 := Fin.val_ne_of_ne h.1
  have h5 := Fin.val_ne_of_ne h.2.1
  have h6 := Fin.val_ne_of_ne h.2.2
  have := j.isLt; have := k.isLt; have := l.isLt; have := t.isLt
  omega

private lemma ortho_of_linIndep_eq_zero {g : Fin 3 → Space 2} (hg : LinearIndependent ℝ g)
    {u : Space 2} (hu : ∀ t : Fin 3, inner ℝ (g t) u = 0) : u = 0 := by
  let T : Submodule ℝ (Space 2) := Submodule.span ℝ (Set.range g)
  have hT_top : T = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hg, Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin])
  have hu_in_T : u ∈ T := by rw [hT_top]; trivial
  have hu_orth_T : u ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    refine Submodule.span_induction (p := fun x _ => inner ℝ x u = 0)
      (fun x hx => by obtain ⟨t, rfl⟩ := hx; exact hu t) (by simp)
      (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx => by rw [inner_smul_left, hx, mul_zero]) hx
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal T u).mp hu_orth_T u hu_in_T)

private noncomputable def vP : Space 2 := pt (4 / 5) 0 0
private noncomputable def vM : Space 2 := pt (-4 / 5) 0 0
private noncomputable def qPP : Space 2 := pt 0 1 1
private noncomputable def qPM : Space 2 := pt 0 1 (-1)
private noncomputable def qMP : Space 2 := pt 0 (-1) 1
private noncomputable def qMM : Space 2 := pt 0 (-1) (-1)

private noncomputable def S_pts : Finset (Space 2) :=
  {vP, vM, qPP, qPM, qMP, qMM}

private noncomputable def P0 : Set (Space 2) :=
  convexHull ℝ (S_pts : Set (Space 2))

private lemma P0_isPolytope : IsFinitePolytope P0 :=
  ⟨S_pts, rfl⟩

private lemma mem_P0_bounds {x : Space 2} (hx : x ∈ P0) :
    (5 / 4) * |x 0| + |x 1| ≤ 1 ∧ (5 / 4) * |x 0| + |x 2| ≤ 1 := by
  let B : Set (Space 2) :=
    {y | (5 / 4) * |y 0| + |y 1| ≤ 1 ∧ (5 / 4) * |y 0| + |y 2| ≤ 1}
  have hconv : Convex ℝ B := by
    intro y hy z hz a b ha hb hab
    have h0 : |(a • y + b • z) 0| ≤ a * |y 0| + b * |z 0| := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
        abs_of_nonneg hb] using abs_add_le (a * y 0) (b * z 0)
    have h1 : |(a • y + b • z) 1| ≤ a * |y 1| + b * |z 1| := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
        abs_of_nonneg hb] using abs_add_le (a * y 1) (b * z 1)
    have h2 : |(a • y + b • z) 2| ≤ a * |y 2| + b * |z 2| := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
        abs_of_nonneg hb] using abs_add_le (a * y 2) (b * z 2)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
    dsimp [B] at hy hz ⊢
    constructor
    · nlinarith [hy.1, hz.1]
    · nlinarith [hy.2, hz.2]
  have hsub : (S_pts : Set (Space 2)) ⊆ B := by
    intro y hy
    simp only [Finset.mem_coe, S_pts, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [B, vP, vM, qPP, qPM, qMP, qMM]
  exact convexHull_min hsub hconv hx

private lemma mem_P0_coord0_le {x : Space 2} (hx : x ∈ P0) : x 0 ≤ 4 / 5 := by
  have hb := (mem_P0_bounds hx).1
  have ha1 : 0 ≤ |x 1| := abs_nonneg _
  have hle : |x 0| ≤ 4 / 5 := by linarith
  exact (le_abs_self _).trans hle

private lemma mem_P0_eq_vP_of_coord0 {x : Space 2} (hx : x ∈ P0) (h0 : x 0 = 4 / 5) :
    x = vP := by
  have hb := mem_P0_bounds hx
  rw [h0] at hb
  have h1 : x 1 = 0 := by
    have : |x 1| = 0 := by linarith [abs_nonneg (x 1), show |(4 / 5 : ℝ)| = 4 / 5 by norm_num]
    exact abs_eq_zero.mp this
  have h2 : x 2 = 0 := by
    have : |x 2| = 0 := by linarith [abs_nonneg (x 2), show |(4 / 5 : ℝ)| = 4 / 5 by norm_num]
    exact abs_eq_zero.mp this
  ext i
  fin_cases i <;> simp [vP, h0, h1, h2]

private lemma mem_P0_slope {x : Space 2} (hx : x ∈ P0) :
    |x 1| ≤ (5 / 4) * (4 / 5 - x 0) ∧ |x 2| ≤ (5 / 4) * (4 / 5 - x 0) := by
  have hb := mem_P0_bounds hx
  have h0 : x 0 ≤ |x 0| := le_abs_self _
  constructor <;> linarith

private lemma P0_interior_nonempty : (interior P0).Nonempty := by
  have hball : Metric.ball (0 : Space 2) (1 / 5) ⊆ P0 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hcoord : ∀ i : Fin 3, |x i| < 1 / 5 := fun i =>
      (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans_lt hx
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    have hvP : vP ∈ P0 := subset_convexHull ℝ _ (by simp [S_pts])
    have hvM : vM ∈ P0 := subset_convexHull ℝ _ (by simp [S_pts])
    have hqPP : qPP ∈ P0 := subset_convexHull ℝ _ (by simp [S_pts])
    have hqPM : qPM ∈ P0 := subset_convexHull ℝ _ (by simp [S_pts])
    have hqMP : qMP ∈ P0 := subset_convexHull ℝ _ (by simp [S_pts])
    have hqMM : qMM ∈ P0 := subset_convexHull ℝ _ (by simp [S_pts])
    let pA : Space 2 := (1 / 2 + (5 / 4) * x 0) • vP + (1 / 2 - (5 / 4) * x 0) • vM
    have hpA : pA ∈ P0 := convex_convexHull ℝ _ hvP hvM
      (by linarith [abs_lt.mp h0]) (by linarith [abs_lt.mp h0]) (by ring)
    let qTop : Space 2 := ((1 + 2 * x 1) / 2) • qPP + ((1 - 2 * x 1) / 2) • qMP
    have hqTop : qTop ∈ P0 := convex_convexHull ℝ _ hqPP hqMP
      (by linarith [abs_lt.mp h1]) (by linarith [abs_lt.mp h1]) (by ring)
    let qBot : Space 2 := ((1 + 2 * x 1) / 2) • qPM + ((1 - 2 * x 1) / 2) • qMM
    have hqBot : qBot ∈ P0 := convex_convexHull ℝ _ hqPM hqMM
      (by linarith [abs_lt.mp h1]) (by linarith [abs_lt.mp h1]) (by ring)
    let pB : Space 2 := ((1 + 2 * x 2) / 2) • qTop + ((1 - 2 * x 2) / 2) • qBot
    have hpB : pB ∈ P0 := convex_convexHull ℝ _ hqTop hqBot
      (by linarith [abs_lt.mp h2]) (by linarith [abs_lt.mp h2]) (by ring)
    have hx_eq : x = (1 / 2 : ℝ) • pA + (1 / 2 : ℝ) • pB := by
      ext i
      fin_cases i <;>
        simp [pA, pB, qTop, qBot, vP, vM, qPP, qPM, qMP, qMM] <;> ring
    rw [hx_eq]
    exact convex_convexHull ℝ _ hpA hpB (by norm_num) (by norm_num) (by norm_num)
  exact ⟨0, mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Space 2) (by norm_num)) hball)⟩

private lemma hyperplane_transfer (u : Space 2) (b α β γ c : ℝ)
    (huS : ∀ y ∈ S_pts, inner ℝ u y ≤ b)
    (heqS : ∀ y ∈ S_pts, inner ℝ u y = b → α * y 0 + β * y 1 + γ * y 2 = c) :
    ∀ x ∈ P0, inner ℝ u x = b → α * x 0 + β * x 1 + γ * x 2 = c := by
  let L : Space 2 → ℝ := fun x => α * x 0 + β * x 1 + γ * x 2
  let g : Space 2 → ℝ := fun y => if inner ℝ u y = b then 0 else |L y - c| / (b - inner ℝ u y)
  let C : ℝ := ∑ y ∈ S_pts, g y
  have hg_nonneg : ∀ y ∈ S_pts, 0 ≤ g y := by
    intro y hy
    dsimp [g]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (abs_nonneg _) (sub_nonneg.mpr (huS y hy))
  let H1 : Set (Space 2) := {x | L x - c ≤ C * (b - inner ℝ u x)}
  let H2 : Set (Space 2) := {x | -(L x - c) ≤ C * (b - inner ℝ u x)}
  have hconv1 : Convex ℝ H1 := by
    intro x hx y hy d e hd he hde
    change L (d • x + e • y) - c ≤ C * (b - inner ℝ u (d • x + e • y))
    dsimp [H1] at hx hy
    have hL : L (d • x + e • y) = d * L x + e * L y := by
      simp only [L, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hI : inner ℝ u (d • x + e • y) = d * inner ℝ u x + e * inner ℝ u y := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [hL, hI]
    have hL' : d * L x + e * L y - c = d * (L x - c) + e * (L y - c) := by
      linear_combination c * hde
    have hI' : b - (d * inner ℝ u x + e * inner ℝ u y) =
        d * (b - inner ℝ u x) + e * (b - inner ℝ u y) := by
      linear_combination (-b) * hde
    rw [hL', hI']
    nlinarith [hx, hy]
  have hconv2 : Convex ℝ H2 := by
    intro x hx y hy d e hd he hde
    change -(L (d • x + e • y) - c) ≤ C * (b - inner ℝ u (d • x + e • y))
    dsimp [H2] at hx hy
    have hL : L (d • x + e • y) = d * L x + e * L y := by
      simp only [L, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hI : inner ℝ u (d • x + e • y) = d * inner ℝ u x + e * inner ℝ u y := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [hL, hI]
    have hL' : -(d * L x + e * L y - c) = d * (-(L x - c)) + e * (-(L y - c)) := by
      linear_combination (-c) * hde
    have hI' : b - (d * inner ℝ u x + e * inner ℝ u y) =
        d * (b - inner ℝ u x) + e * (b - inner ℝ u y) := by
      linear_combination (-b) * hde
    rw [hL', hI']
    nlinarith [hx, hy]
  have hsub1 : (S_pts : Set (Space 2)) ⊆ H1 := by
    intro y hy
    change L y - c ≤ C * (b - inner ℝ u y)
    by_cases heq : inner ℝ u y = b
    · have hLy : L y = c := heqS y hy heq
      rw [heq, hLy]; simp
    · have hpos : 0 < b - inner ℝ u y := sub_pos.mpr (lt_of_le_of_ne (huS y hy) heq)
      have hterm : |L y - c| / (b - inner ℝ u y) ≤ C := by
        simpa [g, heq] using Finset.single_le_sum hg_nonneg hy
      have habs : |L y - c| ≤ C * (b - inner ℝ u y) := (div_le_iff₀ hpos).mp hterm
      exact (abs_le.mp habs).2
  have hsub2 : (S_pts : Set (Space 2)) ⊆ H2 := by
    intro y hy
    change -(L y - c) ≤ C * (b - inner ℝ u y)
    by_cases heq : inner ℝ u y = b
    · have hLy : L y = c := heqS y hy heq
      rw [heq, hLy]; simp
    · have hpos : 0 < b - inner ℝ u y := sub_pos.mpr (lt_of_le_of_ne (huS y hy) heq)
      have hterm : |L y - c| / (b - inner ℝ u y) ≤ C := by
        simpa [g, heq] using Finset.single_le_sum hg_nonneg hy
      have habs : |L y - c| ≤ C * (b - inner ℝ u y) := (div_le_iff₀ hpos).mp hterm
      exact neg_le.mp (abs_le.mp habs).1
  intro x hx hux
  have hx1 : L x - c ≤ 0 := by simpa [H1, hux] using convexHull_min hsub1 hconv1 hx
  have hx2 : -(L x - c) ≤ 0 := by simpa [H2, hux] using convexHull_min hsub2 hconv2 hx
  exact sub_eq_zero.mp (le_antisymm hx1 (neg_nonpos.mp hx2))

private lemma direction_le_hyperplane (F : Set (Space 2)) (α β γ c : ℝ)
    (hF : ∀ x ∈ F, α * x 0 + β * x 1 + γ * x 2 = c) :
    ∀ v ∈ (affineSpan ℝ F).direction, α * v 0 + β * v 1 + γ * v 2 = 0 := by
  let K : Submodule ℝ (Space 2) :=
    { carrier := {v | α * v 0 + β * v 1 + γ * v 2 = 0}
      zero_mem' := by simp
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢
        linarith
      smul_mem' := fun r x hx => by
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
        linear_combination r * hx }
  have hsub : (affineSpan ℝ F).direction ≤ K := by
    rw [direction_affineSpan, vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨x, hx, y, hy, rfl⟩
    change α * (x - y) 0 + β * (x - y) 1 + γ * (x - y) 2 = 0
    simp only [PiLp.sub_apply]
    linarith [hF x hx, hF y hy]
  exact fun v hv => hsub hv

private lemma spacelike_of_coord0_zero (W : Submodule ℝ (Space 2)) (hW : ∀ v ∈ W, v 0 = 0) :
    SpacelikeDirection W :=
  ⟨4 / 5, by norm_num, by norm_num, fun v hv => by
    rw [hW v hv, abs_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)⟩

private lemma spacelike_of_facet_eq (W : Submodule ℝ (Space 2)) (s₀ s₁ : ℝ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₁ : s₁ = 1 ∨ s₁ = -1) (k : Fin 3) (hk : k = 1 ∨ k = 2)
    (hW : ∀ v ∈ W, (5 / 4) * s₀ * v 0 + s₁ * v k = 0) :
    SpacelikeDirection W := by
  refine ⟨4 / 5, by norm_num, by norm_num, fun v hv => ?_⟩
  have hvk : (5 / 4) * s₀ * v 0 = -(s₁ * v k) := eq_neg_of_add_eq_zero_left (hW v hv)
  have habs0 : |s₀| = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
  have habs1 : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have heq_abs : (5 / 4) * |v 0| = |v k| := by
    have h1 := congrArg abs hvk
    rw [abs_mul, abs_mul, abs_neg, abs_mul, habs0, habs1] at h1
    simpa [show |(5 / 4 : ℝ)| = 5 / 4 by norm_num] using h1
  have hle_sn : |v k| ≤ spatialNorm v := by
    rw [spatialNorm_eq, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rcases hk with rfl | rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  linarith

private lemma P0_spacelikeFaces : SpacelikeFaces P0 := by
  intro u hu b hb
  have huS : ∀ y ∈ S_pts, inner ℝ u y ≤ b := fun y hy => hb y (subset_convexHull ℝ _ hy)
  have hvP_le : u 0 * (4 / 5) ≤ b := by
    simpa [inner_eq, vP] using huS vP (by simp [S_pts])
  have hvM_le : u 0 * (-4 / 5) ≤ b := by
    simpa [inner_eq, vM] using huS vM (by simp [S_pts])
  have hPP_le : u 1 + u 2 ≤ b := by simpa [inner_eq, qPP] using huS qPP (by simp [S_pts])
  have hPM_le : u 1 - u 2 ≤ b := by simpa [inner_eq, qPM] using huS qPM (by simp [S_pts])
  have hMP_le : -u 1 + u 2 ≤ b := by simpa [inner_eq, qMP] using huS qMP (by simp [S_pts])
  have hMM_le : -u 1 - u 2 ≤ b := by simpa [inner_eq, qMM] using huS qMM (by simp [S_pts])
  have hu_all_zero : u 0 = 0 → u 1 = 0 → u 2 = 0 → False := by
    intro h0 h1 h2; apply hu; ext i; fin_cases i <;> assumption
  have hnot_vPM : ¬ (inner ℝ u vP = b ∧ inner ℝ u vM = b) := by
    rintro ⟨h1, h2⟩
    simp only [inner_eq, vP, vM, pt_zero, pt_one, pt_two, mul_zero, add_zero] at h1 h2
    exact hu_all_zero (by linarith) (by linarith) (by linarith)
  have hnot_PP_MM : ¬ (inner ℝ u qPP = b ∧ inner ℝ u qMM = b) := by
    rintro ⟨h1, h2⟩
    simp only [inner_eq, qPP, qMM, pt_zero, pt_one, pt_two, mul_zero, zero_add, mul_one,
      mul_neg] at h1 h2
    exact hu_all_zero (by linarith) (by linarith) (by linarith)
  have hnot_PM_MP : ¬ (inner ℝ u qPM = b ∧ inner ℝ u qMP = b) := by
    rintro ⟨h1, h2⟩
    simp only [inner_eq, qPM, qMP, pt_zero, pt_one, pt_two, mul_zero, zero_add, mul_one,
      mul_neg] at h1 h2
    exact hu_all_zero (by linarith) (by linarith) (by linarith)
  let F : Set (Space 2) := {x | x ∈ P0 ∧ inner ℝ u x = b}
  change SpacelikeDirection (affineSpan ℝ F).direction
  by_cases hvP : inner ℝ u vP = b
  · have hvM : inner ℝ u vM ≠ b := fun h => hnot_vPM ⟨hvP, h⟩
    by_cases hPP : inner ℝ u qPP = b
    · have hMM : inner ℝ u qMM ≠ b := fun h => hnot_PP_MM ⟨hPP, h⟩
      by_cases hPM : inner ℝ u qPM = b
      · have hMP : inner ℝ u qMP ≠ b := fun h => hnot_PM_MP ⟨hPM, h⟩
        refine spacelike_of_facet_eq _ 1 1 (Or.inl rfl) (Or.inl rfl) 1 (Or.inl rfl)
          (fun w hw => ?_)
        have hd := direction_le_hyperplane F ((5 / 4) * 1) 1 0 1 (fun x hx =>
          hyperplane_transfer u b ((5 / 4) * 1) 1 0 1 huS (fun y hy hyb => by
            simp only [S_pts, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
            · norm_num [vP]
            · exact absurd hyb hvM
            · norm_num [qPP]
            · norm_num [qPM]
            · exact absurd hyb hMP
            · exact absurd hyb hMM) x hx.1 hx.2) w hw
        linarith
      · refine spacelike_of_facet_eq _ 1 1 (Or.inl rfl) (Or.inl rfl) 2 (Or.inr rfl)
          (fun w hw => ?_)
        have hd := direction_le_hyperplane F ((5 / 4) * 1) 0 1 1 (fun x hx =>
          hyperplane_transfer u b ((5 / 4) * 1) 0 1 1 huS (fun y hy hyb => by
            simp only [S_pts, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
            · norm_num [vP]
            · exact absurd hyb hvM
            · norm_num [qPP]
            · exact absurd hyb hPM
            · norm_num [qMP]
            · exact absurd hyb hMM) x hx.1 hx.2) w hw
        linarith
    · by_cases hPM : inner ℝ u qPM = b
      · have hMP : inner ℝ u qMP ≠ b := fun h => hnot_PM_MP ⟨hPM, h⟩
        refine spacelike_of_facet_eq _ 1 (-1) (Or.inl rfl) (Or.inr rfl) 2 (Or.inr rfl)
          (fun w hw => ?_)
        have hd := direction_le_hyperplane F ((5 / 4) * 1) 0 (-1) 1 (fun x hx =>
          hyperplane_transfer u b ((5 / 4) * 1) 0 (-1) 1 huS (fun y hy hyb => by
            simp only [S_pts, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
            · norm_num [vP]
            · exact absurd hyb hvM
            · exact absurd hyb hPP
            · norm_num [qPM]
            · exact absurd hyb hMP
            · norm_num [qMM]) x hx.1 hx.2) w hw
        linarith
      · refine spacelike_of_facet_eq _ 1 (-1) (Or.inl rfl) (Or.inr rfl) 1 (Or.inl rfl)
          (fun w hw => ?_)
        have hd := direction_le_hyperplane F ((5 / 4) * 1) (-1) 0 1 (fun x hx =>
          hyperplane_transfer u b ((5 / 4) * 1) (-1) 0 1 huS (fun y hy hyb => by
            simp only [S_pts, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
            · norm_num [vP]
            · exact absurd hyb hvM
            · exact absurd hyb hPP
            · exact absurd hyb hPM
            · norm_num [qMP]
            · norm_num [qMM]) x hx.1 hx.2) w hw
        linarith
  · by_cases hvM : inner ℝ u vM = b
    · by_cases hPP : inner ℝ u qPP = b
      · have hMM : inner ℝ u qMM ≠ b := fun h => hnot_PP_MM ⟨hPP, h⟩
        by_cases hPM : inner ℝ u qPM = b
        · have hMP : inner ℝ u qMP ≠ b := fun h => hnot_PM_MP ⟨hPM, h⟩
          refine spacelike_of_facet_eq _ (-1) 1 (Or.inr rfl) (Or.inl rfl) 1 (Or.inl rfl)
            (fun w hw => ?_)
          have hd := direction_le_hyperplane F ((5 / 4) * (-1)) 1 0 1 (fun x hx =>
            hyperplane_transfer u b ((5 / 4) * (-1)) 1 0 1 huS (fun y hy hyb => by
              simp only [S_pts, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hyb hvP
              · norm_num [vM]
              · norm_num [qPP]
              · norm_num [qPM]
              · exact absurd hyb hMP
              · exact absurd hyb hMM) x hx.1 hx.2) w hw
          linarith
        · refine spacelike_of_facet_eq _ (-1) 1 (Or.inr rfl) (Or.inl rfl) 2 (Or.inr rfl)
            (fun w hw => ?_)
          have hd := direction_le_hyperplane F ((5 / 4) * (-1)) 0 1 1 (fun x hx =>
            hyperplane_transfer u b ((5 / 4) * (-1)) 0 1 1 huS (fun y hy hyb => by
              simp only [S_pts, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hyb hvP
              · norm_num [vM]
              · norm_num [qPP]
              · exact absurd hyb hPM
              · norm_num [qMP]
              · exact absurd hyb hMM) x hx.1 hx.2) w hw
          linarith
      · by_cases hPM : inner ℝ u qPM = b
        · have hMP : inner ℝ u qMP ≠ b := fun h => hnot_PM_MP ⟨hPM, h⟩
          refine spacelike_of_facet_eq _ (-1) (-1) (Or.inr rfl) (Or.inr rfl) 2 (Or.inr rfl)
            (fun w hw => ?_)
          have hd := direction_le_hyperplane F ((5 / 4) * (-1)) 0 (-1) 1 (fun x hx =>
            hyperplane_transfer u b ((5 / 4) * (-1)) 0 (-1) 1 huS (fun y hy hyb => by
              simp only [S_pts, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hyb hvP
              · norm_num [vM]
              · exact absurd hyb hPP
              · norm_num [qPM]
              · exact absurd hyb hMP
              · norm_num [qMM]) x hx.1 hx.2) w hw
          linarith
        · refine spacelike_of_facet_eq _ (-1) (-1) (Or.inr rfl) (Or.inr rfl) 1 (Or.inl rfl)
            (fun w hw => ?_)
          have hd := direction_le_hyperplane F ((5 / 4) * (-1)) (-1) 0 1 (fun x hx =>
            hyperplane_transfer u b ((5 / 4) * (-1)) (-1) 0 1 huS (fun y hy hyb => by
              simp only [S_pts, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hyb hvP
              · norm_num [vM]
              · exact absurd hyb hPP
              · exact absurd hyb hPM
              · norm_num [qMP]
              · norm_num [qMM]) x hx.1 hx.2) w hw
          linarith
    · refine spacelike_of_coord0_zero _ (fun w hw => ?_)
      have hd := direction_le_hyperplane F 1 0 0 0 (fun x hx =>
        hyperplane_transfer u b 1 0 0 0 huS (fun y hy hyb => by
          simp only [S_pts, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hyb hvP
          · exact absurd hyb hvM
          · norm_num [qPP]
          · norm_num [qPM]
          · norm_num [qMP]
          · norm_num [qMM]) x hx.1 hx.2) w hw
      linarith

theorem disproof_body : ¬ (type_of% @OMA.S_mo_509617.main) := by
  intro hmain
  obtain ⟨m, v, hv_spec, hcov, _⟩ :=
    hmain 2 P0 P0_isPolytope P0_interior_nonempty P0_spacelikeFaces
  let z : ℕ → Space 2 := fun k => pt (4 / 5 - 1 / ((k : ℝ) + 2)) 0 0
  have hz_mem : ∀ k : ℕ, z k ∈ P0 := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hinv_le : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hvP : vP ∈ P0 := subset_convexHull ℝ _ (by simp [S_pts])
    have hvM : vM ∈ P0 := subset_convexHull ℝ _ (by simp [S_pts])
    let c : ℝ := 1 / ((k : ℝ) + 2)
    have hc0 : 0 < c := div_pos one_pos hk_pos
    have hc1 : c ≤ 1 / 2 := hinv_le
    let a : ℝ := 1 - (5 / 8) * c
    let b : ℝ := (5 / 8) * c
    have hcomb : z k = a • vP + b • vM := by
      ext i
      fin_cases i <;> simp [z, vP, vM, a, b, c] <;> ring
    rw [hcomb]
    refine convex_convexHull ℝ _ hvP hvM ?_ ?_ (by dsimp [a, b]; ring)
    · dsimp [a]; linarith
    · dsimp [b]; linarith
  have hcov_fn : ∀ k : ℕ, ∃ i : Fin m, z k ∈ simplexBody (v i) := by
    intro k
    have hk : z k ∈ ⋃ i, simplexBody (v i) := hcov ▸ hz_mem k
    exact Set.mem_iUnion.mp hk
  choose f hf using hcov_fn
  have hinf_ex : ∃ i : Fin m, (f ⁻¹' {i}).Infinite := by
    by_contra hnone
    push Not at hnone
    have hfin_u : (Set.univ : Set ℕ).Finite := by
      have hunion : (Set.univ : Set ℕ) = ⋃ i : Fin m, f ⁻¹' {i} := by
        ext k; simp
      rw [hunion]
      exact Set.finite_iUnion hnone
    exact Set.infinite_univ hfin_u
  obtain ⟨i, hi_inf⟩ := hinf_ex
  have hΔ_sub : simplexBody (v i) ⊆ P0 := by
    intro x hx
    rw [hcov]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  have hclosed : IsClosed (simplexBody (v i)) :=
    ((Set.finite_range (v i)).isCompact_convexHull ℝ).isClosed
  have hvP_mem : vP ∈ simplexBody (v i) := by
    by_contra hnot
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl vP hnot
    obtain ⟨k, hk_mem, hk_gt⟩ := hi_inf.exists_gt (Nat.ceil (1 / r))
    have hfk : f k = i := hk_mem
    have hz_in : z k ∈ simplexBody (v i) := hfk ▸ hf k
    have hk_real : 1 / r < (k : ℝ) + 2 := by
      have hceil : 1 / r ≤ (Nat.ceil (1 / r) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (1 / r) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk_gt
      linarith
    have hdist : dist (z k) vP < r := by
      have hdiff : z k - vP = pt (-(1 / ((k : ℝ) + 2))) 0 0 := by
        ext t; fin_cases t <;> simp [z, vP]
      have hposk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hnorm : ‖z k - vP‖ = 1 / ((k : ℝ) + 2) := by
        rw [hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, hposk.le]
      rw [dist_eq_norm, hnorm, div_lt_iff₀ hposk]
      have := (div_lt_iff₀ hr_pos).mp hk_real
      linarith
    exact hr_ball hdist hz_in
  obtain ⟨k₀, hk₀_mem⟩ := hi_inf.nonempty
  have hfk₀ : f k₀ = i := hk₀_mem
  let δ : ℝ := 1 / ((k₀ : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  let z₀ : Space 2 := z k₀
  have hz₀_mem : z₀ ∈ simplexBody (v i) := hfk₀ ▸ hf k₀
  have hv_indep : AffineIndependent ℝ (v i) := (hv_spec i).1
  have hv_sl : SpacelikeFaces (simplexBody (v i)) := (hv_spec i).2
  have hex_a₀ : ∃ a₀ : Fin 4, v i a₀ = vP := by
    by_contra hno
    push Not at hno
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a : Fin 4 => (v i a) 0)
    have hM_lt : M < 4 / 5 := by
      rw [Finset.sup'_lt_iff]
      intro a _
      have haP : v i a ∈ P0 := hΔ_sub (subset_convexHull ℝ _ (Set.mem_range_self a))
      have hle := mem_P0_coord0_le haP
      exact lt_of_le_of_ne hle fun heq => hno a (mem_P0_eq_vP_of_coord0 haP heq)
    let H : Set (Space 2) := {x | x 0 ≤ M}
    have hconvH : Convex ℝ H := fun x hx y hy a b ha hb _ => by
      change (a • x + b • y) 0 ≤ M
      dsimp [H] at hx hy
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx, hy]
    have hsubH : Set.range (v i) ⊆ H := by
      rintro _ ⟨a, rfl⟩
      exact Finset.le_sup' (fun a : Fin 4 => (v i a) 0) (Finset.mem_univ a)
    have hvP_le : vP 0 ≤ M := convexHull_min hsubH hconvH hvP_mem
    have : (4 / 5 : ℝ) ≤ M := hvP_le
    linarith
  obtain ⟨a₀, ha₀⟩ := hex_a₀
  let w : Fin 3 → Space 2 := fun j => v i (a₀.succAbove j)
  have hwP : ∀ j : Fin 3, w j ∈ P0 := fun j =>
    hΔ_sub (subset_convexHull ℝ _ (Set.mem_range_self (a₀.succAbove j)))
  have hs_pos : ∀ j : Fin 3, 0 < 4 / 5 - (w j) 0 := by
    intro j
    have hne : w j ≠ vP := by
      rw [← ha₀]
      exact hv_indep.injective.ne (Fin.succAbove_ne a₀ j)
    have hle := mem_P0_coord0_le (hwP j)
    have hlt : (w j) 0 < 4 / 5 :=
      lt_of_le_of_ne hle fun heq => hne (mem_P0_eq_vP_of_coord0 (hwP j) heq)
    linarith
  let s : Fin 3 → ℝ := fun j => 4 / 5 - (w j) 0
  let px : Fin 3 → ℝ := fun j => (w j) 1 / s j
  let py : Fin 3 → ℝ := fun j => (w j) 2 / s j
  have hp_bound : ∀ j : Fin 3, px j ^ 2 + py j ^ 2 ≤ 25 / 8 := by
    intro j
    have hsl := mem_P0_slope (hwP j)
    have hsj : 0 < s j := hs_pos j
    have hx_le : |px j| ≤ 5 / 4 := by
      dsimp [px]
      rw [abs_div, abs_of_pos hsj, div_le_iff₀ hsj]
      dsimp [s]
      linarith [hsl.1]
    have hy_le : |py j| ≤ 5 / 4 := by
      dsimp [py]
      rw [abs_div, abs_of_pos hsj, div_le_iff₀ hsj]
      dsimp [s]
      linarith [hsl.2]
    have hx_sq : px j ^ 2 ≤ 25 / 16 := by
      nlinarith [sq_abs (px j), abs_nonneg (px j)]
    have hy_sq : py j ^ 2 ≤ 25 / 16 := by
      nlinarith [sq_abs (py j), abs_nonneg (py j)]
    linarith
  have hli_sub := (affineIndependent_iff_linearIndependent_vsub ℝ (v i) a₀).mp hv_indep
  let e3 : Fin 3 → {a : Fin 4 // a ≠ a₀} := fun t => ⟨a₀.succAbove t, Fin.succAbove_ne a₀ t⟩
  have he3_inj : Function.Injective e3 := fun t₁ t₂ h =>
    Fin.succAbove_right_injective (congrArg Subtype.val h)
  have hcomp_li := hli_sub.comp e3 he3_inj
  have hpair : ∀ j k : Fin 3, j ≠ k →
      1 < ((px j + px k) / 2) ^ 2 + ((py j + py k) / 2) ^ 2 := by
    intro j k hjk
    have hex_l : ∃ l : Fin 3, l ≠ j ∧ l ≠ k := by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact absurd rfl hjk
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact absurd rfl hjk
    obtain ⟨l, hlj, hlk⟩ := hex_l
    let Sjk : Submodule ℝ (Space 2) := Submodule.span ℝ (Set.range ![w j - vP, w k - vP])
    have hrank_Sjk : Module.finrank ℝ Sjk ≤ 2 :=
      (finrank_range_le_card ![w j - vP, w k - vP]).trans_eq (Fintype.card_fin 2)
    have hrank_sum : Module.finrank ℝ Sjk + Module.finrank ℝ Sjkᗮ = 3 := by
      calc
        Module.finrank ℝ Sjk + Module.finrank ℝ Sjkᗮ = Module.finrank ℝ (Space 2) :=
          Submodule.finrank_add_finrank_orthogonal Sjk
        _ = Fintype.card (Fin 3) := finrank_euclideanSpace
        _ = 3 := Fintype.card_fin 3
    have hpos_orth : 0 < Module.finrank ℝ Sjkᗮ := by omega
    have hne_bot : Sjkᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos_orth
      exact lt_irrefl 0 hpos_orth
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have huj : inner ℝ u (w j - vP) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal Sjk u).mp hu_mem (w j - vP)
        (Submodule.subset_span ⟨0, rfl⟩)
    have huk : inner ℝ u (w k - vP) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal Sjk u).mp hu_mem (w k - vP)
        (Submodule.subset_span ⟨1, rfl⟩)
    have hul_ne : inner ℝ u (w l - vP) ≠ 0 := by
      intro hul0
      apply hu_ne
      exact ortho_of_linIndep_eq_zero hcomp_li fun t => by
        change inner ℝ (v i (a₀.succAbove t) -ᵥ v i a₀) u = 0
        have hwt : v i (a₀.succAbove t) -ᵥ v i a₀ = w t - vP := by simp [w, ha₀, vsub_eq_sub]
        rw [hwt]
        rcases fin3_mem_of_ne hjk hlj hlk (t := t) with rfl | rfl | rfl
        · rwa [real_inner_comm]
        · rwa [real_inner_comm]
        · rwa [real_inner_comm]
    let u' : Space 2 := if 0 < inner ℝ u (w l - vP) then -u else u
    have hu'_ne : u' ≠ 0 := by
      dsimp [u']; split_ifs <;> simp [hu_ne]
    have hu'j : inner ℝ u' (w j - vP) = 0 := by
      dsimp [u']; split_ifs <;> simp [huj]
    have hu'k : inner ℝ u' (w k - vP) = 0 := by
      dsimp [u']; split_ifs <;> simp [huk]
    have hu'l : inner ℝ u' (w l - vP) ≤ 0 := by
      dsimp [u']; split_ifs with h
      · rw [inner_neg_left]; linarith
      · exact le_of_not_gt h
    let b : ℝ := inner ℝ u' vP
    have hle_verts : ∀ a : Fin 4, inner ℝ u' (v i a) ≤ b := by
      intro a
      by_cases ha : a = a₀
      · subst ha; rw [ha₀]
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq ha
        change inner ℝ u' (w t) ≤ b
        have hsub : inner ℝ u' (w t) - b = inner ℝ u' (w t - vP) := by
          dsimp [b]; rw [inner_sub_right]
        rcases fin3_mem_of_ne hjk hlj hlk (t := t) with rfl | rfl | rfl <;>
          linarith [hu'j, hu'k, hu'l]
    have hle_Δ : ∀ x ∈ simplexBody (v i), inner ℝ u' x ≤ b := by
      let H : Set (Space 2) := {x | inner ℝ u' x ≤ b}
      have hconvH : Convex ℝ H := fun x hx y hy c d hc hd hcd => by
        change inner ℝ u' (c • x + d • y) ≤ b
        dsimp [H] at hx hy
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have hc1 := mul_le_mul_of_nonneg_left hx hc
        have hd1 := mul_le_mul_of_nonneg_left hy hd
        linarith [show c * b + d * b = b by linear_combination b * hcd]
      have hsubH : Set.range (v i) ⊆ H := by
        rintro _ ⟨a, rfl⟩; exact hle_verts a
      exact convexHull_min hsubH hconvH
    let F : Set (Space 2) := {x ∈ simplexBody (v i) | inner ℝ u' x = b}
    have hvP_F : vP ∈ F := ⟨hvP_mem, rfl⟩
    have hwj_F : w j ∈ F := ⟨subset_convexHull ℝ _ (Set.mem_range_self (a₀.succAbove j)), by
      have : inner ℝ u' (w j) - b = inner ℝ u' (w j - vP) := by dsimp [b]; rw [inner_sub_right]
      linarith [hu'j]⟩
    have hwk_F : w k ∈ F := ⟨subset_convexHull ℝ _ (Set.mem_range_self (a₀.succAbove k)), by
      have : inner ℝ u' (w k) - b = inner ℝ u' (w k - vP) := by dsimp [b]; rw [inner_sub_right]
      linarith [hu'k]⟩
    have hwj_dir : w j - vP ∈ (affineSpan ℝ F).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ F hwj_F) (subset_affineSpan ℝ F hvP_F)
    have hwk_dir : w k - vP ∈ (affineSpan ℝ F).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ F hwk_F) (subset_affineSpan ℝ F hvP_F)
    let zv : Space 2 := (1 / 2 * (s j)⁻¹) • (w j - vP) + (1 / 2 * (s k)⁻¹) • (w k - vP)
    have hzv_dir : zv ∈ (affineSpan ℝ F).direction :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hwj_dir) (Submodule.smul_mem _ _ hwk_dir)
    obtain ⟨q, hq0, hq1, hq_bound⟩ := hv_sl u' hu'_ne b hle_Δ
    have hsj0 : s j ≠ 0 := ne_of_gt (hs_pos j)
    have hsk0 : s k ≠ 0 := ne_of_gt (hs_pos k)
    have hz0 : zv 0 = -1 := by
      have hj0 : (w j - vP) 0 = -s j := by dsimp [s]; simp [vP]
      have hk0 : (w k - vP) 0 = -s k := by dsimp [s]; simp [vP]
      simp only [zv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hj0, hk0]
      field_simp [hsj0, hsk0]
      ring
    have hz1 : zv 1 = (px j + px k) / 2 := by
      have hj1 : (w j - vP) 1 = s j * px j := by
        dsimp [px]; simp only [vP, pt_one, sub_zero]; exact (mul_div_cancel₀ _ hsj0).symm
      have hk1 : (w k - vP) 1 = s k * px k := by
        dsimp [px]; simp only [vP, pt_one, sub_zero]; exact (mul_div_cancel₀ _ hsk0).symm
      simp only [zv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hj1, hk1]
      field_simp [hsj0, hsk0]
    have hz2 : zv 2 = (py j + py k) / 2 := by
      have hj2 : (w j - vP) 2 = s j * py j := by
        dsimp [py]; simp only [vP, pt_two, sub_zero]; exact (mul_div_cancel₀ _ hsj0).symm
      have hk2 : (w k - vP) 2 = s k * py k := by
        dsimp [py]; simp only [vP, pt_two, sub_zero]; exact (mul_div_cancel₀ _ hsk0).symm
      simp only [zv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hj2, hk2]
      field_simp [hsj0, hsk0]
    have hbound := hq_bound zv hzv_dir
    rw [hz0, abs_neg, abs_one, spatialNorm_eq, hz1, hz2] at hbound
    set D : ℝ := ((px j + px k) / 2) ^ 2 + ((py j + py k) / 2) ^ 2
    have hD0 : 0 ≤ D := by positivity
    have hsq : 1 ≤ q ^ 2 * D := by
      calc
        (1 : ℝ) = 1 ^ 2 := by ring
        _ ≤ (q * Real.sqrt D) ^ 2 := by nlinarith [hbound, hq0, Real.sqrt_nonneg D]
        _ = q ^ 2 * (Real.sqrt D) ^ 2 := by ring
        _ = q ^ 2 * D := by rw [Real.sq_sqrt hD0]
    have hq2 : q ^ 2 < 1 := by nlinarith
    nlinarith
  have hr_pos : ∀ j : Fin 3, 0 < px j ^ 2 + py j ^ 2 := by
    intro j
    by_contra hle
    have h0 : px j ^ 2 + py j ^ 2 = 0 := le_antisymm (le_of_not_gt hle) (by positivity)
    have hpx : px j = 0 := by nlinarith [sq_nonneg (px j), sq_nonneg (py j)]
    have hpy : py j = 0 := by nlinarith [sq_nonneg (px j), sq_nonneg (py j)]
    have hne : j ≠ j + 1 := by fin_cases j <;> decide
    have hp := hpair j (j + 1) hne
    simp only [hpx, hpy, zero_add] at hp
    have hbd := hp_bound (j + 1)
    nlinarith
  let r : Fin 3 → ℝ := fun j => Real.sqrt (px j ^ 2 + py j ^ 2)
  have hr_gt0 : ∀ j : Fin 3, 0 < r j := fun j => Real.sqrt_pos.mpr (hr_pos j)
  let ex : Fin 3 → ℝ := fun j => px j / r j
  let ey : Fin 3 → ℝ := fun j => py j / r j
  have he_unit : ∀ j : Fin 3, ex j ^ 2 + ey j ^ 2 = 1 := by
    intro j
    have hr0 : r j ≠ 0 := ne_of_gt (hr_gt0 j)
    have hsq : r j ^ 2 = px j ^ 2 + py j ^ 2 := Real.sq_sqrt (le_of_lt (hr_pos j))
    dsimp [ex, ey]
    field_simp [hr0]
    exact hsq.symm
  have hex_pair : ∃ j k : Fin 3, j ≠ k ∧ ex j * ex k + ey j * ey k ≤ -1 / 2 := by
    by_contra hno
    push Not at hno
    let nx : ℝ := ∑ k : Fin 3, ex k
    let ny : ℝ := ∑ k : Fin 3, ey k
    have hpos_dir : ∀ j : Fin 3, 0 < nx * px j + ny * py j := by
      intro j
      have hdot : nx * px j + ny * py j =
          r j * ((ex j ^ 2 + ey j ^ 2) +
            ∑ k ∈ Finset.univ.erase j, (ex j * ex k + ey j * ey k)) := by
        have hr0 : r j ≠ 0 := ne_of_gt (hr_gt0 j)
        have hpx : px j = r j * ex j := by dsimp [ex]; field_simp [hr0]
        have hpy : py j = r j * ey j := by dsimp [ey]; field_simp [hr0]
        have hsum_split : (∑ k : Fin 3, (ex j * ex k + ey j * ey k)) =
            (ex j ^ 2 + ey j ^ 2) + ∑ k ∈ Finset.univ.erase j, (ex j * ex k + ey j * ey k) := by
          rw [← Finset.add_sum_erase Finset.univ (fun k => ex j * ex k + ey j * ey k)
            (Finset.mem_univ j)]
          ring
        rw [hpx, hpy, ← hsum_split]
        dsimp [nx, ny]
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hsum_gt : (-1 : ℝ) < ∑ k ∈ Finset.univ.erase j, (ex j * ex k + ey j * ey k) := by
        have hcard : (Finset.univ.erase j : Finset (Fin 3)).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        have hlt : ∑ _k ∈ Finset.univ.erase j, (-1 / 2 : ℝ) <
            ∑ k ∈ Finset.univ.erase j, (ex j * ex k + ey j * ey k) := by
          refine Finset.sum_lt_sum
            (fun k hk => le_of_lt (hno j k (Finset.ne_of_mem_erase hk).symm)) ?_
          have hne_er : (Finset.univ.erase j : Finset (Fin 3)).Nonempty := by
            rw [← Finset.card_pos, hcard]; norm_num
          obtain ⟨k, hk⟩ := hne_er
          exact ⟨k, hk, hno j k (Finset.ne_of_mem_erase hk).symm⟩
        have hconst : ∑ _k ∈ Finset.univ.erase j, (-1 / 2 : ℝ) = -1 := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
        linarith [hconst, hlt]
      rw [hdot, he_unit j]
      nlinarith [hr_gt0 j]
    let ε : ℝ := min (nx * px 0 + ny * py 0)
      (min (nx * px 1 + ny * py 1) (nx * px 2 + ny * py 2)) / 2
    have hε_pos : 0 < ε := by
      dsimp [ε]
      exact div_pos (lt_min (hpos_dir 0) (lt_min (hpos_dir 1) (hpos_dir 2))) (by norm_num)
    have hε_le : ∀ j : Fin 3, ε ≤ (nx * px j + ny * py j) / 2 := by
      intro j; fin_cases j <;> dsimp [ε] <;>
        linarith [min_le_left (nx * px 0 + ny * py 0)
            (min (nx * px 1 + ny * py 1) (nx * px 2 + ny * py 2)),
          min_le_right (nx * px 0 + ny * py 0)
            (min (nx * px 1 + ny * py 1) (nx * px 2 + ny * py 2)),
          min_le_left (nx * px 1 + ny * py 1) (nx * px 2 + ny * py 2),
          min_le_right (nx * px 1 + ny * py 1) (nx * px 2 + ny * py 2)]
    let L' : Space 2 → ℝ := fun x => nx * x 1 + ny * x 2 + ε * (x 0 - 4 / 5)
    let H' : Set (Space 2) := {x | 0 ≤ L' x}
    have hconvH' : Convex ℝ H' := by
      intro x hx y hy c d hc hd hcd
      change 0 ≤ L' (c • x + d • y)
      dsimp [H'] at hx hy
      have hL : L' (c • x + d • y) = c * L' x + d * L' y := by
        simp only [L', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination ((4 / 5) * ε) * hcd
      rw [hL]
      nlinarith [hx, hy]
    have hsubH' : Set.range (v i) ⊆ H' := by
      rintro _ ⟨a, rfl⟩
      change 0 ≤ L' (v i a)
      by_cases ha : a = a₀
      · subst ha; rw [ha₀]; simp [L', vP]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ha
        change 0 ≤ L' (w j)
        have hsj : s j ≠ 0 := ne_of_gt (hs_pos j)
        have hw1 : (w j) 1 = s j * px j := by
          dsimp [px]; exact (mul_div_cancel₀ _ hsj).symm
        have hw2 : (w j) 2 = s j * py j := by
          dsimp [py]; exact (mul_div_cancel₀ _ hsj).symm
        have hw0 : (w j) 0 - 4 / 5 = -s j := by dsimp [s]; ring
        have hLw : L' (w j) = s j * (nx * px j + ny * py j - ε) := by
          dsimp [L']; rw [hw1, hw2, hw0]; ring
        rw [hLw]
        exact mul_nonneg (le_of_lt (hs_pos j)) (by linarith [hε_le j, hpos_dir j])
    have hz₀_ge : 0 ≤ L' z₀ := convexHull_min hsubH' hconvH' hz₀_mem
    have hz₀_eq : L' z₀ = -(ε * δ) := by
      dsimp [L', z₀, z, δ]
      simp
    rw [hz₀_eq] at hz₀_ge
    nlinarith [hε_pos, hδ_pos]
  obtain ⟨j, k, hjk, hcos⟩ := hex_pair
  have hmid := hpair j k hjk
  have hrj_pos := hr_gt0 j
  have hrk_pos := hr_gt0 k
  have hrj_sq : r j ^ 2 = px j ^ 2 + py j ^ 2 := Real.sq_sqrt (le_of_lt (hr_pos j))
  have hrk_sq : r k ^ 2 = px k ^ 2 + py k ^ 2 := Real.sq_sqrt (le_of_lt (hr_pos k))
  have hdot_le : px j * px k + py j * py k ≤ -(1 / 2) * r j * r k := by
    have hrj0 : r j ≠ 0 := ne_of_gt hrj_pos
    have hrk0 : r k ≠ 0 := ne_of_gt hrk_pos
    have hmul : (ex j * ex k + ey j * ey k) * (r j * r k) ≤ (-1 / 2) * (r j * r k) :=
      mul_le_mul_of_nonneg_right hcos (mul_nonneg (le_of_lt hrj_pos) (le_of_lt hrk_pos))
    have hlhs : (ex j * ex k + ey j * ey k) * (r j * r k) = px j * px k + py j * py k := by
      dsimp [ex, ey]; field_simp [hrj0, hrk0]
    linarith
  have hcomb : ((px j + px k) / 2) ^ 2 + ((py j + py k) / 2) ^ 2 ≤
      (r j ^ 2 - r j * r k + r k ^ 2) / 4 := by
    linarith [show ((px j + px k) / 2) ^ 2 + ((py j + py k) / 2) ^ 2 =
      ((px j ^ 2 + py j ^ 2) + 2 * (px j * px k + py j * py k) + (px k ^ 2 + py k ^ 2)) / 4 by ring]
  have hmax : r j ^ 2 - r j * r k + r k ^ 2 ≤ 25 / 8 := by
    have hj_bd : r j ^ 2 ≤ 25 / 8 := hrj_sq.symm ▸ hp_bound j
    have hk_bd : r k ^ 2 ≤ 25 / 8 := hrk_sq.symm ▸ hp_bound k
    by_cases hjk_le : r j ≤ r k
    · have h1 : r j ^ 2 ≤ r j * r k := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hjk_le hrj_pos.le
      have h2 : r j ^ 2 - r j * r k ≤ 0 := sub_nonpos.mpr h1
      linarith
    · have hjk_le' : r k ≤ r j := le_of_not_ge hjk_le
      have h1 : r k ^ 2 ≤ r j * r k := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hjk_le' hrk_pos.le
      have h2 : r k ^ 2 - r j * r k ≤ 0 := sub_nonpos.mpr h1
      linarith
  linarith

end OMA.P_mo_509617

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509617.main) :=
  OMA.P_mo_509617.disproof_body
