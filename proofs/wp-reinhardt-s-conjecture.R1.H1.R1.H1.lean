import OMAReductions.R_wp_reinhardt_s_conjecture_R1_H1_R1
import Mathlib

-- Proof of wp-reinhardt-s-conjecture.R1.H1.R1.H1: Fedorov planar space-tiling polygons

/-!
Proof of `wp-reinhardt-s-conjecture.R1.H1.R1.H1`: Reinhardt conjecture for all centered planar
parallelograms `T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` and all centered affine-regular hexagons
`T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}` (`T : E ≃L[ℝ] E`).

Main steps:
1. By `GL(2, ℝ)` invariance `hgl2 T.symm`, `latticePackingDensity (T '' S) = latticePackingDensity S`
   for any `S : Set E`.
2. For the reference square `Q₀ = {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}`, the lattice basis
   `b₁ = (2, 0)`, `b₂ = (0, 2)` has `covol b₁ b₂ = 4`, packs `Q₀`, and `(volume Q₀).toReal = 4`,
   yielding `1 ≤ latticePackingDensity Q₀`.
3. For the reference affine-regular hexagon
   `H₀ = {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}`:
   * Lattice packing: the basis `b₁ = (2, -1)`, `b₂ = (1, 1)` has `covol b₁ b₂ = 3` and packs `H₀`
     because for `(m, n) ≠ (0, 0)` in `ℤ × ℤ`, `(2*m + n, -m + n)` cannot simultaneously satisfy
     `|2*m + n| ≤ 1`, `|-m + n| ≤ 1`, and `|m + 2*n| ≤ 1`.
   * Zero-integral 3-unit-square scissors area computation: decomposing `H₀ = S₁ ∪ S₂ ∪ Tp ∪ Tm`
     with null overlaps along the coordinate axes and reassembling `Tp` with the `(1, 1)`-translate
     of `Tm` into the unit square `S₃ = [0, 1]²` (with null overlap along `y 0 + y 1 = 1`) proves
     `volume H₀ = 3` and `(volume H₀).toReal = 3`, yielding `1 ≤ latticePackingDensity H₀`.
4. Combining with `smoothedOctagonDensity < 1` establishes
   `smoothedOctagonDensity ≤ latticePackingDensity K` in both cases.
-/

namespace FedorovPolygon

open MeasureTheory OMA.S_wp_reinhardt_s_conjecture

/-- Finite additivity of planar Lebesgue measure up to a null intersection. -/
private lemma volume_union_of_inter_zero {A B : Set E} (hB : MeasurableSet B)
    (hinter : volume (A ∩ B) = 0) :
    volume (A ∪ B) = volume A + volume B := by
  apply le_antisymm (measure_union_le A B)
  have hunion : (A \ B) ∪ B = A ∪ B := by
    ext x
    simp only [Set.mem_union, Set.mem_diff]
    tauto
  have hsplit : A = (A \ B) ∪ (A ∩ B) := by
    ext x
    simp only [Set.mem_union, Set.mem_diff, Set.mem_inter_iff]
    tauto
  rw [← hunion, measure_union disjoint_sdiff_self_left hB]
  have hA : volume A ≤ volume (A \ B) := by
    calc
      volume A = volume ((A \ B) ∪ (A ∩ B)) := congrArg volume hsplit
      _ ≤ volume (A \ B) + volume (A ∩ B) := measure_union_le _ _
      _ = volume (A \ B) := by rw [hinter, add_zero]
  exact add_le_add hA le_rfl

/-- Reference square `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` has lattice packing density at least `1`. -/
private lemma one_le_latticePackingDensity_square
    (hbdd : BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧
      Packs {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} b₁ b₂ ∧
      δ = (volume {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}).toReal / covol b₁ b₂}) :
    1 ≤ latticePackingDensity {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  let Q₀ : Set E := {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}
  let b₁ : E := (2 : ℝ) • EuclideanSpace.single 0 1
  let b₂ : E := (2 : ℝ) • EuclideanSpace.single 1 1
  have hcov4 : covol b₁ b₂ = 4 := by
    unfold covol
    simp [b₁, b₂]
    norm_num
  have hint_sub : interior Q₀ ⊆ {x : E | |x 0| < 1 ∧ |x 1| < 1} := by
    intro x hx
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨r, hr, hball⟩
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr
    have hδ_lt : δ < r := half_lt_self hr
    have hstep0p : x + δ • EuclideanSpace.single 0 (1 : ℝ) ∈ Q₀ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.norm_smul_single, abs_of_pos hδ_pos]
      exact hδ_lt
    have hstep0m : x + (-δ) • EuclideanSpace.single 0 (1 : ℝ) ∈ Q₀ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.norm_smul_single, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt
    have hstep1p : x + δ • EuclideanSpace.single 1 (1 : ℝ) ∈ Q₀ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.norm_smul_single, abs_of_pos hδ_pos]
      exact hδ_lt
    have hstep1m : x + (-δ) • EuclideanSpace.single 1 (1 : ℝ) ∈ Q₀ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.norm_smul_single, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt
    have h0p := (abs_le.mp hstep0p.1).2
    have h0m := (abs_le.mp hstep0m.1).1
    have h1p := (abs_le.mp hstep1p.2).2
    have h1m := (abs_le.mp hstep1m.2).1
    simp at h0p h0m h1p h1m
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hpack : Packs Q₀ b₁ b₂ := by
    rintro v ⟨m, n, rfl⟩ hv0
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.interior_image_add_right] at hy₂
    rcases hy₂ with ⟨z, hz, rfl⟩
    rcases hint_sub hy₁ with ⟨hy0, hy1⟩
    rcases hint_sub hz with ⟨hz0, hz1⟩
    rcases abs_lt.mp hy0 with ⟨hy0a, hy0b⟩
    rcases abs_lt.mp hy1 with ⟨hy1a, hy1b⟩
    rcases abs_lt.mp hz0 with ⟨hz0a, hz0b⟩
    rcases abs_lt.mp hz1 with ⟨hz1a, hz1b⟩
    simp [b₁, b₂] at hy0a hy0b hy1a hy1b
    have hm_zero : m = 0 := by
      have hm_lt1 : (-1 : ℝ) < (m : ℝ) := by linarith
      have hm_gt1 : (m : ℝ) < (1 : ℝ) := by linarith
      have hm_int1 : (-1 : ℤ) < m := by exact_mod_cast hm_lt1
      have hm_int2 : m < (1 : ℤ) := by exact_mod_cast hm_gt1
      omega
    have hn_zero : n = 0 := by
      have hn_lt1 : (-1 : ℝ) < (n : ℝ) := by linarith
      have hn_gt1 : (n : ℝ) < (1 : ℝ) := by linarith
      have hn_int1 : (-1 : ℤ) < n := by exact_mod_cast hn_lt1
      have hn_int2 : n < (1 : ℤ) := by exact_mod_cast hn_gt1
      omega
    apply hv0
    rw [hm_zero, hn_zero]
    simp
  have hQ_eq : Q₀ = {x : E | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} := by
    ext x
    simp [Q₀, Set.mem_Icc, abs_le]
  have hvolQ : (volume Q₀).toReal = 4 := by
    rw [hQ_eq, OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.volume_rect (-1) 1 (-1) 1,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  unfold latticePackingDensity
  refine le_csSup hbdd ⟨b₁, b₂, ?_, hpack, ?_⟩
  · rw [hcov4]
    norm_num
  · change 1 = (volume Q₀).toReal / covol b₁ b₂
    rw [hvolQ, hcov4]
    norm_num

/-- Zero-integral 3-unit-square scissors proof that the reference affine-regular hexagon
`{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}` has planar Lebesgue area `3`. -/
private lemma volume_hexagon_toReal :
    (volume {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}).toReal = 3 := by
  let H₀ : Set E := {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}
  let S₁ : Set E := {x : E | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 0}
  let S₂ : Set E := {x : E | x 0 ∈ Set.Icc (-1 : ℝ) 0 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
  let S₃ : Set E := {x : E | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
  let Tp : Set E := {x : E | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}
  let Tm : Set E := {x : E | x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ -1 ≤ x 0 + x 1}
  let Tm' : Set E := {y : E | y 0 ≤ 1 ∧ y 1 ≤ 1 ∧ 1 ≤ y 0 + y 1}
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  -- Measurability of the closed polygonal pieces
  have hmeas_S₂ : MeasurableSet S₂ :=
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet
  have hmeas_Tp : MeasurableSet Tp :=
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isClosed_le ((PiLp.continuous_apply 2 _ 0).add
          (PiLp.continuous_apply 2 _ 1)) continuous_const))).measurableSet
  have hmeas_Tm : MeasurableSet Tm :=
    ((isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      ((isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const).inter
        (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).add
          (PiLp.continuous_apply 2 _ 1))))).measurableSet
  have hmeas_Tm' : MeasurableSet Tm' :=
    ((isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      ((isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const).inter
        (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).add
          (PiLp.continuous_apply 2 _ 1))))).measurableSet
  -- Null coordinate cross L₀ = ({0} × [-1, 1]) ∪ ([-1, 1] × {0})
  let L₀ : Set E :=
    {x : E | x 0 ∈ Set.Icc (0 : ℝ) 0 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} ∪
    {x : E | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 0}
  have hvol_L₀ : volume L₀ = 0 := by
    apply nonpos_iff_eq_zero.mp
    calc
      volume L₀ ≤ volume {x : E | x 0 ∈ Set.Icc (0 : ℝ) 0 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} +
          volume {x : E | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 0} :=
        measure_union_le _ _
      _ = 0 := by
        rw [OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.volume_rect 0 0 (-1) 1,
          OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.volume_rect (-1) 1 0 0]
        simp
  -- Decomposition H₀ = ((S₁ ∪ S₂) ∪ Tp) ∪ Tm
  have hdecomp : H₀ = ((S₁ ∪ S₂) ∪ Tp) ∪ Tm := by
    ext x
    constructor
    · rintro ⟨hx0, hx1, hxs⟩
      rcases abs_le.mp hx0 with ⟨hx0a, hx0b⟩
      rcases abs_le.mp hx1 with ⟨hx1a, hx1b⟩
      rcases abs_le.mp hxs with ⟨hxsa, hxsb⟩
      by_cases h0 : 0 ≤ x 0
      · by_cases h1 : 0 ≤ x 1
        · exact Or.inl (Or.inr ⟨h0, h1, hxsb⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨⟨h0, hx0b⟩, ⟨hx1a, by linarith⟩⟩))
      · by_cases h1 : 0 ≤ x 1
        · exact Or.inl (Or.inl (Or.inr ⟨⟨hx0a, by linarith⟩, ⟨h1, hx1b⟩⟩))
        · exact Or.inr ⟨by linarith, by linarith, hxsa⟩
    · intro hx
      rcases hx with ((hS1 | hS2) | hTp) | hTm
      · rcases hS1 with ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
        exact ⟨abs_le.mpr ⟨by linarith, h0b⟩, abs_le.mpr ⟨h1a, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rcases hS2 with ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
        exact ⟨abs_le.mpr ⟨h0a, by linarith⟩, abs_le.mpr ⟨by linarith, h1b⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rcases hTp with ⟨h0, h1, hs⟩
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, hs⟩⟩
      · rcases hTm with ⟨h0, h1, hs⟩
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨hs, by linarith⟩⟩
  -- Null pairwise overlaps with L₀
  have hinter1 : volume (S₁ ∩ S₂) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hvol_L₀
    rcases hx with ⟨⟨⟨h0a, _⟩, ⟨_, _⟩⟩, ⟨⟨_, h0b⟩, ⟨h1a, h1b⟩⟩⟩
    exact Or.inl ⟨⟨h0a, h0b⟩, ⟨by linarith, h1b⟩⟩
  have hinter2 : volume ((S₁ ∪ S₂) ∩ Tp) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hvol_L₀
    rcases hx with ⟨⟨⟨h0a, h0b⟩, ⟨_, h1b⟩⟩ | ⟨⟨_, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨h0p, h1p, _⟩⟩
    · exact Or.inr ⟨⟨by linarith, h0b⟩, ⟨h1p, h1b⟩⟩
    · exact Or.inl ⟨⟨h0p, h0b⟩, ⟨by linarith, h1b⟩⟩
  have hinter3 : volume (((S₁ ∪ S₂) ∪ Tp) ∩ Tm) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hvol_L₀
    rcases hx with ⟨(⟨⟨h0a, _⟩, ⟨h1a, h1b⟩⟩ | ⟨⟨h0a, h0b⟩, ⟨h1a, _⟩⟩) | ⟨h0p, _, _⟩,
      ⟨h0m, h1m, _⟩⟩
    · exact Or.inl ⟨⟨h0a, h0m⟩, ⟨h1a, by linarith⟩⟩
    · exact Or.inr ⟨⟨h0a, by linarith⟩, ⟨h1a, h1m⟩⟩
    · exact Or.inl ⟨⟨h0p, h0m⟩, ⟨by linarith, by linarith⟩⟩
  -- Translate Tm by (1, 1) to Tm'
  have hshift_Tm : (fun x : E => x + (e₀ + e₁)) '' Tm = Tm' := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx0, hx1, hxs⟩, rfl⟩
      have hy0 : (x + (e₀ + e₁)) 0 = x 0 + 1 := by simp [e₀, e₁]
      have hy1 : (x + (e₀ + e₁)) 1 = x 1 + 1 := by simp [e₀, e₁]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hy0, hy1, hys⟩
      refine ⟨y - (e₀ + e₁), ?_, sub_add_cancel y (e₀ + e₁)⟩
      have hx0 : (y - (e₀ + e₁)) 0 = y 0 - 1 := by simp [e₀, e₁]
      have hx1 : (y - (e₀ + e₁)) 1 = y 1 - 1 := by simp [e₀, e₁]
      exact ⟨by linarith, by linarith, by linarith⟩
  have hvol_Tm_eq : volume Tm' = volume Tm := by
    rw [← hshift_Tm, OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.volume_image_add_right]
  -- Reassembly Tp ∪ Tm' = S₃
  have hunion_S₃ : Tp ∪ Tm' = S₃ := by
    ext y
    constructor
    · rintro (⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩)
      · exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩
      · exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h1⟩⟩
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
      by_cases hs : y 0 + y 1 ≤ 1
      · exact Or.inl ⟨h0a, h1a, hs⟩
      · exact Or.inr ⟨h0b, h1b, by linarith⟩
  -- Null diagonal overlap Tp ∩ Tm' via linear shear of [0, 1] × {0}
  have hinter_diag : volume (Tp ∩ Tm') = 0 := by
    let Z : Set E := {x : E | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 0}
    have hvol_Z : volume Z = 0 := by
      rw [OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.volume_rect 0 1 0 0]
      simp
    let M : E →ₗ[ℝ] E :=
      { toFun := fun x => x 0 • e₀ + (x 1 - x 0) • e₁
        map_add' := fun x y => by
          simp only [PiLp.add_apply, add_smul, sub_eq_add_neg, neg_add]
          abel
        map_smul' := fun c x => by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, sub_smul,
            mul_smul, smul_add, smul_sub] }
    have hvol_MZ : volume ((fun w : E => w + e₁) '' (M '' Z)) = 0 := by
      rw [OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.volume_image_add_right,
        Measure.addHaar_image_linearMap volume M Z, hvol_Z, mul_zero]
    refine measure_mono_null (fun y hy => ?_) hvol_MZ
    rcases hy with ⟨⟨h0a, _, hs_le⟩, ⟨h0b, _, hs_ge⟩⟩
    let z : E := y 0 • e₀
    have hz : z ∈ Z := by
      simp [Z, z, e₀, h0a, h0b]
    refine ⟨M z, ⟨z, hz, rfl⟩, ?_⟩
    ext i
    fin_cases i
    · simp [M, z, e₀, e₁]
    · simp [M, z, e₀, e₁]
      linarith
  -- Unit areas of S₁, S₂, S₃
  have hvol_S₁ : volume S₁ = 1 := by
    rw [OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.volume_rect 0 1 (-1) 0]
    norm_num
  have hvol_S₂ : volume S₂ = 1 := by
    rw [OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.volume_rect (-1) 0 0 1]
    norm_num
  have hvol_S₃ : volume S₃ = 1 := by
    rw [OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.volume_rect 0 1 0 1]
    norm_num
  have hvol_Tsum : volume Tp + volume Tm = 1 := by
    rw [← hvol_Tm_eq, ← volume_union_of_inter_zero hmeas_Tm' hinter_diag, hunion_S₃, hvol_S₃]
  have hvol_H₀ : volume H₀ = 3 := by
    rw [hdecomp, volume_union_of_inter_zero hmeas_Tm hinter3,
      volume_union_of_inter_zero hmeas_Tp hinter2,
      volume_union_of_inter_zero hmeas_S₂ hinter1,
      hvol_S₁, hvol_S₂, add_assoc (1 + 1), hvol_Tsum]
    norm_num
  change (volume H₀).toReal = 3
  rw [hvol_H₀]
  norm_num

/-- Reference affine-regular hexagon `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}` has
lattice packing density at least `1`. -/
private lemma one_le_latticePackingDensity_hexagon
    (hbdd : BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧
      Packs {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} b₁ b₂ ∧
      δ = (volume {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}).toReal / covol b₁ b₂}) :
    1 ≤ latticePackingDensity {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} := by
  let H₀ : Set E := {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  let b₁ : E := (2 : ℝ) • e₀ - e₁
  let b₂ : E := e₀ + e₁
  have hb₁0 : b₁ 0 = 2 := by simp [b₁, e₀, e₁]
  have hb₁1 : b₁ 1 = -1 := by simp [b₁, e₀, e₁]
  have hb₂0 : b₂ 0 = 1 := by simp [b₂, e₀, e₁]
  have hb₂1 : b₂ 1 = 1 := by simp [b₂, e₀, e₁]
  have hcov3 : covol b₁ b₂ = 3 := by
    unfold covol
    rw [hb₁0, hb₁1, hb₂0, hb₂1]
    norm_num
  have hint_sub : interior H₀ ⊆ {x : E | |x 0| < 1 ∧ |x 1| < 1 ∧ |x 0 + x 1| < 1} := by
    intro x hx
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨r, hr, hball⟩
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr
    have hδ_lt : δ < r := half_lt_self hr
    have hstep0p : x + δ • e₀ ∈ H₀ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.norm_smul_single, abs_of_pos hδ_pos]
      exact hδ_lt
    have hstep0m : x + (-δ) • e₀ ∈ H₀ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.norm_smul_single, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt
    have hstep1p : x + δ • e₁ ∈ H₀ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.norm_smul_single, abs_of_pos hδ_pos]
      exact hδ_lt
    have hstep1m : x + (-δ) • e₁ ∈ H₀ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.norm_smul_single, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt
    have h0p := (abs_le.mp hstep0p.1).2
    have h0m := (abs_le.mp hstep0m.1).1
    have hsp := (abs_le.mp hstep0p.2.2).2
    have hsm := (abs_le.mp hstep0m.2.2).1
    have h1p := (abs_le.mp hstep1p.2.1).2
    have h1m := (abs_le.mp hstep1m.2.1).1
    simp [e₀, e₁] at h0p h0m hsp hsm h1p h1m
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
      abs_lt.mpr ⟨by linarith, by linarith⟩,
      abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hpack : Packs H₀ b₁ b₂ := by
    rintro v ⟨m, n, rfl⟩ hv0
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.interior_image_add_right] at hy₂
    rcases hy₂ with ⟨z, hz, rfl⟩
    rcases hint_sub hy₁ with ⟨hy0, hy1, hys⟩
    rcases hint_sub hz with ⟨hz0, hz1, hzs⟩
    rcases abs_lt.mp hy0 with ⟨hy0a, hy0b⟩
    rcases abs_lt.mp hy1 with ⟨hy1a, hy1b⟩
    rcases abs_lt.mp hys with ⟨hysa, hysb⟩
    rcases abs_lt.mp hz0 with ⟨hz0a, hz0b⟩
    rcases abs_lt.mp hz1 with ⟨hz1a, hz1b⟩
    rcases abs_lt.mp hzs with ⟨hzsa, hzsb⟩
    dsimp only at hy0a hy0b hy1a hy1b hysa hysb
    have hv0_coord : ((m : ℝ) • b₁ + (n : ℝ) • b₂) 0 = 2 * (m : ℝ) + (n : ℝ) := by
      simp [hb₁0, hb₂0]
      ring
    have hv1_coord : ((m : ℝ) • b₁ + (n : ℝ) • b₂) 1 = -(m : ℝ) + (n : ℝ) := by
      simp [hb₁1, hb₂1]
    have hy0_eq : (z + ((m : ℝ) • b₁ + (n : ℝ) • b₂)) 0 = z 0 + (2 * (m : ℝ) + (n : ℝ)) := by
      rw [PiLp.add_apply, hv0_coord]
    have hy1_eq : (z + ((m : ℝ) • b₁ + (n : ℝ) • b₂)) 1 = z 1 + (-(m : ℝ) + (n : ℝ)) := by
      rw [PiLp.add_apply, hv1_coord]
    rw [hy0_eq] at hy0a hy0b hysa hysb
    rw [hy1_eq] at hy1a hy1b hysa hysb
    have hc1a : (-2 : ℤ) < 2 * m + n := by
      have hr : ((-2 : ℤ) : ℝ) < ((2 * m + n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hr
    have hc1b : 2 * m + n < (2 : ℤ) := by
      have hr : ((2 * m + n : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hr
    have hc2a : (-2 : ℤ) < -m + n := by
      have hr : ((-2 : ℤ) : ℝ) < ((-m + n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hr
    have hc2b : -m + n < (2 : ℤ) := by
      have hr : ((-m + n : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hr
    have hc3a : (-2 : ℤ) < m + 2 * n := by
      have hr : ((-2 : ℤ) : ℝ) < ((m + 2 * n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hr
    have hc3b : m + 2 * n < (2 : ℤ) := by
      have hr : ((m + 2 * n : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hr
    have hmn0 : m = 0 ∧ n = 0 := by omega
    apply hv0
    rw [hmn0.1, hmn0.2]
    simp
  unfold latticePackingDensity
  refine le_csSup hbdd ⟨b₁, b₂, ?_, hpack, ?_⟩
  · rw [hcov3]
    norm_num
  · change 1 = (volume H₀).toReal / covol b₁ b₂
    rw [volume_hexagon_toReal, hcov3]
    norm_num

theorem main : OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.H1 := by
  intro K hbounds hbdd_sq hbdd_hex hgl2 hfed
  rcases hfed with ⟨T, rfl⟩ | ⟨T, rfl⟩
  · have himg :
        T.symm '' (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}) =
          {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
      ext x
      simp
    have hdens_eq :
        latticePackingDensity (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}) =
          latticePackingDensity {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
      have hsymm := hgl2 T.symm
      rw [himg] at hsymm
      exact hsymm.symm
    rw [hdens_eq]
    exact hbounds.2.le.trans (one_le_latticePackingDensity_square hbdd_sq)
  · have himg :
        T.symm '' (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}) =
          {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} := by
      ext x
      simp
    have hdens_eq :
        latticePackingDensity (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}) =
          latticePackingDensity {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} := by
      have hsymm := hgl2 T.symm
      rw [himg] at hsymm
      exact hsymm.symm
    rw [hdens_eq]
    exact hbounds.2.le.trans (one_le_latticePackingDensity_hexagon hbdd_hex)

end FedorovPolygon

theorem OMA.solution : OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.H1 := FedorovPolygon.main
