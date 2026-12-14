import OMAStatements.S_mo_19944

/-!
# A rotationally invariant unshellable triangulation of a regular tetrahedron

The 27 vertices have integer barycentric coordinates summing to 60 before
normalization. The 108 tetrahedra form nine orbits under the 12 rotations.
Integer separating hyperplanes certify the pairwise face intersections.
The normalized determinant sum, applied to cones in four dimensions, proves
coverage. To exclude a shelling, count the faces containing a specified face
with alternating signs in a shelling prefix. A shelling adds a Boolean
interval of faces, whose contribution is nonnegative. For each possible last
tetrahedron a direct finite certificate gives a negative count in the
preceding complex.

Original question: https://mathoverflow.net/questions/19944
Registered statement: https://github.com/lefttosolve2/open-math-agents/pull/131847
Construction and proof: @jh005479-sudo.
-/

-- Component Cover
section
open Set MeasureTheory
open scoped ENNReal

namespace TetraVolume
abbrev P := Fin 4 → ℝ

/-- If the images of a compact convex body have disjoint interiors up to measure
zero and determinant weights summing to one, they cover the entire body. -/
theorem cover_of_det {n : ℕ} (K : Set P) (T : Fin n → P →ₗ[ℝ] P)
    (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (hin : ∀ i, T i '' K ⊆ K)
    (hd : Pairwise (fun i j => AEDisjoint volume (T i '' K) (T j '' K)))
    (hs : ∑ i, |LinearMap.det (T i)| = 1) : (⋃ i, T i '' K) = K := by
  classical
  let U := ⋃ i, T i '' K
  have hc' (i : Fin n) : IsCompact (T i '' K) := hc.image (T i).continuous_of_finiteDimensional
  have hu : IsClosed U := isClosed_iUnion_of_finite (fun i => (hc' i).isClosed)
  have hsub : U ⊆ K := iUnion_subset hin
  have heq : volume U = volume K := by
    calc
      volume U = ∑ i, volume (T i '' K) := by
        rw [show U = _ from rfl, measure_iUnion₀ hd (fun i => (hc' i).isClosed.measurableSet.nullMeasurableSet), tsum_fintype]
      _ = (∑ i, ENNReal.ofReal |LinearMap.det (T i)|) * volume K := by
        simp only [Measure.addHaar_image_linearMap, Finset.sum_mul]
      _ = volume K := by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), hs]; simp
  have hzero : volume (K \ U) = 0 := by
    have hf : volume U ≠ ⊤ := heq.trans_ne hc.measure_lt_top.ne
    rw [measure_sdiff hsub hu.measurableSet.nullMeasurableSet hf, heq, tsub_self]
  have hint : interior K ⊆ U := by
    intro x hx
    by_contra h
    have hpos := (isOpen_interior.sdiff hu).measure_pos (μ := volume) (show (interior K \ U).Nonempty from ⟨x, hx, h⟩)
    have hsmall : interior K \ U ⊆ K \ U := fun _ hy => ⟨interior_subset hy.1,hy.2⟩
    exact hpos.ne' (measure_mono_null hsmall hzero)
  have hcl := closure_minimal hint hu
  rw [hv.closure_interior_eq_closure_of_nonempty_interior hi, hc.isClosed.closure_eq] at hcl
  exact Subset.antisymm hsub hcl

end TetraVolume
end

-- Component Slice
section
open Set MeasureTheory
open scoped Matrix ENNReal

namespace TetraVolume

def base : Set P := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

private theorem base_closed : IsClosed base := by
  have H : base = (⋂ k : Fin 4, {x : P | 0 ≤ x k}) ∩ {x : P | ∑ k, x k ≤ 1} := by
    ext x
    simp [base]
  rw [H]
  exact (isClosed_iInter (fun k => isClosed_le continuous_const (continuous_apply k))).inter
    (isClosed_le (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)

theorem base_compact : IsCompact base := by
  refine isCompact_Icc.of_isClosed_subset base_closed (show base ⊆ Icc (0:P) 1 from ?_)
  intro x hx
  exact ⟨hx.1, fun k => (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ k)).trans hx.2⟩

theorem base_convex : Convex ℝ base := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  change ∑ j, (a*x j + b*y j) ≤ 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2), mul_nonneg hb (sub_nonneg.mpr hy.2)]

theorem base_interior : (interior base).Nonempty := by
  let U : Set P := (⋂ k : Fin 4, {x : P | 0 < x k}) ∩ {x : P | ∑ k, x k < 1}
  have ho : IsOpen U := (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
    (continuous_apply k)).inter (isOpen_lt (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  have hu : U ⊆ base := by
    intro x hx
    exact ⟨fun j => le_of_lt (mem_iInter.mp hx.1 j), le_of_lt hx.2⟩
  apply (show U.Nonempty from ?_).mono (interior_maximal hu ho)
  refine ⟨fun _ => 1/8, ?_⟩
  norm_num [U, Fin.sum_univ_four]

abbrev mat (v : Fin 4 → P) : Matrix (Fin 4) (Fin 4) ℝ := fun j k => v k j

theorem sum_map (v : Fin 4 → P) (h : ∀ j, v j ∈ stdSimplex ℝ (Fin 4)) (a : P) :
    ∑ k, ((mat v).toLin' a) k = ∑ k, a k := by
  change ∑ k, (∑ l, v l k * a l) = _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, (fun j => (h j).2), one_mul]

theorem base_image (v : Fin 4 → P) (h : ∀ j, v j ∈ stdSimplex ℝ (Fin 4)) :
    (mat v).toLin' '' base ⊆ base := by
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨?_, (sum_map v h a).le.trans ha.2⟩
  intro j
  change 0 ≤ ∑ k, v k j * a k
  exact Finset.sum_nonneg (fun k _ => mul_nonneg ((h k).1 j) (ha.1 k))

theorem slice_image (v : Fin 4 → P) :
    (mat v).toLin' '' stdSimplex ℝ (Fin 4) = convexHull ℝ (range v) := by
  rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← range_comp]
  congr 2
  funext i
  change (mat v).mulVec (Pi.single i 1) = v i
  rw [Matrix.mulVec_single_one]
  rfl

theorem cover_slice {n : ℕ} (v : Fin n → Fin 4 → P) (h : ∀ i j, v i j ∈ stdSimplex ℝ (Fin 4))
    (hd : Pairwise (fun i j => AEDisjoint volume ((mat (v i)).toLin' '' base) ((mat (v j)).toLin' '' base)))
    (hs : ∑ i, |(mat (v i)).det| = 1) :
    (⋃ i, convexHull ℝ (range (v i))) = stdSimplex ℝ (Fin 4) := by
  apply Subset.antisymm
  · exact iUnion_subset fun i => convexHull_min (range_subset_iff.mpr (h i)) (convex_stdSimplex _ _)
  · intro x hx
    have hb : x ∈ base := ⟨hx.1,hx.2.le⟩
    have H := cover_of_det base (fun i => (mat (v i)).toLin') base_compact base_convex
      base_interior (fun i => base_image _ (h i)) hd (by simpa only [LinearMap.det_toLin'] using hs)
    rw [← H] at hb
    obtain ⟨i,a,ha,he⟩ := mem_iUnion.mp hb
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [← slice_image]
    exact ⟨a, ⟨ha.1, (sum_map _ (h i) a).symm.trans (he ▸ hx.2)⟩, he⟩

end TetraVolume
end

-- Component Data
section
namespace SymmetricTetra

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
abbrev Vertex := Fin 27
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
abbrev Index := Fin 108
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
abbrev Point := OMA.S_mo_19944.Point

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vertexRows : Array (Fin 4 → ℤ) := #[
  ![0, 0, 0, 60],
  ![0, 0, 30, 30],
  ![0, 0, 60, 0],
  ![0, 3, 9, 48],
  ![0, 9, 48, 3],
  ![0, 20, 20, 20],
  ![0, 30, 0, 30],
  ![0, 30, 30, 0],
  ![0, 48, 3, 9],
  ![0, 60, 0, 0],
  ![3, 0, 48, 9],
  ![3, 9, 0, 48],
  ![3, 48, 9, 0],
  ![9, 0, 3, 48],
  ![9, 3, 48, 0],
  ![9, 48, 0, 3],
  ![15, 15, 15, 15],
  ![20, 0, 20, 20],
  ![20, 20, 0, 20],
  ![20, 20, 20, 0],
  ![30, 0, 0, 30],
  ![30, 0, 30, 0],
  ![30, 30, 0, 0],
  ![48, 0, 9, 3],
  ![48, 3, 0, 9],
  ![48, 9, 3, 0],
  ![60, 0, 0, 0]
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def coord (v : Vertex) : Fin 4 → ℤ := vertexRows[v.val]!

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def point (v : Vertex) : Point := fun j => (coord v j : ℝ) / 60

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def tetraRows : Array (Fin 4 → Vertex) := #[
  ![0, 1, 3, 14],
  ![0, 1, 14, 17],
  ![0, 3, 5, 11],
  ![0, 3, 11, 16],
  ![0, 3, 13, 16],
  ![0, 3, 13, 17],
  ![0, 3, 14, 17],
  ![0, 5, 6, 12],
  ![0, 5, 11, 12],
  ![0, 6, 11, 12],
  ![0, 11, 13, 16],
  ![0, 11, 13, 18],
  ![0, 13, 18, 25],
  ![0, 13, 20, 25],
  ![0, 18, 20, 25],
  ![1, 2, 5, 11],
  ![1, 2, 10, 11],
  ![1, 3, 5, 11],
  ![1, 3, 11, 16],
  ![1, 3, 14, 16],
  ![1, 10, 11, 16],
  ![1, 10, 14, 16],
  ![1, 10, 14, 17],
  ![2, 4, 5, 10],
  ![2, 4, 7, 15],
  ![2, 4, 10, 16],
  ![2, 4, 14, 16],
  ![2, 4, 14, 19],
  ![2, 4, 15, 19],
  ![2, 5, 10, 11],
  ![2, 7, 15, 19],
  ![2, 10, 14, 16],
  ![2, 10, 14, 17],
  ![2, 14, 17, 24],
  ![2, 14, 21, 24],
  ![2, 17, 21, 24],
  ![3, 13, 16, 20],
  ![3, 13, 17, 20],
  ![3, 14, 16, 17],
  ![3, 16, 17, 24],
  ![3, 16, 20, 24],
  ![3, 17, 20, 26],
  ![3, 17, 24, 26],
  ![3, 20, 24, 26],
  ![4, 5, 7, 10],
  ![4, 7, 10, 16],
  ![4, 7, 15, 16],
  ![4, 14, 16, 21],
  ![4, 14, 19, 21],
  ![4, 15, 16, 19],
  ![4, 16, 19, 23],
  ![4, 16, 21, 23],
  ![4, 19, 21, 26],
  ![4, 19, 23, 26],
  ![4, 21, 23, 26],
  ![5, 6, 8, 12],
  ![5, 7, 9, 10],
  ![5, 8, 9, 12],
  ![5, 9, 10, 12],
  ![5, 10, 11, 16],
  ![5, 10, 12, 16],
  ![5, 11, 12, 16],
  ![6, 8, 9, 13],
  ![6, 8, 12, 16],
  ![6, 8, 13, 16],
  ![6, 9, 13, 18],
  ![6, 11, 12, 16],
  ![6, 11, 13, 16],
  ![6, 11, 13, 18],
  ![7, 9, 10, 12],
  ![7, 10, 12, 16],
  ![7, 12, 15, 16],
  ![7, 12, 15, 19],
  ![8, 9, 12, 16],
  ![8, 9, 13, 18],
  ![8, 9, 15, 16],
  ![8, 9, 15, 18],
  ![8, 13, 16, 18],
  ![8, 15, 16, 22],
  ![8, 15, 18, 22],
  ![8, 16, 18, 25],
  ![8, 16, 22, 25],
  ![8, 18, 22, 26],
  ![8, 18, 25, 26],
  ![8, 22, 25, 26],
  ![9, 12, 15, 16],
  ![9, 12, 15, 19],
  ![9, 15, 19, 23],
  ![9, 15, 22, 23],
  ![9, 19, 22, 23],
  ![13, 16, 18, 25],
  ![13, 16, 20, 25],
  ![14, 16, 17, 24],
  ![14, 16, 21, 24],
  ![15, 16, 19, 23],
  ![15, 16, 22, 23],
  ![16, 20, 24, 25],
  ![16, 21, 23, 24],
  ![16, 22, 23, 25],
  ![16, 23, 24, 26],
  ![16, 23, 25, 26],
  ![16, 24, 25, 26],
  ![17, 21, 23, 24],
  ![17, 23, 24, 26],
  ![18, 20, 24, 25],
  ![18, 24, 25, 26],
  ![19, 22, 23, 25],
  ![19, 23, 25, 26]
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def tetra (i : Index) : Fin 4 → Vertex := tetraRows[i.val]!

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def abstractCell (i : Index) : Finset Vertex := Finset.univ.image (tetra i)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def cell (i : Index) : Finset Point := by
  classical
  exact Finset.univ.image (fun k => point (tetra i k))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def facets : Finset (Finset Point) := by
  classical
  exact Finset.univ.image cell

end SymmetricTetra
end

-- Component Facts
section
namespace SymmetricTetra


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vertexKey (v : Fin 4 → ℤ) : ℕ :=
  (v 0 + 61 * v 1 + 3721 * v 2).toNat

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def decodeVertex : ℕ → ℕ
  | 0 => 0
  | 111630 => 1
  | 223260 => 2
  | 33672 => 3
  | 179157 => 4
  | 75640 => 5
  | 1830 => 6
  | 113460 => 7
  | 14091 => 8
  | 3660 => 9
  | 178611 => 10
  | 552 => 11
  | 36420 => 12
  | 11172 => 13
  | 178800 => 14
  | 2937 => 15
  | 56745 => 16
  | 74440 => 17
  | 1240 => 18
  | 75660 => 19
  | 30 => 20
  | 111660 => 21
  | 1860 => 22
  | 33537 => 23
  | 231 => 24
  | 11760 => 25
  | 60 => 26
  | _ => 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem decode_vertex (i : Vertex) : decodeVertex (vertexKey (coord i)) = i.val := by
  revert i
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem point_injective : Function.Injective point := by
  intro i j h
  have he : coord i = coord j := by
    funext k
    have eq' := congrFun h k
    change (coord i k : ℝ) / 60 = (coord j k : ℝ) / 60 at eq'
    exact_mod_cast (by linarith : (coord i k : ℝ) = (coord j k : ℝ))
  apply Fin.ext
  rw [← decode_vertex i, ← decode_vertex j, he]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cell_eq (i : Index) : cell i = (abstractCell i).image point := by
  classical
  simp [cell, abstractCell, Finset.image_image, Function.comp_def]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem abstractCell_card (i : Index) : (abstractCell i).card = 4 := by
  revert i
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def faceKey (s : Finset Vertex) : ℕ := ∑ v ∈ s, 2 ^ v.val

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def decodeCell : ℕ → ℕ
  | 16395 => 0
  | 147459 => 1
  | 2089 => 2
  | 67593 => 3
  | 73737 => 4
  | 139273 => 5
  | 147465 => 6
  | 4193 => 7
  | 6177 => 8
  | 6209 => 9
  | 75777 => 10
  | 272385 => 11
  | 33824769 => 12
  | 34611201 => 13
  | 34865153 => 14
  | 2086 => 15
  | 3078 => 16
  | 2090 => 17
  | 67594 => 18
  | 81930 => 19
  | 68610 => 20
  | 82946 => 21
  | 148482 => 22
  | 1076 => 23
  | 32916 => 24
  | 66580 => 25
  | 81940 => 26
  | 540692 => 27
  | 557076 => 28
  | 3108 => 29
  | 557188 => 30
  | 82948 => 31
  | 148484 => 32
  | 16924676 => 33
  | 18890756 => 34
  | 19005444 => 35
  | 1122312 => 36
  | 1187848 => 37
  | 213000 => 38
  | 16973832 => 39
  | 17891336 => 40
  | 68288520 => 41
  | 84017160 => 42
  | 84934664 => 43
  | 1200 => 44
  | 66704 => 45
  | 98448 => 46
  | 2179088 => 47
  | 2637840 => 48
  | 622608 => 49
  | 8978448 => 50
  | 10551312 => 51
  | 69730320 => 52
  | 76021776 => 53
  | 77594640 => 54
  | 4448 => 55
  | 1696 => 56
  | 4896 => 57
  | 5664 => 58
  | 68640 => 59
  | 70688 => 60
  | 71712 => 61
  | 9024 => 62
  | 69952 => 63
  | 74048 => 64
  | 270912 => 65
  | 71744 => 66
  | 75840 => 67
  | 272448 => 68
  | 5760 => 69
  | 70784 => 70
  | 102528 => 71
  | 561280 => 72
  | 70400 => 73
  | 271104 => 74
  | 99072 => 75
  | 295680 => 76
  | 336128 => 77
  | 4292864 => 78
  | 4489472 => 79
  | 33882368 => 80
  | 37814528 => 81
  | 71565568 => 82
  | 100925696 => 83
  | 104857856 => 84
  | 102912 => 85
  | 561664 => 86
  | 8946176 => 87
  | 12616192 => 88
  | 13107712 => 89
  | 33890304 => 90
  | 34676736 => 91
  | 16990208 => 92
  | 18956288 => 93
  | 9011200 => 94
  | 12681216 => 95
  | 51445760 => 96
  | 27328512 => 97
  | 46202880 => 98
  | 92340224 => 99
  | 109117440 => 100
  | 117506048 => 101
  | 27394048 => 102
  | 92405760 => 103
  | 51642368 => 104
  | 117702656 => 105
  | 46661632 => 106
  | 109576192 => 107
  | _ => 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem decode_cell (i : Index) : decodeCell (faceKey (abstractCell i)) = i.val := by
  revert i
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem abstractCell_injective : Function.Injective abstractCell := by
  intro i j h
  apply Fin.ext
  rw [← decode_cell i, ← decode_cell j, h]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cell_injective : Function.Injective cell := by
  intro i j h
  exact abstractCell_injective ((Finset.image_injective point_injective) (by simpa only [cell_eq] using h))

end SymmetricTetra
end

-- Component DetCore
section
open Set
namespace SymmetricTetra

abbrev raw (i : Index) : Matrix (Fin 4) (Fin 4) ℤ := fun j k => coord (tetra i k) j
noncomputable abbrev vertices (i : Index) (k : Fin 4) := point (tetra i k)

private def minor3 (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
  - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
  + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0
def det4 (A : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) * A 0 j * minor3 (A.submatrix Fin.succ j.succAbove)

theorem det4_eq (A : Matrix (Fin 4) (Fin 4) ℤ) : A.det = det4 A := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, det4, minor3]

theorem normal_det (i : Index) :
    (TetraVolume.mat (vertices i)).det = (1/60:ℝ)^4 * ((raw i).det : ℝ) := by
  have hm : TetraVolume.mat (vertices i) = (1/60:ℝ) • ((raw i).map fun x : ℤ => (x:ℝ)) := by
    ext j k
    change (coord (tetra i k) j : ℝ) / 60 = (1/60) * (coord (tetra i k) j : ℝ)
    ring
  rw [hm, Matrix.det_smul, ← Int.cast_det]
  rfl


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem pos_coords : ∀ (v : Vertex) (k : Fin 4), 0 ≤ coord v k := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem sum_coords : ∀ (v : Vertex), ∑ k, coord v k = 60 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem point_std (v : Vertex) : point v ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun k => div_nonneg (by exact_mod_cast pos_coords v k) (by norm_num), ?_⟩
  change ∑ j, (coord v j : ℝ) / 60 = 1
  rw [← Finset.sum_div, ← Int.cast_sum, sum_coords]
  norm_num


end SymmetricTetra
end

-- Component Det
section
namespace SymmetricTetra
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def determinants : Array ℤ := #[48600, 108000, 21600, 56700, -56700, 21600, -108000, 108000, -108000, 48600, 56700, -21600, 108000, -48600, 108000, 108000, -48600, -70200, -40500, 40500, 40500, -40500, 70200, 21600, -48600, 56700, -56700, 21600, -108000, -108000, 108000, 56700, -21600, 108000, -48600, 108000, -40500, 70200, 585900, -585900, 40500, -108000, 108000, -48600, -70200, 40500, -40500, -40500, 70200, 585900, -585900, 40500, -108000, 108000, -48600, -70200, 108000, -21600, -108000, -585900, 585900, -585900, 48600, -40500, 40500, -108000, 40500, -40500, 70200, 48600, -40500, -40500, 70200, -56700, 108000, 56700, -21600, 585900, -40500, 70200, -585900, 40500, -108000, 108000, -48600, 56700, -21600, 108000, -48600, 108000, 585900, -40500, 585900, -40500, 585900, -40500, 40500, 40500, -40500, -56700, 56700, -56700, -70200, 21600, -70200, 21600, 70200, -21600]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def valueAt (i : Index) : ℤ := determinants[i.val]!
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def values (i : Index) : det4 (raw i) = valueAt i := by
  fin_cases i <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def sum_table : ∑ i : Index, |valueAt i| = 60^4 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def value_ne : ∀ (i : Index), valueAt i ≠ 0 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem determinant_sum : ∑ i : Index, |(TetraVolume.mat (vertices i)).det| = 1 := by
  simp_rw [normal_det, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (1/60:ℝ)^4 by positivity), ← Int.cast_abs]
  rw [← Finset.mul_sum, ← Int.cast_sum]
  simp_rw [det4_eq, values]
  rw [sum_table]
  norm_num

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def positive_cell_det (i : Index) : (TetraVolume.mat (vertices i)).det ≠ 0 := by
  rw [normal_det]
  apply mul_ne_zero (by norm_num)
  have h : (raw i).det ≠ 0 := by rw [det4_eq, values]; exact value_ne i
  exact_mod_cast h

end SymmetricTetra
end

-- Component Separating
section
open Set MeasureTheory
namespace TetraVolume
private theorem lin_sum (v : Fin 4 → P) (w : P) :
    (mat v).toLin' w = ∑ k, w k • v k := by
  ext j
  change ∑ k, v k j * w k = _
  simp [Finset.sum_apply, mul_comm]

theorem null_intersection (v u : Fin 4 → P) (L : P →ₗ[ℝ] ℝ) (hL : L ≠ 0)
    (hv : ∀ k, L (v k) ≤ 0) (hu : ∀ k, 0 ≤ L (u k)) :
    AEDisjoint volume ((mat v).toLin' '' base) ((mat u).toLin' '' base) := by
  apply measure_mono_null _ (Measure.addHaar_submodule volume (LinearMap.ker L) (mt LinearMap.ker_eq_top.mp hL))
  rintro x ⟨⟨a,ha,he⟩,⟨b,hb,hf⟩⟩
  change L x = 0
  apply le_antisymm
  · rw [← he, lin_sum, map_sum]
    simp only [LinearMap.map_smul, smul_eq_mul]
    exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (ha.1 k) (hv k)
  · rw [← hf, lin_sum, map_sum]
    simp only [LinearMap.map_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hb.1 k) (hu k)

end TetraVolume
end

-- Component CellCover
section
open Set MeasureTheory
namespace SymmetricTetra

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem cell_range (i : Index) : (cell i : Set Point) = range (vertices i) := by
  classical
  ext x
  simp [cell, vertices, Set.mem_range]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem cell_independent (i : Index) : AffineIndependent ℝ (fun x : cell i => x.val) := by
  have h : LinearIndependent ℝ (vertices i) := Matrix.linearIndependent_cols_of_det_ne_zero (positive_cell_det i)
  change AffineIndependent ℝ (fun x : (cell i : Set Point) => x.val)
  rw [cell_range]
  exact h.affineIndependent.range

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem coverWithSeparation
    (sep : ∀ i j : Index, i ≠ j → ∃ L : Point →ₗ[ℝ] ℝ,
      (∀ v ∈ abstractCell i, if v ∈ abstractCell j then L (point v) = 0 else L (point v) < 0) ∧
      (∀ v ∈ abstractCell j, if v ∈ abstractCell i then L (point v) = 0 else 0 < L (point v))) :
    (⋃ s ∈ facets, convexHull ℝ (s : Set Point)) = stdSimplex ℝ (Fin 4) := by
  classical
  have hmem (i : Index) (k : Fin 4) : tetra i k ∈ abstractCell i :=
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hd : Pairwise (fun i j : Index =>
      AEDisjoint volume ((TetraVolume.mat (vertices i)).toLin' '' TetraVolume.base)
        ((TetraVolume.mat (vertices j)).toLin' '' TetraVolume.base)) := by
    intro i j hij
    obtain ⟨L, hi, hj⟩ := sep i j hij
    have hns : ¬ abstractCell i ⊆ abstractCell j := by
      intro hs
      apply hij
      apply abstractCell_injective
      apply Finset.eq_of_subset_of_card_le hs
      simp [abstractCell_card]
    obtain ⟨v,hvi,hvj⟩ := Finset.not_subset.mp hns
    have hneg := hi v hvi
    have hn : L (point v) < 0 := by simpa only [if_neg hvj] using hneg
    have hL : L ≠ 0 := by
      intro he
      simp [he] at hn
    apply TetraVolume.null_intersection _ _ L hL
    · intro k
      have h := hi _ (hmem i k)
      split at h <;> exact h.le
    · intro k
      have h := hj _ (hmem j k)
      split at h
      · exact h.ge
      · exact h.le
  have he := TetraVolume.cover_slice vertices (fun i j => point_std _) hd determinant_sum
  rw [← he]
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨i,cell_range i ▸ hx⟩
  · rintro ⟨i,hi⟩
    exact ⟨cell i,Finset.mem_image_of_mem _ (Finset.mem_univ i), (cell_range i).symm ▸ hi⟩

end SymmetricTetra
end

-- Component CheckBlocks
section
namespace SymmetricTetra
theorem blocks108 {P : Fin 108 → Prop}
    (h : ∀ b : Fin 12, ∀ j : Fin 9, P ⟨9*b.val+j.val, by omega⟩) (i : Fin 108) : P i := by
  let b : Fin 12 := ⟨i.val/9, by omega⟩
  let k : Fin 9 := ⟨i.val%9, by omega⟩
  have e : (⟨9*b.val+k.val,by omega⟩ : Fin 108) = i := by apply Fin.ext; dsimp [b,k]; omega
  exact e ▸ h b k
end SymmetricTetra
end

-- Component RotTables
section
open Set
namespace SymmetricTetra
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def permRows : Array (Array (Fin 4)) := #[
  #[0, 1, 2, 3],
  #[0, 2, 3, 1],
  #[0, 3, 1, 2],
  #[1, 0, 3, 2],
  #[1, 2, 0, 3],
  #[1, 3, 2, 0],
  #[2, 0, 1, 3],
  #[2, 1, 3, 0],
  #[2, 3, 0, 1],
  #[3, 0, 2, 1],
  #[3, 1, 0, 2],
  #[3, 2, 1, 0]
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def perm (a : Fin 12) (k : Fin 4) : Fin 4 := (permRows[a.val]!)[k.val]!

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vActRows : Array (Array (Fin 27)) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
  #[2, 7, 9, 4, 8, 5, 1, 6, 3, 0, 12, 10, 11, 14, 15, 13, 16, 19, 17, 18, 21, 22, 20, 25, 23, 24, 26],
  #[9, 6, 0, 8, 3, 5, 7, 1, 4, 2, 11, 12, 10, 15, 13, 14, 16, 18, 19, 17, 22, 20, 21, 24, 25, 23, 26],
  #[2, 1, 0, 10, 13, 17, 21, 20, 23, 26, 3, 14, 24, 4, 11, 25, 16, 5, 19, 18, 7, 6, 22, 8, 12, 15, 9],
  #[0, 6, 9, 11, 15, 18, 20, 22, 24, 26, 8, 13, 25, 3, 12, 23, 16, 5, 17, 19, 1, 7, 21, 4, 10, 14, 2],
  #[9, 7, 2, 12, 14, 19, 22, 21, 25, 26, 4, 15, 23, 8, 10, 24, 16, 5, 18, 17, 6, 1, 20, 3, 11, 13, 0],
  #[0, 20, 26, 13, 23, 17, 1, 21, 10, 2, 24, 3, 14, 11, 25, 4, 16, 18, 5, 19, 6, 22, 7, 15, 8, 12, 9],
  #[2, 21, 26, 14, 25, 19, 7, 22, 12, 9, 23, 4, 15, 10, 24, 8, 16, 17, 5, 18, 1, 20, 6, 13, 3, 11, 0],
  #[9, 22, 26, 15, 24, 18, 6, 20, 11, 0, 25, 8, 13, 12, 23, 3, 16, 19, 5, 17, 7, 21, 1, 14, 4, 10, 2],
  #[26, 21, 2, 23, 10, 17, 20, 1, 13, 0, 14, 24, 3, 25, 4, 11, 16, 19, 18, 5, 22, 7, 6, 12, 15, 8, 9],
  #[26, 20, 0, 24, 11, 18, 22, 6, 15, 9, 13, 25, 8, 23, 3, 12, 16, 17, 19, 5, 21, 1, 7, 10, 14, 4, 2],
  #[26, 22, 9, 25, 12, 19, 21, 7, 14, 2, 15, 23, 4, 24, 8, 10, 16, 18, 17, 5, 20, 6, 1, 11, 13, 3, 0]
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def vAct (a : Fin 12) (k : Fin 27) : Fin 27 := (vActRows[a.val]!)[k.val]!

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fActRows : Array (Array (Fin 108)) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107],
  #[24, 30, 23, 25, 26, 27, 28, 15, 29, 16, 31, 32, 33, 34, 35, 56, 69, 44, 45, 46, 70, 71, 72, 57, 62, 73, 75, 76, 74, 58, 65, 85, 86, 87, 88, 89, 47, 48, 49, 50, 51, 52, 53, 54, 55, 63, 64, 78, 79, 77, 80, 81, 82, 83, 84, 17, 7, 2, 8, 60, 61, 59, 0, 18, 19, 1, 20, 21, 22, 9, 66, 67, 68, 3, 6, 4, 5, 38, 36, 37, 39, 40, 41, 42, 43, 10, 11, 12, 13, 14, 92, 93, 94, 95, 90, 91, 97, 98, 96, 100, 101, 99, 106, 107, 102, 103, 104, 105],
  #[62, 65, 57, 73, 75, 76, 74, 56, 58, 69, 85, 86, 87, 88, 89, 7, 9, 55, 63, 64, 66, 67, 68, 2, 0, 3, 4, 5, 6, 8, 1, 10, 11, 12, 13, 14, 78, 79, 77, 80, 81, 82, 83, 84, 17, 18, 19, 36, 37, 38, 39, 40, 41, 42, 43, 44, 15, 23, 29, 61, 59, 60, 24, 45, 46, 30, 70, 71, 72, 16, 20, 21, 22, 25, 28, 26, 27, 49, 47, 48, 50, 51, 52, 53, 54, 31, 32, 33, 34, 35, 94, 95, 90, 91, 92, 93, 98, 96, 97, 101, 99, 100, 104, 105, 106, 107, 102, 103],
  #[16, 15, 32, 31, 25, 23, 29, 35, 33, 34, 26, 27, 28, 24, 30, 1, 0, 22, 21, 20, 19, 18, 17, 5, 13, 4, 10, 11, 12, 6, 14, 3, 2, 8, 9, 7, 45, 44, 59, 60, 70, 56, 58, 69, 37, 36, 91, 67, 68, 90, 77, 64, 65, 74, 62, 102, 41, 103, 42, 38, 39, 92, 54, 97, 51, 52, 93, 47, 48, 43, 40, 96, 104, 99, 53, 100, 107, 50, 98, 106, 94, 95, 89, 87, 88, 101, 105, 83, 84, 82, 49, 46, 61, 66, 80, 81, 71, 63, 78, 73, 75, 85, 55, 57, 72, 86, 79, 76],
  #[9, 7, 11, 10, 3, 2, 8, 14, 12, 13, 4, 5, 6, 0, 1, 65, 62, 68, 67, 66, 64, 63, 55, 76, 88, 75, 85, 86, 87, 74, 89, 73, 57, 58, 69, 56, 18, 17, 61, 59, 20, 15, 29, 16, 79, 78, 95, 71, 72, 94, 49, 46, 30, 28, 24, 104, 82, 105, 83, 77, 80, 90, 43, 96, 40, 41, 91, 36, 37, 84, 81, 98, 106, 101, 42, 99, 103, 39, 97, 102, 92, 93, 35, 33, 34, 100, 107, 53, 54, 52, 38, 19, 60, 70, 50, 51, 21, 45, 47, 25, 26, 31, 44, 23, 22, 32, 48, 27],
  #[69, 56, 86, 85, 73, 57, 58, 89, 87, 88, 75, 76, 74, 62, 65, 30, 24, 72, 71, 70, 46, 45, 44, 27, 34, 26, 31, 32, 33, 28, 35, 25, 23, 29, 16, 15, 63, 55, 60, 61, 66, 7, 8, 9, 48, 47, 93, 21, 22, 92, 38, 19, 1, 6, 0, 106, 52, 107, 53, 49, 50, 94, 84, 98, 81, 82, 95, 78, 79, 54, 51, 97, 102, 100, 83, 101, 105, 80, 96, 104, 90, 91, 14, 12, 13, 99, 103, 42, 43, 41, 77, 64, 59, 20, 39, 40, 67, 18, 36, 3, 4, 10, 17, 2, 68, 11, 37, 5],
  #[13, 14, 5, 4, 10, 11, 12, 1, 6, 0, 3, 2, 8, 9, 7, 41, 43, 37, 36, 91, 40, 96, 104, 103, 54, 99, 100, 107, 53, 42, 52, 101, 105, 83, 84, 82, 67, 68, 90, 77, 64, 65, 74, 62, 102, 97, 51, 98, 106, 50, 94, 95, 89, 87, 88, 22, 35, 32, 33, 39, 92, 38, 16, 21, 20, 15, 19, 18, 17, 34, 93, 47, 48, 31, 29, 25, 23, 59, 45, 44, 60, 70, 56, 58, 69, 26, 27, 28, 24, 30, 61, 66, 80, 81, 49, 46, 63, 78, 71, 75, 85, 73, 79, 76, 55, 57, 72, 86],
  #[34, 35, 27, 26, 31, 32, 33, 30, 28, 24, 25, 23, 29, 16, 15, 52, 54, 48, 47, 93, 51, 97, 102, 107, 84, 100, 101, 105, 83, 53, 82, 99, 103, 42, 43, 41, 21, 22, 92, 38, 19, 1, 6, 0, 106, 98, 81, 96, 104, 80, 90, 91, 14, 12, 13, 72, 89, 86, 87, 50, 94, 49, 69, 71, 70, 56, 46, 45, 44, 88, 95, 78, 79, 85, 58, 73, 57, 60, 63, 55, 61, 66, 7, 8, 9, 75, 76, 74, 62, 65, 59, 20, 39, 40, 77, 64, 18, 36, 67, 4, 10, 3, 37, 5, 17, 2, 68, 11],
  #[88, 89, 76, 75, 85, 86, 87, 65, 74, 62, 73, 57, 58, 69, 56, 82, 84, 79, 78, 95, 81, 98, 106, 105, 43, 101, 99, 103, 42, 83, 41, 100, 107, 53, 54, 52, 71, 72, 94, 49, 46, 30, 28, 24, 104, 96, 40, 97, 102, 39, 92, 93, 35, 33, 34, 68, 14, 11, 12, 80, 90, 77, 9, 67, 66, 7, 64, 63, 55, 13, 91, 36, 37, 10, 8, 3, 2, 61, 18, 17, 59, 20, 15, 29, 16, 4, 5, 6, 0, 1, 60, 70, 50, 51, 38, 19, 45, 47, 21, 26, 31, 25, 48, 27, 44, 23, 22, 32],
  #[54, 52, 103, 99, 100, 107, 53, 41, 42, 43, 101, 105, 83, 84, 82, 35, 34, 102, 97, 51, 93, 47, 48, 32, 16, 31, 25, 23, 29, 33, 15, 26, 27, 28, 24, 30, 98, 106, 50, 94, 95, 89, 87, 88, 22, 21, 20, 45, 44, 59, 60, 70, 56, 58, 69, 37, 1, 5, 6, 92, 38, 39, 13, 36, 91, 14, 40, 96, 104, 0, 19, 18, 17, 4, 12, 10, 11, 90, 67, 68, 77, 64, 65, 74, 62, 3, 2, 8, 9, 7, 80, 81, 49, 46, 61, 66, 78, 71, 63, 85, 73, 75, 72, 86, 79, 76, 55, 57],
  #[43, 41, 105, 101, 99, 103, 42, 82, 83, 84, 100, 107, 53, 54, 52, 14, 13, 104, 96, 40, 91, 36, 37, 11, 9, 10, 3, 2, 8, 12, 7, 4, 5, 6, 0, 1, 97, 102, 39, 92, 93, 35, 33, 34, 68, 67, 66, 18, 17, 61, 59, 20, 15, 29, 16, 79, 65, 76, 74, 90, 77, 80, 88, 78, 95, 89, 81, 98, 106, 62, 64, 63, 55, 75, 87, 85, 86, 94, 71, 72, 49, 46, 30, 28, 24, 73, 57, 58, 69, 56, 50, 51, 38, 19, 60, 70, 47, 21, 45, 31, 25, 26, 22, 32, 48, 27, 44, 23],
  #[84, 82, 107, 100, 101, 105, 83, 52, 53, 54, 99, 103, 42, 43, 41, 89, 88, 106, 98, 81, 95, 78, 79, 86, 69, 85, 73, 57, 58, 87, 56, 75, 76, 74, 62, 65, 96, 104, 80, 90, 91, 14, 12, 13, 72, 71, 70, 63, 55, 60, 61, 66, 7, 8, 9, 48, 30, 27, 28, 94, 49, 50, 34, 47, 93, 35, 51, 97, 102, 24, 46, 45, 44, 26, 33, 31, 32, 92, 21, 22, 38, 19, 1, 6, 0, 25, 23, 29, 16, 15, 39, 40, 77, 64, 59, 20, 36, 67, 18, 10, 3, 4, 68, 11, 37, 5, 17, 2]
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def fAct (a : Fin 12) (k : Fin 108) : Fin 108 := (fActRows[a.val]!)[k.val]!

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem all_rotations : ∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 →
    ∃ a : Fin 12, ∀ j : Fin 4, g.symm j = perm a j := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def coord_act (a : Fin 12) : ∀ v : Vertex, ∀ j : Fin 4,
    coord (vAct a v) j = coord v (perm a j) := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetCheck (a : Fin 12) (i : Index) : Prop :=
  (abstractCell i).image (vAct a) = abstractCell (fAct a i)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private instance (a : Fin 12) (i : Index) : Decidable (facetCheck a i) := by unfold facetCheck; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_0 : ∀ k : Fin 9, facetCheck 0 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_1 : ∀ k : Fin 9, facetCheck 0 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_2 : ∀ k : Fin 9, facetCheck 0 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_3 : ∀ k : Fin 9, facetCheck 0 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_4 : ∀ k : Fin 9, facetCheck 0 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_5 : ∀ k : Fin 9, facetCheck 0 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_6 : ∀ k : Fin 9, facetCheck 0 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_7 : ∀ k : Fin 9, facetCheck 0 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_8 : ∀ k : Fin 9, facetCheck 0 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_9 : ∀ k : Fin 9, facetCheck 0 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_10 : ∀ k : Fin 9, facetCheck 0 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_0_11 : ∀ k : Fin 9, facetCheck 0 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow0 (i : Index) : facetCheck 0 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_0_0
  · exact row_0_1
  · exact row_0_2
  · exact row_0_3
  · exact row_0_4
  · exact row_0_5
  · exact row_0_6
  · exact row_0_7
  · exact row_0_8
  · exact row_0_9
  · exact row_0_10
  · exact row_0_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_0 : ∀ k : Fin 9, facetCheck 1 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_1 : ∀ k : Fin 9, facetCheck 1 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_2 : ∀ k : Fin 9, facetCheck 1 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_3 : ∀ k : Fin 9, facetCheck 1 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_4 : ∀ k : Fin 9, facetCheck 1 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_5 : ∀ k : Fin 9, facetCheck 1 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_6 : ∀ k : Fin 9, facetCheck 1 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_7 : ∀ k : Fin 9, facetCheck 1 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_8 : ∀ k : Fin 9, facetCheck 1 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_9 : ∀ k : Fin 9, facetCheck 1 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_10 : ∀ k : Fin 9, facetCheck 1 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_1_11 : ∀ k : Fin 9, facetCheck 1 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow1 (i : Index) : facetCheck 1 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_1_0
  · exact row_1_1
  · exact row_1_2
  · exact row_1_3
  · exact row_1_4
  · exact row_1_5
  · exact row_1_6
  · exact row_1_7
  · exact row_1_8
  · exact row_1_9
  · exact row_1_10
  · exact row_1_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_0 : ∀ k : Fin 9, facetCheck 2 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_1 : ∀ k : Fin 9, facetCheck 2 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_2 : ∀ k : Fin 9, facetCheck 2 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_3 : ∀ k : Fin 9, facetCheck 2 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_4 : ∀ k : Fin 9, facetCheck 2 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_5 : ∀ k : Fin 9, facetCheck 2 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_6 : ∀ k : Fin 9, facetCheck 2 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_7 : ∀ k : Fin 9, facetCheck 2 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_8 : ∀ k : Fin 9, facetCheck 2 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_9 : ∀ k : Fin 9, facetCheck 2 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_10 : ∀ k : Fin 9, facetCheck 2 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_2_11 : ∀ k : Fin 9, facetCheck 2 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow2 (i : Index) : facetCheck 2 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_2_0
  · exact row_2_1
  · exact row_2_2
  · exact row_2_3
  · exact row_2_4
  · exact row_2_5
  · exact row_2_6
  · exact row_2_7
  · exact row_2_8
  · exact row_2_9
  · exact row_2_10
  · exact row_2_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_0 : ∀ k : Fin 9, facetCheck 3 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_1 : ∀ k : Fin 9, facetCheck 3 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_2 : ∀ k : Fin 9, facetCheck 3 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_3 : ∀ k : Fin 9, facetCheck 3 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_4 : ∀ k : Fin 9, facetCheck 3 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_5 : ∀ k : Fin 9, facetCheck 3 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_6 : ∀ k : Fin 9, facetCheck 3 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_7 : ∀ k : Fin 9, facetCheck 3 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_8 : ∀ k : Fin 9, facetCheck 3 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_9 : ∀ k : Fin 9, facetCheck 3 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_10 : ∀ k : Fin 9, facetCheck 3 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_3_11 : ∀ k : Fin 9, facetCheck 3 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow3 (i : Index) : facetCheck 3 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_3_0
  · exact row_3_1
  · exact row_3_2
  · exact row_3_3
  · exact row_3_4
  · exact row_3_5
  · exact row_3_6
  · exact row_3_7
  · exact row_3_8
  · exact row_3_9
  · exact row_3_10
  · exact row_3_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_0 : ∀ k : Fin 9, facetCheck 4 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_1 : ∀ k : Fin 9, facetCheck 4 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_2 : ∀ k : Fin 9, facetCheck 4 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_3 : ∀ k : Fin 9, facetCheck 4 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_4 : ∀ k : Fin 9, facetCheck 4 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_5 : ∀ k : Fin 9, facetCheck 4 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_6 : ∀ k : Fin 9, facetCheck 4 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_7 : ∀ k : Fin 9, facetCheck 4 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_8 : ∀ k : Fin 9, facetCheck 4 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_9 : ∀ k : Fin 9, facetCheck 4 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_10 : ∀ k : Fin 9, facetCheck 4 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_4_11 : ∀ k : Fin 9, facetCheck 4 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow4 (i : Index) : facetCheck 4 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_4_0
  · exact row_4_1
  · exact row_4_2
  · exact row_4_3
  · exact row_4_4
  · exact row_4_5
  · exact row_4_6
  · exact row_4_7
  · exact row_4_8
  · exact row_4_9
  · exact row_4_10
  · exact row_4_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_0 : ∀ k : Fin 9, facetCheck 5 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_1 : ∀ k : Fin 9, facetCheck 5 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_2 : ∀ k : Fin 9, facetCheck 5 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_3 : ∀ k : Fin 9, facetCheck 5 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_4 : ∀ k : Fin 9, facetCheck 5 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_5 : ∀ k : Fin 9, facetCheck 5 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_6 : ∀ k : Fin 9, facetCheck 5 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_7 : ∀ k : Fin 9, facetCheck 5 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_8 : ∀ k : Fin 9, facetCheck 5 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_9 : ∀ k : Fin 9, facetCheck 5 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_10 : ∀ k : Fin 9, facetCheck 5 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_5_11 : ∀ k : Fin 9, facetCheck 5 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow5 (i : Index) : facetCheck 5 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_5_0
  · exact row_5_1
  · exact row_5_2
  · exact row_5_3
  · exact row_5_4
  · exact row_5_5
  · exact row_5_6
  · exact row_5_7
  · exact row_5_8
  · exact row_5_9
  · exact row_5_10
  · exact row_5_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_0 : ∀ k : Fin 9, facetCheck 6 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_1 : ∀ k : Fin 9, facetCheck 6 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_2 : ∀ k : Fin 9, facetCheck 6 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_3 : ∀ k : Fin 9, facetCheck 6 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_4 : ∀ k : Fin 9, facetCheck 6 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_5 : ∀ k : Fin 9, facetCheck 6 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_6 : ∀ k : Fin 9, facetCheck 6 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_7 : ∀ k : Fin 9, facetCheck 6 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_8 : ∀ k : Fin 9, facetCheck 6 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_9 : ∀ k : Fin 9, facetCheck 6 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_10 : ∀ k : Fin 9, facetCheck 6 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_6_11 : ∀ k : Fin 9, facetCheck 6 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow6 (i : Index) : facetCheck 6 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_6_0
  · exact row_6_1
  · exact row_6_2
  · exact row_6_3
  · exact row_6_4
  · exact row_6_5
  · exact row_6_6
  · exact row_6_7
  · exact row_6_8
  · exact row_6_9
  · exact row_6_10
  · exact row_6_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_0 : ∀ k : Fin 9, facetCheck 7 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_1 : ∀ k : Fin 9, facetCheck 7 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_2 : ∀ k : Fin 9, facetCheck 7 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_3 : ∀ k : Fin 9, facetCheck 7 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_4 : ∀ k : Fin 9, facetCheck 7 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_5 : ∀ k : Fin 9, facetCheck 7 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_6 : ∀ k : Fin 9, facetCheck 7 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_7 : ∀ k : Fin 9, facetCheck 7 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_8 : ∀ k : Fin 9, facetCheck 7 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_9 : ∀ k : Fin 9, facetCheck 7 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_10 : ∀ k : Fin 9, facetCheck 7 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_7_11 : ∀ k : Fin 9, facetCheck 7 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow7 (i : Index) : facetCheck 7 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_7_0
  · exact row_7_1
  · exact row_7_2
  · exact row_7_3
  · exact row_7_4
  · exact row_7_5
  · exact row_7_6
  · exact row_7_7
  · exact row_7_8
  · exact row_7_9
  · exact row_7_10
  · exact row_7_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_0 : ∀ k : Fin 9, facetCheck 8 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_1 : ∀ k : Fin 9, facetCheck 8 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_2 : ∀ k : Fin 9, facetCheck 8 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_3 : ∀ k : Fin 9, facetCheck 8 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_4 : ∀ k : Fin 9, facetCheck 8 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_5 : ∀ k : Fin 9, facetCheck 8 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_6 : ∀ k : Fin 9, facetCheck 8 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_7 : ∀ k : Fin 9, facetCheck 8 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_8 : ∀ k : Fin 9, facetCheck 8 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_9 : ∀ k : Fin 9, facetCheck 8 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_10 : ∀ k : Fin 9, facetCheck 8 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_8_11 : ∀ k : Fin 9, facetCheck 8 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow8 (i : Index) : facetCheck 8 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_8_0
  · exact row_8_1
  · exact row_8_2
  · exact row_8_3
  · exact row_8_4
  · exact row_8_5
  · exact row_8_6
  · exact row_8_7
  · exact row_8_8
  · exact row_8_9
  · exact row_8_10
  · exact row_8_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_0 : ∀ k : Fin 9, facetCheck 9 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_1 : ∀ k : Fin 9, facetCheck 9 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_2 : ∀ k : Fin 9, facetCheck 9 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_3 : ∀ k : Fin 9, facetCheck 9 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_4 : ∀ k : Fin 9, facetCheck 9 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_5 : ∀ k : Fin 9, facetCheck 9 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_6 : ∀ k : Fin 9, facetCheck 9 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_7 : ∀ k : Fin 9, facetCheck 9 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_8 : ∀ k : Fin 9, facetCheck 9 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_9 : ∀ k : Fin 9, facetCheck 9 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_10 : ∀ k : Fin 9, facetCheck 9 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_9_11 : ∀ k : Fin 9, facetCheck 9 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow9 (i : Index) : facetCheck 9 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_9_0
  · exact row_9_1
  · exact row_9_2
  · exact row_9_3
  · exact row_9_4
  · exact row_9_5
  · exact row_9_6
  · exact row_9_7
  · exact row_9_8
  · exact row_9_9
  · exact row_9_10
  · exact row_9_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_0 : ∀ k : Fin 9, facetCheck 10 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_1 : ∀ k : Fin 9, facetCheck 10 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_2 : ∀ k : Fin 9, facetCheck 10 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_3 : ∀ k : Fin 9, facetCheck 10 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_4 : ∀ k : Fin 9, facetCheck 10 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_5 : ∀ k : Fin 9, facetCheck 10 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_6 : ∀ k : Fin 9, facetCheck 10 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_7 : ∀ k : Fin 9, facetCheck 10 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_8 : ∀ k : Fin 9, facetCheck 10 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_9 : ∀ k : Fin 9, facetCheck 10 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_10 : ∀ k : Fin 9, facetCheck 10 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_10_11 : ∀ k : Fin 9, facetCheck 10 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow10 (i : Index) : facetCheck 10 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_10_0
  · exact row_10_1
  · exact row_10_2
  · exact row_10_3
  · exact row_10_4
  · exact row_10_5
  · exact row_10_6
  · exact row_10_7
  · exact row_10_8
  · exact row_10_9
  · exact row_10_10
  · exact row_10_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_0 : ∀ k : Fin 9, facetCheck 11 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_1 : ∀ k : Fin 9, facetCheck 11 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_2 : ∀ k : Fin 9, facetCheck 11 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_3 : ∀ k : Fin 9, facetCheck 11 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_4 : ∀ k : Fin 9, facetCheck 11 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_5 : ∀ k : Fin 9, facetCheck 11 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_6 : ∀ k : Fin 9, facetCheck 11 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_7 : ∀ k : Fin 9, facetCheck 11 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_8 : ∀ k : Fin 9, facetCheck 11 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_9 : ∀ k : Fin 9, facetCheck 11 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_10 : ∀ k : Fin 9, facetCheck 11 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row_11_11 : ∀ k : Fin 9, facetCheck 11 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def facetRow11 (i : Index) : facetCheck 11 i := blocks108 (by
  intro b
  fin_cases b
  · exact row_11_0
  · exact row_11_1
  · exact row_11_2
  · exact row_11_3
  · exact row_11_4
  · exact row_11_5
  · exact row_11_6
  · exact row_11_7
  · exact row_11_8
  · exact row_11_9
  · exact row_11_10
  · exact row_11_11
) i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem facet_act (a : Fin 12) (i : Index) :
    (abstractCell i).image (vAct a) = abstractCell (fAct a i) := by
  change facetCheck a i
  fin_cases a
  · exact facetRow0 i
  · exact facetRow1 i
  · exact facetRow2 i
  · exact facetRow3 i
  · exact facetRow4 i
  · exact facetRow5 i
  · exact facetRow6 i
  · exact facetRow7 i
  · exact facetRow8 i
  · exact facetRow9 i
  · exact facetRow10 i
  · exact facetRow11 i
end SymmetricTetra
end

-- Component Rotation
section
namespace SymmetricTetra

set_option maxRecDepth 12000 in
theorem rotation_invariant (g : Equiv.Perm (Fin 4)) (hg : Equiv.Perm.sign g = 1) :
    ∀ s ∈ facets, s.image (fun x i => x (g.symm i)) ∈ facets := by
  classical
  obtain ⟨a,ha⟩ := all_rotations g hg
  have hpt (v : Vertex) : (fun j => point v (g.symm j)) = point (vAct a v) := by
    ext j
    simp only [point, ha j, coord_act]
  intro s hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  apply Finset.mem_image.mpr
  refine ⟨fAct a i,Finset.mem_univ _,?_⟩
  rw [cell_eq, ← facet_act, cell_eq]
  simp only [Finset.image_image, Function.comp_def]
  exact Finset.image_congr (fun v _ => (hpt v).symm)

end SymmetricTetra
end

-- Component RotSep
section
namespace SymmetricTetra


set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def representative (i : Index) : Prop :=
  i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 38

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
instance (i : Index) : Decidable (representative i) := by unfold representative; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def SeparatedAt (i j : Index) : Prop :=
  ∃ L : Point →ₗ[ℝ] ℝ,
    (∀ v ∈ abstractCell i, if v ∈ abstractCell j then L (point v) = 0 else L (point v) < 0) ∧
    (∀ v ∈ abstractCell j, if v ∈ abstractCell i then L (point v) = 0 else 0 < L (point v))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private def representativeRows : Array (Fin 12) := #[0, 0, 0, 0, 4, 4, 0, 6, 6, 6, 6, 6, 4, 4, 4, 3, 3, 0, 0, 0, 3, 3, 3, 2, 2, 2, 10, 10, 2, 3, 2, 3, 3, 10, 10, 10, 4, 4, 0, 7, 7, 7, 7, 7, 2, 2, 2, 10, 10, 2, 5, 5, 5, 5, 5, 1, 9, 1, 9, 3, 9, 6, 1, 1, 1, 1, 6, 6, 6, 9, 9, 9, 9, 1, 1, 8, 8, 1, 8, 8, 11, 11, 11, 11, 11, 9, 9, 8, 8, 8, 4, 4, 10, 10, 8, 8, 7, 5, 11, 5, 11, 7, 5, 5, 7, 7, 11, 11]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private def toRep (i : Index) : Fin 12 := representativeRows[i.val]!
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private def inverseRows : Array (Fin 12) := #[0, 2, 1, 3, 6, 9, 4, 10, 8, 5, 7, 11]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private def invRot (a : Fin 12) : Fin 12 := inverseRows[a.val]!

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private def orbit_hit (i : Index) : representative (fAct (toRep i) i) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private def vAct_inv (a : Fin 12) (v : Vertex) : vAct (invRot a) (vAct a v) = v := by
  fin_cases a <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private def pullCoordinates (a : Fin 12) : Point →ₗ[ℝ] Point where
  toFun x := fun j => x (perm a j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem pullVertex (a : Fin 12) (v : Vertex) :
    pullCoordinates a (point v) = point (vAct a v) := by
  ext j
  change (coord v (perm a j) : ℝ)/60 = (coord (vAct a v) j : ℝ)/60
  rw [coord_act]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem separatedAllOfReps
    (h : ∀ i j : Index, representative i → i ≠ j → SeparatedAt i j) :
    ∀ i j : Index, i ≠ j → SeparatedAt i j := by
  classical
  intro i j hij
  let a := toRep i
  have ha := orbit_hit i
  have hv := vAct_inv a
  have vinj : Function.Injective (vAct a) := Function.LeftInverse.injective hv
  have finj : Function.Injective (fAct a) := by
    intro x y hxy
    apply abstractCell_injective
    have him : (abstractCell x).image (vAct a) = (abstractCell y).image (vAct a) := by
      rw [facet_act, facet_act, hxy]
    exact Finset.Subset.antisymm ((Finset.image_subset_image_iff vinj).mp him.le)
      ((Finset.image_subset_image_iff vinj).mp him.ge)
  have hvMem (u : Vertex) (k : Index) : vAct a u ∈ abstractCell (fAct a k) ↔ u ∈ abstractCell k := by
    rw [← facet_act]
    simp only [Finset.mem_image, vinj.eq_iff, exists_eq_right]
  obtain ⟨L, hleft, hright⟩ := h (fAct a i) (fAct a j) ha (finj.ne hij)
  refine ⟨L.comp (pullCoordinates a), ?_, ?_⟩
  · intro v hv
    simpa only [LinearMap.comp_apply, pullVertex, hvMem] using
      hleft (vAct a v) ((hvMem v i).2 hv)
  · intro v hv
    simpa only [LinearMap.comp_apply, pullVertex, hvMem] using
      hright (vAct a v) ((hvMem v j).2 hv)

end SymmetricTetra
end

-- Component Certified
section
namespace SymmetricTetra
open Set OMA.S_mo_19944
set_option maxRecDepth 12000 in
theorem assemble
    (hs : ∀ i j : Index, representative i → i ≠ j → SeparatedAt i j)
    (hf : ∀ i j : Index, convexHull ℝ (cell i : Set Point) ∩ convexHull ℝ (cell j : Set Point) =
      convexHull ℝ (↑(cell i ∩ cell j) : Set Point))
    (hn : ¬ IsShellable facets) : type_of% @OMA.S_mo_19944.main := by
  classical
  refine ⟨facets, ⟨?_, ?_, coverWithSeparation (separatedAllOfReps hs)⟩, rotation_invariant, hn⟩
  · intro s hs'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs'
    refine ⟨?_, cell_independent i⟩
    rw [cell_eq, Finset.card_image_of_injective _ point_injective, abstractCell_card]
  · intro s hs' t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact hf i j
end SymmetricTetra
end

-- Component PlaneData
section
namespace SymmetricTetra

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vectors : Array ℕ := #[
2361186474391629046457632981, 2361175849065072265950726283, 2361177029656833720749721741, 2361175849065072265917171861, 2361190016171839223173548181, 2361251406928798178378320115, 2361186474386703234675575037, 2361213627998201857454180535, 2361171126699996772229253163, 2361182932614092882045634808, 2361192377348817839655290974, 2361198870599072611064154206, 2361272657567134307057469683, 2361147514868989801067775723, 2361153417827797075817727753, 2361183522909832871965165823, 2361183522909903240659011840, 2361183522909832871948388605, 2361200641486996268272912625, 2361172307289506425520064753, 2361184113204306224682436785, 2361182342324193497959958753, 2361184703505042393752471767, 2361184703498990683581908917, 2361189425865895765574748199, 2361189425869273463315564771, 2361172307291476751934097437, 2361215989179613706681387260, 2361182932618174269300213995, 2361184703499975845983619243, 2361178210248172963016542372, 2361192377337347735671343349, 2361177029656833721001379901, 2361190016177468722707761271, 2361184703503775755132537053, 2361204183263054691926083807, 2361199460896642188659460341, 2361177029656833720833607817, 2361206544426944721395189987, 2360925563669346196945438927, 2361182932614092882087577843, 2361185293797193579572824315, 2361182932614092882188241135, 2361183522910747665127770361, 2361184113203743274645129423, 2361184113206417286420564197, 2361184113207120973778454765, 2361184703500398058297690297, 2361178210248384069257463944, 2361176439360741887176411304, 2361185293797475054314653935, 2361181752023598064448899325, 2361183522909340290839808198, 2361195919121920773343479805, 2361184113204306224682436605, 2361194738530159320775854315, 2361184113207120972100733165, 2361183522909762503204210941, 2361183522909903240659011839, 2361183522909903240575125759, 2361182932614233619542378741, 2361184113205009912040327421, 2361182932614092882087577833, 2361182932614092882171463923, 2361184113205432124455061729, 2361181752022612902382733539, 2361181752022612902382733524, 2361181161726872912530311377, 2361183522909973609436743933, 2361183522909762503220988158, 2361183522909762503212599546, 2361183522909973609378023679, 2361184113205643230637263096, 2361183522909762503204210936, 2361183522909903240617068799, 2361184113205643230712760575, 2361183522909762503220988151, 2361183522910043978097035519, 2361184113205572861901474032, 2361182932614092881844308224, 2361183522909340290755922167, 2361183522910043978097035513, 2361178210248172962295122175, 2361183522910043978097035507, 2361184113205572861926639847, 2361184113205572862111189245, 2361191196755578641346005232, 2361181752023527695729887475, 2361183522909621765841684723, 2361187654980716489187592429, 2361183522911099509393918195, 2361183522910747665463314681, 2361181752023738801886923001, 2361183522909410659625928941, 2361183522911169878129707246, 2361183522911099509175814394, 2361185293797193579296000214, 2361182932614233619114559742, 2361181752022612902298847459, 2361190016164098661154621680, 2361180571431906978587019509, 2361184113205009912040327375, 2361184113206417286420564215, 2361181752022612902424676569, 2361182932615500257055017163, 2361184113204024749974161643, 2361181161726872912488368332, 2361180571431273660115912903, 2361179390840356630163163321, 2361225433912860920738810095, 2361186474389869826863335646, 2361178210248172963058485417, 2361203002671715446421260413, 2361162862558792485816830077, 2361184703498990683581909117, 2361184703503775756810258653, 2361204183263054690248362207, 2361177029656692983143925913, 2361177029656692983227812003, 2361194738536351768015341707, 2361178210248876650458318987, 2361172307290069376211683497, 2361188835566004020528875757, 2361200641487629588782450925, 2361182342331230372545497293, 2361207725037916842935257293, 2361200641472359571295897837, 2361167584925556832275859481, 2361319881239422089637464099, 2361161681966749557861451811, 2361199460881161066467100891, 2361205363838560965997955301, 2361328145384848496212642025, 2361025913945707440030681321, 2361206544447140548491151139, 2361189425870680836018079951, 2361160501376676954885654774, 2361166404334076853409875867, 2361200641513454915748169637, 2361394258516171620527966425, 2361212447431069464744757117, 2361160501376676954046793597, 2361206544473669565046130567, 2361154598417869679632385927, 2360955078457753069818808537, 2361211266842685709481740079, 2361154598418432629887797039, 2361212447437261914165282649, 2361155779010194085139777369, 2361433218040921931506321615, 2360909035387782052993370319, 2361211266780198268611397839, 2361458010465097734984370385, 2361207725071341994439935753, 2361462732824543734104131337, 2361153417826389700430857993, 2361213628031556643905668903, 2361159320785196975180810023, 2361467455191308078860273429, 2361488705839636567266494213, 2361488705847236386973616325, 2360884242970361649325476037, 2361482802889836487274989775, 2361218350326263399086622927, 2361498150573165256611006217
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def tags : Array ℕ := #[
667421762180414512792252523489649841389779361673667266304358531625434415839475255867598475873440761088718445001825428765973645075834839403018753246334612442938552144879954902311426348852736243846116388516035006604008481050465175381079620392645608111144971636682588045063165539557610035099289243506932236865951959516895227770657599586820208968885357649131520,
667421762180413578920841491679862775150849056917256641062679066746392061416523696348923962732508515659447115428155507467614674669694528984818310391451443701669980337813515875866861899651746051763217227947696860403458730851165467375882525344557985391329498620361346501040464644188847850630813494540096181633677796838799680975525448560260718296073154592768030,
675636181982641459987221560979093939002205649528183877245831649697267613709063022490819837051540928302948479526174958022847316321662914747543298712880736612538969843654032788827531934503542527319841331629209366595727708782414331011202444428477745562255701093573082619261671115046171983114408845973381489447541442171239593409957033790231208799084687474919611,
675636181982641459987499957911982902285318651632053034732282394633571441269790504438914585469052668921461457150327641124241292375330362775456760684863608021587164605298805959089579054432497874599365970636226962971841177290871030757493754424840694109430329062526696608764953054717557663271521901391470320891335791064267801739675581753682358234476743575646370,
0,
0,
667421762180404240206731173581992112761546009518460385758418262136290758587301546776420138795871289318863586616382001171003832499474436156786991923783204128508447468866420348348327801017072842480670909874955372064899375678326780231266919623294308132161203087623809613683520309958338617959660311906457492539908664569412246758330539281424435328386960300683430,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
675636181982641459987221560979093939002205649528183877245831649697267613709063022490819837051540928302948479526174958022847316321662914747543298712880736612538969843654032788827531934503542527319841331629209366597045339826475841132282313923563031320322548437728450897476237912072873594710821797809982230917188365348856871803388966948415013425218925229406343,
675636181982641459987499957911982902285318651632053034732282394633571441269790504438914585469052668921461457150327641124241081232869809879041580423653177121076991433893016681102269953607970205117061206821785439162989850160588828082652381743607556614304720279254080111479890401555114205276185657920958746468232059713425107070267359332935466309434631841544327,
642778502773750247424446464268646661636616089205988274964497197839650391966189599261374856257068854913141872367599414763901574625827421983142954362013951596675264097321766152013341607160507746071008955281336970375430903909184449817749331803788651073810556487386126260767551291347834694153034245609762224043898724396413944206388545865177762540916070999652483,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
642778502773754916781501623317581992831267612905384559278940485465303469386220275145312023229461794819858079140818046629887624927370465927637613021744217424782682001073944200466701436532179287056347034410028609744749135986868674655155239565386782134151544395243573553716095633434830267716135184482841511128281290778736008619361983875929107409826251060834524,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def normal (i j : Index) : Fin 4 → ℤ :=
  let v := ((tags[i.val]! >>> (11*j.val)) % 2048)
  let b := vectors[v / 2]!
  fun k => let h : ℤ := ((b >>> (23*k.val)) % 8388608 : ℕ) - (4000000 : ℤ)
           if v % 2 = 0 then h else -h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def integerValue (i j : Index) (v : Vertex) : ℤ :=
  let a := normal i j
  a 0 * coord v 0 + a 1 * coord v 1 + a 2 * coord v 2 + a 3 * coord v 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def onLeft (i j : Index) (v : Vertex) : Prop :=
  if v ∈ abstractCell j then integerValue i j v = 0 else integerValue i j v < 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
instance (i j : Index) (v : Vertex) : Decidable (onLeft i j v) := by unfold onLeft; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def onRight (i j : Index) (v : Vertex) : Prop :=
  if v ∈ abstractCell i then integerValue i j v = 0 else 0 < integerValue i j v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
instance (i j : Index) (v : Vertex) : Decidable (onRight i j v) := by unfold onRight; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def rowTest (i j : Index) : Prop :=
  i ≠ j → ∀ k : Fin 4, onLeft i j (tetra i k) ∧ onRight i j (tetra j k)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
instance (i j : Index) : Decidable (rowTest i j) := by unfold rowTest; infer_instance
end SymmetricTetra
end

-- Component PlaneBlocks
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem blockRow {i : Index} (h : ∀ b : Fin 12, ∀ k : Fin 9, rowTest i ⟨9*b.val+k.val,by omega⟩) (j : Index) : rowTest i j := by
  let b : Fin 12 := ⟨j.val/9,by omega⟩
  let k : Fin 9 := ⟨j.val%9,by omega⟩
  have h' := h b k
  have he : (⟨9*b.val+k.val,by omega⟩ : Index) = j := by apply Fin.ext; dsimp [k,b]; omega
  rwa [he] at h'
end SymmetricTetra
end

-- Component PlaneRep0
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_0 : ∀ k : Fin 9, rowTest 0 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_1 : ∀ k : Fin 9, rowTest 0 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_2 : ∀ k : Fin 9, rowTest 0 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_3 : ∀ k : Fin 9, rowTest 0 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_4 : ∀ k : Fin 9, rowTest 0 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_5 : ∀ k : Fin 9, rowTest 0 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_6 : ∀ k : Fin 9, rowTest 0 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_7 : ∀ k : Fin 9, rowTest 0 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_8 : ∀ k : Fin 9, rowTest 0 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_9 : ∀ k : Fin 9, rowTest 0 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_10 : ∀ k : Fin 9, rowTest 0 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk0_11 : ∀ k : Fin 9, rowTest 0 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem planeRow0 : ∀ j, rowTest 0 j := blockRow (by
  intro b
  fin_cases b
  · exact chk0_0
  · exact chk0_1
  · exact chk0_2
  · exact chk0_3
  · exact chk0_4
  · exact chk0_5
  · exact chk0_6
  · exact chk0_7
  · exact chk0_8
  · exact chk0_9
  · exact chk0_10
  · exact chk0_11
)
end SymmetricTetra
end

-- Component PlaneRep1
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_0 : ∀ k : Fin 9, rowTest 1 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_1 : ∀ k : Fin 9, rowTest 1 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_2 : ∀ k : Fin 9, rowTest 1 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_3 : ∀ k : Fin 9, rowTest 1 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_4 : ∀ k : Fin 9, rowTest 1 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_5 : ∀ k : Fin 9, rowTest 1 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_6 : ∀ k : Fin 9, rowTest 1 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_7 : ∀ k : Fin 9, rowTest 1 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_8 : ∀ k : Fin 9, rowTest 1 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_9 : ∀ k : Fin 9, rowTest 1 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_10 : ∀ k : Fin 9, rowTest 1 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk1_11 : ∀ k : Fin 9, rowTest 1 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem planeRow1 : ∀ j, rowTest 1 j := blockRow (by
  intro b
  fin_cases b
  · exact chk1_0
  · exact chk1_1
  · exact chk1_2
  · exact chk1_3
  · exact chk1_4
  · exact chk1_5
  · exact chk1_6
  · exact chk1_7
  · exact chk1_8
  · exact chk1_9
  · exact chk1_10
  · exact chk1_11
)
end SymmetricTetra
end

-- Component PlaneRep2
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_0 : ∀ k : Fin 9, rowTest 2 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_1 : ∀ k : Fin 9, rowTest 2 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_2 : ∀ k : Fin 9, rowTest 2 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_3 : ∀ k : Fin 9, rowTest 2 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_4 : ∀ k : Fin 9, rowTest 2 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_5 : ∀ k : Fin 9, rowTest 2 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_6 : ∀ k : Fin 9, rowTest 2 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_7 : ∀ k : Fin 9, rowTest 2 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_8 : ∀ k : Fin 9, rowTest 2 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_9 : ∀ k : Fin 9, rowTest 2 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_10 : ∀ k : Fin 9, rowTest 2 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk2_11 : ∀ k : Fin 9, rowTest 2 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem planeRow2 : ∀ j, rowTest 2 j := blockRow (by
  intro b
  fin_cases b
  · exact chk2_0
  · exact chk2_1
  · exact chk2_2
  · exact chk2_3
  · exact chk2_4
  · exact chk2_5
  · exact chk2_6
  · exact chk2_7
  · exact chk2_8
  · exact chk2_9
  · exact chk2_10
  · exact chk2_11
)
end SymmetricTetra
end

-- Component PlaneRep3
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_0 : ∀ k : Fin 9, rowTest 3 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_1 : ∀ k : Fin 9, rowTest 3 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_2 : ∀ k : Fin 9, rowTest 3 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_3 : ∀ k : Fin 9, rowTest 3 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_4 : ∀ k : Fin 9, rowTest 3 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_5 : ∀ k : Fin 9, rowTest 3 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_6 : ∀ k : Fin 9, rowTest 3 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_7 : ∀ k : Fin 9, rowTest 3 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_8 : ∀ k : Fin 9, rowTest 3 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_9 : ∀ k : Fin 9, rowTest 3 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_10 : ∀ k : Fin 9, rowTest 3 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk3_11 : ∀ k : Fin 9, rowTest 3 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem planeRow3 : ∀ j, rowTest 3 j := blockRow (by
  intro b
  fin_cases b
  · exact chk3_0
  · exact chk3_1
  · exact chk3_2
  · exact chk3_3
  · exact chk3_4
  · exact chk3_5
  · exact chk3_6
  · exact chk3_7
  · exact chk3_8
  · exact chk3_9
  · exact chk3_10
  · exact chk3_11
)
end SymmetricTetra
end

-- Component PlaneRep6
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_0 : ∀ k : Fin 9, rowTest 6 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_1 : ∀ k : Fin 9, rowTest 6 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_2 : ∀ k : Fin 9, rowTest 6 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_3 : ∀ k : Fin 9, rowTest 6 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_4 : ∀ k : Fin 9, rowTest 6 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_5 : ∀ k : Fin 9, rowTest 6 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_6 : ∀ k : Fin 9, rowTest 6 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_7 : ∀ k : Fin 9, rowTest 6 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_8 : ∀ k : Fin 9, rowTest 6 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_9 : ∀ k : Fin 9, rowTest 6 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_10 : ∀ k : Fin 9, rowTest 6 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk6_11 : ∀ k : Fin 9, rowTest 6 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem planeRow6 : ∀ j, rowTest 6 j := blockRow (by
  intro b
  fin_cases b
  · exact chk6_0
  · exact chk6_1
  · exact chk6_2
  · exact chk6_3
  · exact chk6_4
  · exact chk6_5
  · exact chk6_6
  · exact chk6_7
  · exact chk6_8
  · exact chk6_9
  · exact chk6_10
  · exact chk6_11
)
end SymmetricTetra
end

-- Component PlaneRep17
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_0 : ∀ k : Fin 9, rowTest 17 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_1 : ∀ k : Fin 9, rowTest 17 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_2 : ∀ k : Fin 9, rowTest 17 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_3 : ∀ k : Fin 9, rowTest 17 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_4 : ∀ k : Fin 9, rowTest 17 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_5 : ∀ k : Fin 9, rowTest 17 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_6 : ∀ k : Fin 9, rowTest 17 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_7 : ∀ k : Fin 9, rowTest 17 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_8 : ∀ k : Fin 9, rowTest 17 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_9 : ∀ k : Fin 9, rowTest 17 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_10 : ∀ k : Fin 9, rowTest 17 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk17_11 : ∀ k : Fin 9, rowTest 17 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem planeRow17 : ∀ j, rowTest 17 j := blockRow (by
  intro b
  fin_cases b
  · exact chk17_0
  · exact chk17_1
  · exact chk17_2
  · exact chk17_3
  · exact chk17_4
  · exact chk17_5
  · exact chk17_6
  · exact chk17_7
  · exact chk17_8
  · exact chk17_9
  · exact chk17_10
  · exact chk17_11
)
end SymmetricTetra
end

-- Component PlaneRep18
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_0 : ∀ k : Fin 9, rowTest 18 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_1 : ∀ k : Fin 9, rowTest 18 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_2 : ∀ k : Fin 9, rowTest 18 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_3 : ∀ k : Fin 9, rowTest 18 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_4 : ∀ k : Fin 9, rowTest 18 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_5 : ∀ k : Fin 9, rowTest 18 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_6 : ∀ k : Fin 9, rowTest 18 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_7 : ∀ k : Fin 9, rowTest 18 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_8 : ∀ k : Fin 9, rowTest 18 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_9 : ∀ k : Fin 9, rowTest 18 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_10 : ∀ k : Fin 9, rowTest 18 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk18_11 : ∀ k : Fin 9, rowTest 18 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem planeRow18 : ∀ j, rowTest 18 j := blockRow (by
  intro b
  fin_cases b
  · exact chk18_0
  · exact chk18_1
  · exact chk18_2
  · exact chk18_3
  · exact chk18_4
  · exact chk18_5
  · exact chk18_6
  · exact chk18_7
  · exact chk18_8
  · exact chk18_9
  · exact chk18_10
  · exact chk18_11
)
end SymmetricTetra
end

-- Component PlaneRep19
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_0 : ∀ k : Fin 9, rowTest 19 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_1 : ∀ k : Fin 9, rowTest 19 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_2 : ∀ k : Fin 9, rowTest 19 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_3 : ∀ k : Fin 9, rowTest 19 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_4 : ∀ k : Fin 9, rowTest 19 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_5 : ∀ k : Fin 9, rowTest 19 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_6 : ∀ k : Fin 9, rowTest 19 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_7 : ∀ k : Fin 9, rowTest 19 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_8 : ∀ k : Fin 9, rowTest 19 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_9 : ∀ k : Fin 9, rowTest 19 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_10 : ∀ k : Fin 9, rowTest 19 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk19_11 : ∀ k : Fin 9, rowTest 19 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem planeRow19 : ∀ j, rowTest 19 j := blockRow (by
  intro b
  fin_cases b
  · exact chk19_0
  · exact chk19_1
  · exact chk19_2
  · exact chk19_3
  · exact chk19_4
  · exact chk19_5
  · exact chk19_6
  · exact chk19_7
  · exact chk19_8
  · exact chk19_9
  · exact chk19_10
  · exact chk19_11
)
end SymmetricTetra
end

-- Component PlaneRep38
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_0 : ∀ k : Fin 9, rowTest 38 ⟨9*0+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_1 : ∀ k : Fin 9, rowTest 38 ⟨9*1+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_2 : ∀ k : Fin 9, rowTest 38 ⟨9*2+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_3 : ∀ k : Fin 9, rowTest 38 ⟨9*3+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_4 : ∀ k : Fin 9, rowTest 38 ⟨9*4+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_5 : ∀ k : Fin 9, rowTest 38 ⟨9*5+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_6 : ∀ k : Fin 9, rowTest 38 ⟨9*6+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_7 : ∀ k : Fin 9, rowTest 38 ⟨9*7+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_8 : ∀ k : Fin 9, rowTest 38 ⟨9*8+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_9 : ∀ k : Fin 9, rowTest 38 ⟨9*9+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_10 : ∀ k : Fin 9, rowTest 38 ⟨9*10+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def chk38_11 : ∀ k : Fin 9, rowTest 38 ⟨9*11+k.val, by omega⟩ := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem planeRow38 : ∀ j, rowTest 38 j := blockRow (by
  intro b
  fin_cases b
  · exact chk38_0
  · exact chk38_1
  · exact chk38_2
  · exact chk38_3
  · exact chk38_4
  · exact chk38_5
  · exact chk38_6
  · exact chk38_7
  · exact chk38_8
  · exact chk38_9
  · exact chk38_10
  · exact chk38_11
)
end SymmetricTetra
end

-- Component PlaneRows
section
namespace SymmetricTetra
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem checked_representatives (i j : Index) (h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 38) : rowTest i j := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact planeRow0 j
  · exact planeRow1 j
  · exact planeRow2 j
  · exact planeRow3 j
  · exact planeRow6 j
  · exact planeRow17 j
  · exact planeRow18 j
  · exact planeRow19 j
  · exact planeRow38 j
end SymmetricTetra
end

-- Component Separated
section
namespace SymmetricTetra
open OMA.S_mo_19944

set_option maxRecDepth 12000 in
private def evaluate (h : Fin 4 → ℤ) : Point →ₗ[ℝ] ℝ :=
  (h 0 : ℝ) • LinearMap.proj 0 + (h 1 : ℝ) • LinearMap.proj 1 +
  (h 2 : ℝ) • LinearMap.proj 2 + (h 3 : ℝ) • LinearMap.proj 3

set_option maxRecDepth 12000 in
private theorem evaluate_point (i j : Index) (v : Vertex) :
    evaluate (normal i j) (point v) = (integerValue i j v : ℝ)/60 := by
  simp [evaluate, point, integerValue]
  ring

set_option maxRecDepth 12000 in
theorem separated_of_rows (i j : Index) (rows : rowTest i j) (h : i ≠ j) :
    ∃ L : Point →ₗ[ℝ] ℝ,
      (∀ v ∈ abstractCell i, if v ∈ abstractCell j then L (point v) = 0 else L (point v) < 0) ∧
      (∀ v ∈ abstractCell j, if v ∈ abstractCell i then L (point v) = 0 else 0 < L (point v)) := by
  refine ⟨evaluate (normal i j), ?_, ?_⟩
  · intro v hv
    rw [abstractCell] at hv
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
    have b := (rows h k).1
    rw [evaluate_point]
    by_cases h' : tetra i k ∈ abstractCell j
    · simp only [onLeft,if_pos h'] at b ⊢
      simp [b]
    · simp only [onLeft,if_neg h'] at b ⊢
      exact div_neg_of_neg_of_pos (by exact_mod_cast b) (by norm_num)
  · intro v hv
    rw [abstractCell] at hv
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
    have b := (rows h k).2
    rw [evaluate_point]
    by_cases h' : tetra j k ∈ abstractCell i
    · simp only [onRight,if_pos h'] at b ⊢
      simp [b]
    · simp only [onRight,if_neg h'] at b ⊢
      exact div_pos (by exact_mod_cast b) (by norm_num)

end SymmetricTetra
end

-- Component Intersection
section
namespace SymmetricTetra
open OMA.S_mo_19944 Set
open scoped Classical

set_option maxRecDepth 12000 in
theorem separatingHulls (s t : Set Point) (L : Point →ₗ[ℝ] ℝ)
    (hs : ∀ x ∈ s, if x ∈ t then L x = 0 else L x < 0)
    (ht : ∀ x ∈ t, if x ∈ s then L x = 0 else 0 < L x) :
    convexHull ℝ s ∩ convexHull ℝ t = convexHull ℝ (s ∩ t) := by
  classical
  let c := convexHull ℝ (s ∩ t)
  have ch : c ⊆ {x | L x = 0} := convexHull_min
    (fun x hx => by simpa [hx.2] using hs x hx.1) (convex_hyperplane L.isLinear 0)
  let a := {x | L x < 0} ∪ c
  have ca : Convex ℝ a := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy p q hp hq he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · left
      change L (p • x + q • y) < 0
      simp only [map_add,map_smul,smul_eq_mul]
      exact add_neg (mul_neg_of_pos_of_neg hp hx) (mul_neg_of_pos_of_neg hq hy)
    · left
      change L (p • x + q • y) < 0
      simp only [map_add,map_smul,smul_eq_mul,show L y = 0 from ch hy,mul_zero,add_zero]
      exact mul_neg_of_pos_of_neg hp hx
    · left
      change L (p • x + q • y) < 0
      simp only [map_add,map_smul,smul_eq_mul,show L x = 0 from ch hx,mul_zero,zero_add]
      exact mul_neg_of_pos_of_neg hq hy
    · exact Or.inr (convex_convexHull ℝ _ hx hy hp.le hq.le he)
  have hh : convexHull ℝ s ⊆ a := convexHull_min (by
    intro x hx
    by_cases hh : x ∈ t
    · exact Or.inr (subset_convexHull ℝ _ ⟨hx,hh⟩)
    · exact Or.inl (by simpa [hh] using hs x hx)) ca
  have hh' : convexHull ℝ t ⊆ {x | 0 ≤ L x} := convexHull_min (by
    intro x hx
    have hz := ht x hx
    change 0 ≤ L x
    by_cases b : x ∈ s
    · simp only [b,if_true] at hz
      exact hz.ge
    · simp only [b,if_false] at hz
      exact hz.le) (convex_halfSpace_ge L.isLinear 0)
  apply Set.Subset.antisymm
  · intro x hx
    exact (hh hx.1).resolve_left (fun hneg => (not_lt_of_ge (show 0 ≤ L x from hh' hx.2)) (show L x < 0 from hneg))
  · exact fun x hx => ⟨convexHull_mono Set.inter_subset_left hx,convexHull_mono Set.inter_subset_right hx⟩

set_option maxRecDepth 12000 in
theorem hull_inter_of_sep (allSep : ∀ i j : Index, i ≠ j → ∃ L : Point →ₗ[ℝ] ℝ,
    (∀ v ∈ abstractCell i, if v ∈ abstractCell j then L (point v) = 0 else L (point v) < 0) ∧
    (∀ v ∈ abstractCell j, if v ∈ abstractCell i then L (point v) = 0 else 0 < L (point v))) (i j : Index) :
    convexHull ℝ (cell i : Set Point) ∩ convexHull ℝ (cell j : Set Point) =
    convexHull ℝ (↑(cell i ∩ cell j) : Set Point) := by
  classical
  by_cases h : i = j
  · subst j
    simp
  obtain ⟨L,hl,hr⟩ := allSep i j h
  rw [Finset.coe_inter]
  apply separatingHulls _ _ L
  · intro x hx
    rw [cell_eq] at hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    simpa only [cell_eq, Finset.mem_coe, Finset.mem_image, point_injective.eq_iff, exists_prop,
      exists_eq_right] using hl v hv
  · intro x hx
    rw [cell_eq] at hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    simpa only [cell_eq, Finset.mem_coe, Finset.mem_image, point_injective.eq_iff, exists_prop,
      exists_eq_right] using hr v hv
end SymmetricTetra
end

-- Component ShellGeneric
section
namespace ShellCount
open Finset
variable {V : Type} [DecidableEq V]

def intervalScore (u t : Finset V) : ℤ :=
  ∑ f ∈ t.powerset, if u ⊆ f then (-1 : ℤ) ^ (t.card - f.card) else 0

theorem intervalScore_nonneg (u t : Finset V) : 0 ≤ intervalScore u t := by
  induction t using Finset.induction_on generalizing u with
  | empty =>
    simp only [intervalScore, powerset_empty, sum_singleton, card_empty, Nat.sub_self, pow_zero]
    split <;> norm_num
  | @insert a t ha ih =>
    unfold intervalScore
    rw [sum_powerset_insert ha]
    by_cases h : a ∈ u
    · have z : (∑ f ∈ t.powerset,
            if u ⊆ f then (-1 : ℤ) ^ ((insert a t).card - f.card) else 0) = 0 := by
        apply sum_eq_zero
        intro f hf
        exact if_neg (fun huf => ha (mem_powerset.mp hf (huf h)))
      rw [z, zero_add]
      convert ih (u.erase a) using 1
      unfold intervalScore
      apply sum_congr rfl
      intro f hf
      have haf := notMem_mono (mem_powerset.mp hf) ha
      have m : (u ⊆ insert a f) ↔ (u.erase a ⊆ f) := by
        constructor
        · intro huf z hz
          exact (mem_insert.mp (huf (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
        · intro hu z hz
          by_cases eq : z = a
          · simp [eq]
          · exact mem_insert_of_mem (hu (mem_erase.mpr ⟨eq,hz⟩))
      simp [m, card_insert_of_notMem ha, card_insert_of_notMem haf]
    · rw [← sum_add_distrib]
      have z : (∑ f ∈ t.powerset, ((if u ⊆ f then (-1 : ℤ) ^ ((insert a t).card - f.card) else 0) +
          (if u ⊆ insert a f then (-1 : ℤ) ^ ((insert a t).card - (insert a f).card) else 0))) = 0 := by
        apply sum_eq_zero
        intro f hf
        have ht := mem_powerset.mp hf
        have haf := notMem_mono ht ha
        have m : (u ⊆ insert a f) ↔ u ⊆ f := by
          constructor
          · intro hu z hz
            exact (mem_insert.mp (hu hz)).resolve_left (fun eq => h (eq ▸ hz))
          · exact fun u' => u'.trans (subset_insert ..)
        simp only [m]
        by_cases hu : u ⊆ f
        · have hc := card_le_card ht
          have hd : t.card + 1 - f.card = (t.card - f.card) + 1 := by omega
          simp [hu,card_insert_of_notMem ha,card_insert_of_notMem haf,hd,pow_succ]
        · simp [hu]
      rw [z]

def subfaces (a : ℕ → Finset V) (j : ℕ) : Finset (Finset V) :=
  (range j).biUnion (fun i => (a i).powerset)

def gauge (faces : Finset (Finset V)) (w : Finset V) : ℤ :=
  ∑ f ∈ faces, if w ⊆ f then (-1 : ℤ) ^ (4 - f.card) else 0

theorem prefix_nonneg {a : ℕ → Finset V} {N : ℕ}
    (sz : ∀ i < N, (a i).card = 4)
    (shell : ∀ i j, i < j → j < N → ∃ k < j,
      a i ∩ a j ⊆ a k ∩ a j ∧ (a k ∩ a j).card = 3)
    (w : Finset V) : ∀ j ≤ N, 0 ≤ gauge (subfaces a j) w := by
  intro j hj
  induction j with
  | zero => simp [gauge, subfaces]
  | succ j ih =>
    have hjn : j < N := by omega
    have prev := ih (by omega)
    let t := a j
    let old := subfaces a j
    let r := t.filter (fun v => ∃ k ∈ range j, t.erase v ⊆ a k)
    have newfaces : ∀ f ∈ t.powerset, f ∉ old ↔ r ⊆ f := by
      intro f hft'
      have hft := mem_powerset.mp hft'
      constructor
      · intro hn v hvr
        by_contra hvf
        obtain ⟨_, k,hk, hv⟩ := mem_filter.mp hvr
        apply hn
        apply mem_biUnion.mpr
        refine ⟨k,hk,mem_powerset.mpr ?_⟩
        exact fun x hx => hv (mem_erase.mpr ⟨fun e => hvf (e ▸ hx), hft hx⟩)
      · intro hr ho
        obtain ⟨i,hi,hip⟩ := mem_biUnion.mp ho
        obtain ⟨k,hk,hik,hcard⟩ := shell i j (mem_range.mp hi) hjn
        have hsub : a k ∩ t ⊆ t := inter_subset_right
        have hlt : (a k ∩ t).card < t.card := by rw [hcard, sz j hjn]; decide
        obtain ⟨v,hvt,hvnot⟩ := exists_mem_notMem_of_card_lt_card hlt
        have hsuberase : a k ∩ t ⊆ t.erase v :=
          fun x hx => mem_erase.mpr ⟨fun eq => hvnot (eq ▸ hx), hsub hx⟩
        have heq : a k ∩ t = t.erase v := eq_of_subset_of_card_le hsuberase (by
          rw [card_erase_of_mem hvt, sz j hjn, hcard])
        have hvR : v ∈ r := mem_filter.mpr ⟨hvt,k,mem_range.mpr hk,heq.symm ▸ inter_subset_left⟩
        have hvf := hr hvR
        exact hvnot (hik (mem_inter.mpr ⟨mem_powerset.mp hip hvf,hft hvf⟩))
    have hu : subfaces a (j+1) = old ∪ (t.powerset \ old) := by
      simp [subfaces, old, t, range_add_one, union_sdiff_self_eq_union, union_comm]
    rw [hu]
    unfold gauge
    rw [sum_union (show Disjoint old (t.powerset \ old) from Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha))]
    apply add_nonneg prev
    by_cases hw : w ⊆ t
    · have eq : (∑ f ∈ t.powerset \ old, if w ⊆ f then (-1 : ℤ) ^ (4-f.card) else 0) =
          intervalScore (r ∪ w) t := by
        unfold intervalScore
        rw [sdiff_eq_filter, sum_filter]
        apply sum_congr rfl
        intro f hf
        simp only [newfaces f hf, union_subset_iff, show t.card = 4 from sz j hjn]
        split_ifs <;> simp_all
      rw [eq]
      exact intervalScore_nonneg _ _
    · have eq : (∑ f ∈ t.powerset \ old, if w ⊆ f then (-1 : ℤ) ^ (4-f.card) else 0) = 0 := by
        apply sum_eq_zero
        intro f hf
        exact if_neg (fun h => hw (h.trans (mem_powerset.mp (mem_sdiff.mp hf).1)))
      rw [eq]

end ShellCount
end

-- Component ShellFinal
section
namespace SymmetricTetra
open OMA.S_mo_19944 Finset ShellCount

set_option maxRecDepth 15000 in
private noncomputable def indexEquiv : Index ≃ facets := Equiv.ofBijective
  (fun i => ⟨cell i, mem_image_of_mem _ (mem_univ i)⟩) ⟨
    fun _ _ h => cell_injective (congrArg Subtype.val h),
    fun ⟨_,hs⟩ => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hs
      exact ⟨j,rfl⟩⟩

set_option maxRecDepth 15000 in
private theorem cell_entries (i : Index) : (indexEquiv i).val = cell i := rfl

set_option maxRecDepth 15000 in
theorem noShell_of_counts
    (bad : ∀ i : Index, ∃ W : Finset Vertex,
      gauge ((Finset.univ.erase i).biUnion (fun k => (abstractCell k).powerset)) W < 0) :
    ¬ IsShellable facets := by
  classical
  rintro ⟨e,he⟩
  have size : facets.card = 108 := by simpa using (Fintype.card_congr indexEquiv).symm
  let toOrder : Fin 108 ≃ Fin facets.card := finCongr size.symm
  let perm := (toOrder.trans e).trans indexEquiv.symm
  have cell_perm (i : Fin 108) : (e (toOrder i)).val = cell (perm i) := by
    rw [← cell_entries]
    congr 1
    exact (indexEquiv.apply_symm_apply _).symm
  let a (n : ℕ) := if h : n < 108 then abstractCell (perm ⟨n,h⟩) else ∅
  have act (i : Fin 108) : a i = abstractCell (perm i) := dif_pos i.isLt
  have ss : ∀ i < 108, (a i).card = 4 := fun i hi => by
    rw [show a i = abstractCell (perm ⟨i,hi⟩) from dif_pos hi, abstractCell_card]
  have sh : ∀ i j, i < j → j < 108 → ∃ k < j, a i ∩ a j ⊆ a k ∩ a j ∧ (a k ∩ a j).card = 3 := by
    intro i j hij hj
    let I : Fin 108 := ⟨i,by omega⟩
    let J : Fin 108 := ⟨j,hj⟩
    obtain ⟨k,hk,hsub,hsz⟩ := he (toOrder I) (toOrder J) hij
    let K := toOrder.symm k
    rw [← toOrder.apply_symm_apply k] at hsub hsz
    simp only [cell_perm, cell_eq, ← Finset.image_inter _ _ point_injective] at hsub hsz
    refine ⟨K.val,hk,?_,?_⟩
    · change a I ∩ a J ⊆ a K ∩ a J
      rw [act,act,act]
      exact (Finset.image_subset_image_iff point_injective).1 hsub
    · change (a K ∩ a J).card = 3
      rw [act,act]
      simpa only [card_image_of_injective _ point_injective] using hsz
  let z : Fin 108 := ⟨107,by decide⟩
  obtain ⟨W,hW⟩ := bad (perm z)
  have old : subfaces a 107 = (Finset.univ.erase (perm z)).biUnion (fun k => (abstractCell k).powerset) := by
    ext f
    simp only [subfaces, mem_biUnion, mem_erase, mem_univ, and_true, mem_range]
    constructor
    · rintro ⟨i,hi,hf⟩
      let I : Fin 108 := ⟨i,by omega⟩
      refine ⟨perm I, fun h => ?_, ?_⟩
      · have hh := congrArg Fin.val (perm.injective h)
        change i = 107 at hh
        omega
      · simpa only [← act I] using hf
    · rintro ⟨k,hk,hf⟩
      let I := perm.symm k
      have ne : I ≠ z := fun h => hk (by simpa [I] using congrArg perm h)
      have neq : I.val ≠ 107 := fun h => ne (Fin.ext h)
      refine ⟨I.val, by have := I.isLt; omega, ?_⟩
      simpa only [act, I, Equiv.apply_symm_apply] using hf
  exact (not_lt_of_ge (prefix_nonneg ss sh W 107 (by decide))) (old ▸ hW)

end SymmetricTetra
end

-- Component FaceData
section
namespace SymmetricTetra
open Finset ShellCount

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
abbrev FaceId := Fin 534
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
abbrev Mask := Fin 16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def maskSet (m : Mask) : Finset (Fin 4) := univ.filter (fun k => m.val.testBit k.val)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def facePart (i : Index) (m : Mask) : Finset Vertex := (maskSet m).image (tetra i)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def faceRows : Array ℕ := #[0, 1, 2, 3, 242, 243, 4, 5, 6, 7, 370, 371, 36, 37, 245, 246, 247, 38, 39, 279, 374, 375, 116, 117, 118, 119, 388, 389, 390, 391, 710, 711, 884, 885, 886, 887, 900, 901, 997, 902, 903, 918, 919, 999, 260, 261, 262, 263, 378, 379, 380, 381, 382, 383, 716, 717, 718, 719, 908, 909, 910, 911, 40, 41, 249, 250, 251, 42, 43, 283, 44, 45, 253, 254, 255, 46, 47, 287, 150, 151, 268, 269, 270, 271, 478, 479, 120, 121, 122, 123, 124, 125, 126, 127, 1113, 892, 893, 894, 895, 924, 925, 1115, 926, 927, 940, 941, 1117, 942, 943, 1119, 140, 141, 142, 143, 158, 159, 68, 69, 70, 71, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 166, 167, 1079, 8, 9, 10, 11, 421, 12, 13, 14, 15, 422, 423, 342, 343, 503, 392, 393, 394, 395, 396, 397, 398, 399, 1205, 1206, 1207, 1142, 1143, 1367, 56, 57, 297, 409, 58, 59, 299, 410, 411, 953, 1017, 730, 731, 1018, 1019, 1178, 1179, 330, 331, 413, 414, 415, 955, 734, 735, 60, 61, 301, 62, 63, 303, 957, 1067, 334, 335, 959, 972, 973, 1021, 1133, 1022, 1023, 1182, 1183, 974, 975, 1135, 990, 991, 1071, 76, 77, 78, 79, 1037, 1038, 1039, 174, 175, 1087, 316, 317, 429, 318, 319, 430, 431, 350, 351, 511, 748, 749, 750, 751, 1213, 1214, 1215, 1150, 1151, 1375, 24, 25, 26, 27, 521, 90, 91, 362, 363, 523, 92, 93, 94, 95, 28, 29, 30, 31, 525, 110, 111, 366, 367, 527, 620, 621, 622, 623, 184, 185, 1049, 1193, 1050, 1051, 1195, 186, 187, 1099, 188, 189, 1053, 1197, 1054, 1055, 1199, 190, 191, 1103, 1228, 1229, 1230, 1231, 1244, 1245, 1246, 1247, 440, 441, 442, 443, 490, 491, 1385, 1162, 1163, 1387, 444, 445, 446, 447, 460, 461, 462, 463, 494, 495, 1389, 1166, 1167, 1391, 796, 797, 798, 799, 212, 213, 585, 214, 215, 587, 588, 589, 590, 591, 604, 605, 606, 607, 230, 231, 548, 549, 761, 550, 551, 763, 764, 765, 766, 767, 566, 567, 780, 781, 782, 783, 1256, 1257, 1413, 1258, 1259, 1415, 1260, 1261, 1262, 1263, 1276, 1277, 1278, 1279, 1430, 1431, 808, 809, 1401, 1402, 1403, 810, 811, 1515, 1637, 812, 813, 1405, 1406, 1407, 814, 815, 1519, 828, 829, 830, 831, 1639, 1420, 1421, 1422, 1423, 1534, 1535, 1438, 1439, 536, 537, 633, 538, 539, 634, 635, 1483, 540, 541, 637, 542, 543, 638, 639, 1487, 1669, 652, 653, 654, 655, 1671, 556, 557, 558, 559, 1502, 1503, 574, 575, 1564, 1565, 1645, 1566, 1567, 1647, 200, 201, 1289, 202, 203, 1290, 1291, 1451, 204, 205, 1293, 206, 207, 1294, 1295, 1455, 1705, 220, 221, 222, 223, 1470, 1471, 238, 239, 1308, 1309, 1310, 1311, 1707, 1580, 1581, 1709, 1582, 1583, 1711, 1548, 1549, 1677, 1550, 1551, 1679, 664, 665, 841, 1321, 1593, 666, 667, 1322, 1323, 842, 843, 668, 669, 670, 671, 844, 845, 846, 847, 1324, 1325, 1326, 1327, 860, 861, 1595, 1659, 862, 863, 878, 879, 684, 685, 1597, 686, 687, 1691, 702, 703, 1598, 1599, 1663, 1340, 1341, 1613, 1342, 1343, 1725, 1358, 1359, 1614, 1615, 1727, 1630, 1631, 1695]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def faceHost (q : FaceId) : Index := ⟨faceRows[q.val]! / 16 % 108, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def faceMask (q : FaceId) : Mask := ⟨faceRows[q.val]! % 16,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def listedFace (q : FaceId) : Finset Vertex := facePart (faceHost q) (faceMask q)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def posRows : Array ℕ := #[197151317017411077830933459571960477201431790592, 364302530671080362657784955689029971564998689792, 108575456122097582565123921566333145837803144192, 267154815390229984944674630879530074292688520192, 301442245194438210013255101152815361083486241792, 358587959264126005785207034237025115046221448192, 368588455138926864818394556895197807574639444992, 132862388689073539129887555348294147576501896192, 161435245723864813620755643273463618692676846592, 164292528702429148394495384501376096039094715392, 308585452640869836417448184185591135973217928192, 405733166559277110588098640699795182834331681792, 640030599694616035091655928218002449976333960192, 651459743870991240567541969275900547180651348992, 657174309828121209456886679758139325023904596992, 105718174504662715476375981321672857733971314688, 118575960171648016993051548932886363775269079040, 110002705175934308205388636316066330218632054784, 268582064444066710584939345629263258673517430784, 317157315201116013379146344903552876489304180736, 274298024197780684298937641050976680986741311488, 322871881158255078929198286070662462725806884864, 371445739478620667277126089652406136408993957888, 75716674619439016422735809590970292111084097536, 215723674090043597053459065627424309789084094464, 255725673937446840860152830737893225057604341760, 320014599540809817105528474344911027521204523008, 438591958961610439547887293643446937428730843136, 444306530368568694446060908628646223060316196864, 121433244511348313625808048545829475746012205056, 447163813347133029219800642766091447081073905664, 324299130212091804569463000820396773006542639104, 372872989893586860602382598294924256691701682176, 588599457031944964656335658572409267571585454080, 607171815467017988754938751749579264010737422336, 612886381424147957644283457504839872920776871936, 472879387403398947961169545530385925991863162880, 478593958810357202859343199513233990511293896704, 378588959188496784307412178669124963427340523520, 591456741371638767115067192514820903131030755328, 600028601208322768817190135905222895348626757632, 702890886533672705745218987645306564123650168832, 732892385057744848281091744155288284254659680256, 737178309525595248467297053076741355324116572160, 81431246026401168081330409777156417633654941696, 260011599766424110051333283435073424494539319296, 330015102229238579904607449132319399789130164224, 495737673031252757043534114145374411625592793088, 504309530141690139390794622303240457666277943296, 458592958885981221869330403281989865613907994624, 550026097310022971125185329123475920143658264576, 557169315656096876786518677419309178484252747776, 708605457940636158012091491409532962711000852480, 722891883733114403898448003009792876119605651456, 725749166711683936039648679978251489985708435456, 140005602947775254511787617173435283174892515328, 87145817433364620349440842944959428555108790272, 147148815844019576090077400079243750160509972480, 154292030102722592080255364300680612148792012800, 275725277335009707220535461078827705009082216448, 290013094205791609890685349122682001909769842688, 294299018673645906834835758437264888548080758784, 180007602796522020362260840931115994644282890240, 284298529609787215731339135184817994798232262656, 305728173745680911287459127883869491197590394880, 401447243452560076112480832204669992281793648640, 295726267727482632475100474367590819553744017408, 310012704416971987806197295491142136942643140608, 407160415613113836228363355449530619030006683648, 155719279156559317726709779246844075604910827520, 291440344620757803215941857765204625795326175232, 337158311036807467513396345786017073885945554944, 451449741898367934435385630377592259752128178176, 287155815310610485876300400691202553749138604032, 402874492506396801752745546954403176664770052096, 334301030780474784465771487252735559885905756160, 412876387630265807659604340428491054846159388672, 418590959037233156683184054177530194638294515712, 518595958659105268050446104291807279181826392064, 524310530066063522948619776004301412630091825152, 642887884034309837550387470429168242503924613120, 662888886684910349048857631972504217077814427648, 714320029347591814227772586835960861699671621632, 748607456426882647937275553107657701955324641280, 752893380894740844174672275093886315531012702208, 338585562812905724673311855774422027397704486912, 452876992313334127760642139020113757738851405824, 547168815692588104036437385327820775539708301312, 564312529914792096726743174522829054330674384896, 570027095871924663032167751466519878198162919424, 644315133088146563190652185178908182322849370112, 654317028210686341101726073414660508922163613696, 592883990425475492755331907264563094770170333184, 610029099806713089289122855888339225744718825472, 551453347724989164450441837766005299492006543360, 567169814254487197259689337441710889162760142848, 680032599543345904392580279385330070906864826368, 620029599770243948319325758713709177244091578368, 671460742432916320631812446200681319883211962368, 740035593865303342421371447243006965908116764672, 755750665234438543391348908246532554789465782272, 760036589702291542261284682673616688097033091072, 621456848824081972036280988429514127319247337472, 741462842919140068061636161992742402090906925056, 681459848597183928109535509101144028185570322432, 761463838756130864052454544915737150086376073216, 672887991486754344358671196230770438061762582528, 757177917010535502478287724567322511350408976384]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def position (i : Index) (m : Mask) : FaceId := ⟨((posRows[i.val]! >>> (10*m.val)) % 1024) % 534, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def punches : Array ℕ := #[3, 4, 8, 10, 11, 12, 13, 14, 15, 23, 24, 25, 27]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def probe (p : Fin 13) : Finset Vertex :=
  let n := punches[p.val]!
  if h : n < 27 then {⟨n,h⟩} else ∅
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def oppRows : Array ℕ := #[7, 7, 4, 12, 12, 0, 12, 5, 12, 5, 12, 6, 12, 11, 11, 4, 4, 4, 12, 12, 12, 12, 7, 3, 8, 12, 12, 1, 12, 12, 8, 12, 7, 12, 10, 10, 12, 0, 12, 12, 12, 0, 12, 0, 3, 12, 12, 12, 1, 12, 12, 12, 1, 12, 1, 5, 3, 5, 12, 12, 12, 12, 6, 12, 12, 6, 12, 12, 6, 3, 12, 12, 8, 12, 12, 12, 2, 12, 12, 2, 12, 12, 2, 12, 2, 12, 8, 12, 9, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 10, 11, 11, 9, 9]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def whichProbe (i : Index) : Fin 13 := ⟨oppRows[i.val]! % 13,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def adjRows : Array ℕ := #[17171, 17174, 4244497, 4261138, 10536228, 8487589, 82086, 14812343, 4310205, 18990146, 23118403, 21153348, 23283546, 27461467, 29558504, 31721629, 33802781, 35948418, 35965443, 297638, 33900859, 46467487, 44400800, 48647852, 50794286, 48664493, 57036719, 54988208, 50777905, 48482363, 50826824, 67521813, 65540246, 67670492, 71848413, 73945446, 9000027, 11080869, 39949276, 80352604, 76142048, 78288297, 82466279, 84563243, 92657336, 93031622, 51075271, 55319005, 57399856, 96934238, 103602910, 99392353, 101538612, 105716587, 107813558, 115465407, 118168901, 120446281, 118382149, 61808276, 122609350, 17751618, 131080394, 116400457, 131064269, 131097162, 19980221, 143695882, 141631627, 118580026, 145449916, 152147797, 150081366, 120774613, 131278529, 160589653, 158509004, 135440474, 158591199, 160672079, 162818522, 164899426, 167045714, 169126505, 171223508, 181560775, 179678152, 181808350, 185986271, 188083306, 162973264, 76973792, 81219751, 100077921, 104328114, 165129314, 85390056, 108491238, 200569450, 205075175, 207155947, 202961513, 214496225, 215602531, 218346720, 219834853, 188397026, 223180260]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def neighbor (i : Index) (k : Fin 4) : Index := ⟨((adjRows[i.val]! >>> (7*k.val)) % 128) % 108, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def wt (w f : Finset Vertex) : ℤ := if w ⊆ f then (-1 : ℤ) ^ (4 - f.card) else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def found (i : Index) (m : Mask) : Prop := listedFace (position i m) = facePart i m
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
instance (i : Index) (m : Mask) : Decidable (found i m) := by unfold found; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def adjOK (i : Index) (k : Fin 4) : Prop :=
  let t := (abstractCell i).erase (tetra i k)
  probe (whichProbe i) ⊆ t → neighbor i k ≠ i ∧ t ⊆ abstractCell (neighbor i k)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
instance (i : Index) (k : Fin 4) : Decidable (adjOK i k) := by unfold adjOK; infer_instance
end SymmetricTetra
end

-- Component ShellCountedCore
section
open scoped Classical
namespace SymmetricTetra
open Finset ShellCount

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mask_surj : ∀ S : Finset (Fin 4), ∃ m : Mask, maskSet m = S := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem face_part_surj (i : Index) {f : Finset Vertex} (h : f ⊆ abstractCell i) :
    ∃ m, facePart i m = f := by
  let S := univ.filter fun k => tetra i k ∈ f
  obtain ⟨m,hm⟩ := mask_surj S
  refine ⟨m, ?_⟩
  rw [facePart,hm]
  ext v
  constructor
  · intro hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hk).2
  · intro hv
    have hv' := h hv
    rw [abstractCell] at hv'
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv'
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def full := univ.biUnion (fun i : Index => (abstractCell i).powerset)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem full_list (pos : ∀ i m, found i m) : full = univ.image listedFace := by
  ext f
  constructor
  · intro hf
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
    obtain ⟨m,rfl⟩ := face_part_surj i (mem_powerset.mp hi)
    exact mem_image.mpr ⟨position i m,mem_univ _, pos i m⟩
  · intro hf
    obtain ⟨q,_,rfl⟩ := mem_image.mp hf
    apply mem_biUnion.mpr
    refine ⟨faceHost q,mem_univ _,mem_powerset.mpr ?_⟩
    exact image_subset_image (subset_univ _)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem full_zero (pos : ∀ i m, found i m)
    (ordered : ∀ q : Fin 533, faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ))
    (weights : ∀ z, (∑ q : FaceId, wt (probe z) (listedFace q)) = 0) (z : Fin 13) : ShellCount.gauge full (probe z) = 0 := by
  have hi : Function.Injective listedFace := by
    have hh : StrictMono (fun q : FaceId => faceKey (listedFace q)) := Fin.strictMono_iff_lt_succ.mpr ordered
    exact fun _ _ h => hh.injective (congrArg faceKey h)
  rw [full_list pos, ShellCount.gauge, sum_image (fun _ _ _ _ h => hi h)]
  exact weights z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem probe_in (i : Index) : probe (whichProbe i) ⊆ abstractCell i := by
  revert i
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem badGaugeOf (pos : ∀ i m, found i m)
    (adj : ∀ i k, adjOK i k)
    (ordered : ∀ q : Fin 533, faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ))
    (weights : ∀ z, (∑ q : FaceId, wt (probe z) (listedFace q)) = 0) (i : Index) : ∃ W : Finset Vertex,
    ShellCount.gauge ((univ.erase i).biUnion fun k => (abstractCell k).powerset) W < 0 := by
  let W := probe (whichProbe i)
  let t := abstractCell i
  let old := (univ.erase i).biUnion (fun k => (abstractCell k).powerset)
  have ot : t ∉ old := by
    intro h
    obtain ⟨j,hj,htj⟩ := mem_biUnion.mp h
    have hsub := mem_powerset.mp htj
    have he : t = abstractCell j := eq_of_subset_of_card_le hsub (by rw [abstractCell_card,show t.card = 4 from abstractCell_card i])
    exact (ne_of_mem_erase hj) (abstractCell_injective he.symm)
  have fullW : full.filter (fun f => W ⊆ f) = insert t (old.filter (fun f => W ⊆ f)) := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfull,hW⟩ := mem_filter.mp hf
      obtain ⟨j,hj,hfj⟩ := mem_biUnion.mp hfull
      by_cases hji : j = i
      · subst j
        have hft := mem_powerset.mp hfj
        by_cases eq : f = t
        · exact mem_insert.mpr (Or.inl eq)
        · obtain ⟨v,hvt,hvf⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hft,eq⟩))
          change v ∈ abstractCell i at hvt
          rw [abstractCell] at hvt
          obtain ⟨k,_,rfl⟩ := mem_image.mp hvt
          have hface : f ⊆ t.erase (tetra i k) := fun u hu =>
            mem_erase.mpr ⟨fun e => hvf (e ▸ hu),hft hu⟩
          obtain ⟨hne,hadj⟩ := adj i k (hW.trans hface)
          exact mem_insert_of_mem (mem_filter.mpr ⟨mem_biUnion.mpr
            ⟨neighbor i k,mem_erase.mpr ⟨hne,mem_univ _⟩,mem_powerset.mpr (hface.trans hadj)⟩,hW⟩)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hji,hj⟩,hfj⟩,hW⟩)
    · intro h
      rcases mem_insert.mp h with rfl|hf
      · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,mem_powerset.mpr (Subset.rfl)⟩,probe_in i⟩
      · obtain ⟨hfo,hW⟩ := mem_filter.mp hf
        obtain ⟨j,hj,hfj⟩ := mem_biUnion.mp hfo
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hfj⟩,hW⟩
  have oldW : t ∉ old.filter (fun f => W ⊆ f) := fun ht => ot (mem_filter.mp ht).1
  have eq : ShellCount.gauge full W = 1 + ShellCount.gauge old W := by
    unfold ShellCount.gauge
    rw [← sum_filter, ← sum_filter, fullW, sum_insert oldW]
    simp [show t.card = 4 from abstractCell_card i]
  refine ⟨W, ?_⟩
  have zero := full_zero pos ordered weights (whichProbe i)
  change ShellCount.gauge full W = 0 at zero
  change ShellCount.gauge old W < 0
  omega

end SymmetricTetra
end

-- Component FaceBlocks
section
namespace SymmetricTetra
open Finset ShellCount
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem blocks {M N : ℕ} (P : Fin (M*N) → Prop)
    (h : ∀ b : Fin M, ∀ k : Fin N, P (finProdFinEquiv (b,k))) : ∀ i, P i := by
  intro i
  obtain ⟨⟨b,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact h b k
end SymmetricTetra
end

-- Component positionsChecked
section
namespace SymmetricTetra
open Finset ShellCount
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart0 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((0 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart1 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((1 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart2 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((2 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart3 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((3 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart4 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((4 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart5 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((5 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart6 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((6 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart7 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((7 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart8 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((8 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart9 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((9 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart10 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((10 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart11 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((11 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart12 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((12 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart13 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((13 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart14 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((14 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart15 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((15 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart16 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((16 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart17 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((17 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart18 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((18 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart19 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((19 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart20 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((20 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart21 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((21 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart22 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((22 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart23 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((23 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart24 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((24 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart25 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((25 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def positionsCheckedPart26 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ m, found q m) (finProdFinEquiv ((26 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def positionsChecked : ∀ q : Fin 108, ∀ m, found q m := blocks (M := 27) (N := 4) _ (by
  intro k
  fin_cases k
  · exact positionsCheckedPart0
  · exact positionsCheckedPart1
  · exact positionsCheckedPart2
  · exact positionsCheckedPart3
  · exact positionsCheckedPart4
  · exact positionsCheckedPart5
  · exact positionsCheckedPart6
  · exact positionsCheckedPart7
  · exact positionsCheckedPart8
  · exact positionsCheckedPart9
  · exact positionsCheckedPart10
  · exact positionsCheckedPart11
  · exact positionsCheckedPart12
  · exact positionsCheckedPart13
  · exact positionsCheckedPart14
  · exact positionsCheckedPart15
  · exact positionsCheckedPart16
  · exact positionsCheckedPart17
  · exact positionsCheckedPart18
  · exact positionsCheckedPart19
  · exact positionsCheckedPart20
  · exact positionsCheckedPart21
  · exact positionsCheckedPart22
  · exact positionsCheckedPart23
  · exact positionsCheckedPart24
  · exact positionsCheckedPart25
  · exact positionsCheckedPart26
)
end SymmetricTetra
end

-- Component adjChecked
section
namespace SymmetricTetra
open Finset ShellCount
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart0 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((0 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart1 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((1 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart2 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((2 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart3 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((3 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart4 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((4 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart5 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((5 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart6 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((6 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart7 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((7 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart8 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((8 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart9 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((9 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart10 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((10 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart11 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((11 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart12 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((12 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart13 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((13 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart14 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((14 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart15 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((15 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart16 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((16 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart17 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((17 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart18 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((18 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart19 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((19 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart20 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((20 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart21 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((21 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart22 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((22 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart23 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((23 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart24 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((24 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart25 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((25 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def adjCheckedPart26 : ∀ t : Fin 4, (fun (q : Fin 108) => ∀ k, adjOK q k) (finProdFinEquiv ((26 : Fin 27),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def adjChecked : ∀ q : Fin 108, ∀ k, adjOK q k := blocks (M := 27) (N := 4) _ (by
  intro k
  fin_cases k
  · exact adjCheckedPart0
  · exact adjCheckedPart1
  · exact adjCheckedPart2
  · exact adjCheckedPart3
  · exact adjCheckedPart4
  · exact adjCheckedPart5
  · exact adjCheckedPart6
  · exact adjCheckedPart7
  · exact adjCheckedPart8
  · exact adjCheckedPart9
  · exact adjCheckedPart10
  · exact adjCheckedPart11
  · exact adjCheckedPart12
  · exact adjCheckedPart13
  · exact adjCheckedPart14
  · exact adjCheckedPart15
  · exact adjCheckedPart16
  · exact adjCheckedPart17
  · exact adjCheckedPart18
  · exact adjCheckedPart19
  · exact adjCheckedPart20
  · exact adjCheckedPart21
  · exact adjCheckedPart22
  · exact adjCheckedPart23
  · exact adjCheckedPart24
  · exact adjCheckedPart25
  · exact adjCheckedPart26
)
end SymmetricTetra
end

-- Component sortedChecked
section
namespace SymmetricTetra
open Finset ShellCount
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart0 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((0 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart1 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((1 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart2 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((2 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart3 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((3 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart4 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((4 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart5 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((5 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart6 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((6 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart7 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((7 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart8 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((8 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart9 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((9 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart10 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((10 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart11 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((11 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart12 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((12 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart13 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((13 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart14 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((14 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart15 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((15 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart16 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((16 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart17 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((17 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart18 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((18 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart19 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((19 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart20 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((20 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart21 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((21 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart22 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((22 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart23 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((23 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart24 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((24 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart25 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((25 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart26 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((26 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart27 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((27 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart28 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((28 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart29 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((29 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart30 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((30 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart31 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((31 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart32 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((32 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart33 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((33 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart34 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((34 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart35 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((35 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart36 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((36 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart37 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((37 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart38 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((38 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart39 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((39 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def sortedCheckedPart40 : ∀ t : Fin 13, (fun (q : Fin 533) => faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ)) (finProdFinEquiv ((40 : Fin 41),t)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def sortedChecked : ∀ q : Fin 533, faceKey (listedFace q.castSucc) < faceKey (listedFace q.succ) := blocks (M := 41) (N := 13) _ (by
  intro k
  fin_cases k
  · exact sortedCheckedPart0
  · exact sortedCheckedPart1
  · exact sortedCheckedPart2
  · exact sortedCheckedPart3
  · exact sortedCheckedPart4
  · exact sortedCheckedPart5
  · exact sortedCheckedPart6
  · exact sortedCheckedPart7
  · exact sortedCheckedPart8
  · exact sortedCheckedPart9
  · exact sortedCheckedPart10
  · exact sortedCheckedPart11
  · exact sortedCheckedPart12
  · exact sortedCheckedPart13
  · exact sortedCheckedPart14
  · exact sortedCheckedPart15
  · exact sortedCheckedPart16
  · exact sortedCheckedPart17
  · exact sortedCheckedPart18
  · exact sortedCheckedPart19
  · exact sortedCheckedPart20
  · exact sortedCheckedPart21
  · exact sortedCheckedPart22
  · exact sortedCheckedPart23
  · exact sortedCheckedPart24
  · exact sortedCheckedPart25
  · exact sortedCheckedPart26
  · exact sortedCheckedPart27
  · exact sortedCheckedPart28
  · exact sortedCheckedPart29
  · exact sortedCheckedPart30
  · exact sortedCheckedPart31
  · exact sortedCheckedPart32
  · exact sortedCheckedPart33
  · exact sortedCheckedPart34
  · exact sortedCheckedPart35
  · exact sortedCheckedPart36
  · exact sortedCheckedPart37
  · exact sortedCheckedPart38
  · exact sortedCheckedPart39
  · exact sortedCheckedPart40
)
end SymmetricTetra
end

-- Component WeightData
section
namespace SymmetricTetra

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockWt (b : Fin 89) (p : Fin 13) : ℤ :=
  ∑ k : Fin 6, wt (probe p) (listedFace (finProdFinEquiv (b,k)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def weightsRows : Array ℕ := #[9520900167075897608, 9520900167075897608, 11826743176289591561, 7215057157862203654, 9520900167075897608, 9520900167075897576, 11826743176289592584, 7215057157862201608, 9520900167075897608, 9520900167075897608, 11826743176291688712, 7215057157860106503, 9520900167075897609, 9520900167075897608, 9520900167075897608, 11826743176356701448, 7215057157795093768, 7215057157795029256, 11826743176356765960, 9520900167075897608, 9520900167075896584, 9520900167074850056, 9520900167075897607, 9520900167075864841, 9520900167075897608, 11826745375346401544, 9520897967985533192, 9520900167075897607, 11826743176289591528, 7215057157862169864, 7215057157861122344, 7215057157860073737, 9520900167010951432, 9520900167075898632, 11826743176357781768, 7215057155713671432, 9520900100506001671, 11826743245009101065, 7215054958838947080, 11826745375346402568, 11826743176289624328, 7215057157862138120, 7215057089142726919, 11826743245009101064, 11826743176289592585, 7215057157861154056, 7215057155714718984, 11826743178438123784, 9520900167075898632, 9520900167075897608, 9520900167042343176, 9520900167075897608, 9520900167109452040, 9520900167075897608, 9520900166002155783, 9520900167075897609, 11826743210649329960, 7215057089142726888, 9520900167075897608, 9520899067564269832, 9520900167075896584, 9520900167075898664, 9520899067564269800, 9520900167075897576, 9520901266587525384, 9520900167075897640, 9520901266587525384, 9520900132716159240, 7212805358048518407, 11828995010463015176, 9520900167075897609, 9520900201435635976, 9520900167075897608, 9520900166002155784, 7142999563824274696, 11898800770327520520, 11898800772475003144, 7142999563824275720, 9520900167075897608, 9520900167075897609, 14132586185503286567, 7215057157862202599, 11826743176289591561, 7215021973490114792, 9521990882610651464, 4904710549021139208, 11829030160475364617, 7142999563824277768, 11899961854606450952]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEntry (b : Fin 89) (p : Fin 13) : ℤ :=
  ((weightsRows[b.val]! >>> (5*p.val)) % 32 : ℕ) - (8 : ℤ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sumGroups (p : Fin 13) : (∑ q : FaceId, wt (probe p) (listedFace q)) = ∑ b, blockWt b p := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 89 × Fin 6 ≃ FaceId) (fun q => wt (probe p) (listedFace q)),Fintype.sum_prod_type]
  rfl

end SymmetricTetra
end

-- Component WeightBlocks
section
namespace SymmetricTetra
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq0 : ∀ p, blockWt 0 p = blockEntry 0 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq1 : ∀ p, blockWt 1 p = blockEntry 1 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq2 : ∀ p, blockWt 2 p = blockEntry 2 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq3 : ∀ p, blockWt 3 p = blockEntry 3 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq4 : ∀ p, blockWt 4 p = blockEntry 4 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq5 : ∀ p, blockWt 5 p = blockEntry 5 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq6 : ∀ p, blockWt 6 p = blockEntry 6 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq7 : ∀ p, blockWt 7 p = blockEntry 7 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq8 : ∀ p, blockWt 8 p = blockEntry 8 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq9 : ∀ p, blockWt 9 p = blockEntry 9 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq10 : ∀ p, blockWt 10 p = blockEntry 10 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq11 : ∀ p, blockWt 11 p = blockEntry 11 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq12 : ∀ p, blockWt 12 p = blockEntry 12 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq13 : ∀ p, blockWt 13 p = blockEntry 13 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq14 : ∀ p, blockWt 14 p = blockEntry 14 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq15 : ∀ p, blockWt 15 p = blockEntry 15 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq16 : ∀ p, blockWt 16 p = blockEntry 16 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq17 : ∀ p, blockWt 17 p = blockEntry 17 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq18 : ∀ p, blockWt 18 p = blockEntry 18 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq19 : ∀ p, blockWt 19 p = blockEntry 19 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq20 : ∀ p, blockWt 20 p = blockEntry 20 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq21 : ∀ p, blockWt 21 p = blockEntry 21 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq22 : ∀ p, blockWt 22 p = blockEntry 22 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq23 : ∀ p, blockWt 23 p = blockEntry 23 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq24 : ∀ p, blockWt 24 p = blockEntry 24 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq25 : ∀ p, blockWt 25 p = blockEntry 25 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq26 : ∀ p, blockWt 26 p = blockEntry 26 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq27 : ∀ p, blockWt 27 p = blockEntry 27 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq28 : ∀ p, blockWt 28 p = blockEntry 28 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq29 : ∀ p, blockWt 29 p = blockEntry 29 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq30 : ∀ p, blockWt 30 p = blockEntry 30 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq31 : ∀ p, blockWt 31 p = blockEntry 31 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq32 : ∀ p, blockWt 32 p = blockEntry 32 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq33 : ∀ p, blockWt 33 p = blockEntry 33 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq34 : ∀ p, blockWt 34 p = blockEntry 34 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq35 : ∀ p, blockWt 35 p = blockEntry 35 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq36 : ∀ p, blockWt 36 p = blockEntry 36 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq37 : ∀ p, blockWt 37 p = blockEntry 37 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq38 : ∀ p, blockWt 38 p = blockEntry 38 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq39 : ∀ p, blockWt 39 p = blockEntry 39 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq40 : ∀ p, blockWt 40 p = blockEntry 40 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq41 : ∀ p, blockWt 41 p = blockEntry 41 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq42 : ∀ p, blockWt 42 p = blockEntry 42 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq43 : ∀ p, blockWt 43 p = blockEntry 43 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq44 : ∀ p, blockWt 44 p = blockEntry 44 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq45 : ∀ p, blockWt 45 p = blockEntry 45 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq46 : ∀ p, blockWt 46 p = blockEntry 46 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq47 : ∀ p, blockWt 47 p = blockEntry 47 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq48 : ∀ p, blockWt 48 p = blockEntry 48 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq49 : ∀ p, blockWt 49 p = blockEntry 49 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq50 : ∀ p, blockWt 50 p = blockEntry 50 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq51 : ∀ p, blockWt 51 p = blockEntry 51 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq52 : ∀ p, blockWt 52 p = blockEntry 52 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq53 : ∀ p, blockWt 53 p = blockEntry 53 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq54 : ∀ p, blockWt 54 p = blockEntry 54 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq55 : ∀ p, blockWt 55 p = blockEntry 55 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq56 : ∀ p, blockWt 56 p = blockEntry 56 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq57 : ∀ p, blockWt 57 p = blockEntry 57 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq58 : ∀ p, blockWt 58 p = blockEntry 58 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq59 : ∀ p, blockWt 59 p = blockEntry 59 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq60 : ∀ p, blockWt 60 p = blockEntry 60 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq61 : ∀ p, blockWt 61 p = blockEntry 61 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq62 : ∀ p, blockWt 62 p = blockEntry 62 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq63 : ∀ p, blockWt 63 p = blockEntry 63 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq64 : ∀ p, blockWt 64 p = blockEntry 64 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq65 : ∀ p, blockWt 65 p = blockEntry 65 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq66 : ∀ p, blockWt 66 p = blockEntry 66 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq67 : ∀ p, blockWt 67 p = blockEntry 67 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq68 : ∀ p, blockWt 68 p = blockEntry 68 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq69 : ∀ p, blockWt 69 p = blockEntry 69 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq70 : ∀ p, blockWt 70 p = blockEntry 70 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq71 : ∀ p, blockWt 71 p = blockEntry 71 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq72 : ∀ p, blockWt 72 p = blockEntry 72 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq73 : ∀ p, blockWt 73 p = blockEntry 73 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq74 : ∀ p, blockWt 74 p = blockEntry 74 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq75 : ∀ p, blockWt 75 p = blockEntry 75 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq76 : ∀ p, blockWt 76 p = blockEntry 76 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq77 : ∀ p, blockWt 77 p = blockEntry 77 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq78 : ∀ p, blockWt 78 p = blockEntry 78 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq79 : ∀ p, blockWt 79 p = blockEntry 79 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq80 : ∀ p, blockWt 80 p = blockEntry 80 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq81 : ∀ p, blockWt 81 p = blockEntry 81 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq82 : ∀ p, blockWt 82 p = blockEntry 82 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq83 : ∀ p, blockWt 83 p = blockEntry 83 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq84 : ∀ p, blockWt 84 p = blockEntry 84 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq85 : ∀ p, blockWt 85 p = blockEntry 85 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq86 : ∀ p, blockWt 86 p = blockEntry 86 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq87 : ∀ p, blockWt 87 p = blockEntry 87 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def blockEq88 : ∀ p, blockWt 88 p = blockEntry 88 p := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem equalBlocks (b : Fin 89) (p : Fin 13) : blockWt b p = blockEntry b p := by
  fin_cases b
  · exact blockEq0 p
  · exact blockEq1 p
  · exact blockEq2 p
  · exact blockEq3 p
  · exact blockEq4 p
  · exact blockEq5 p
  · exact blockEq6 p
  · exact blockEq7 p
  · exact blockEq8 p
  · exact blockEq9 p
  · exact blockEq10 p
  · exact blockEq11 p
  · exact blockEq12 p
  · exact blockEq13 p
  · exact blockEq14 p
  · exact blockEq15 p
  · exact blockEq16 p
  · exact blockEq17 p
  · exact blockEq18 p
  · exact blockEq19 p
  · exact blockEq20 p
  · exact blockEq21 p
  · exact blockEq22 p
  · exact blockEq23 p
  · exact blockEq24 p
  · exact blockEq25 p
  · exact blockEq26 p
  · exact blockEq27 p
  · exact blockEq28 p
  · exact blockEq29 p
  · exact blockEq30 p
  · exact blockEq31 p
  · exact blockEq32 p
  · exact blockEq33 p
  · exact blockEq34 p
  · exact blockEq35 p
  · exact blockEq36 p
  · exact blockEq37 p
  · exact blockEq38 p
  · exact blockEq39 p
  · exact blockEq40 p
  · exact blockEq41 p
  · exact blockEq42 p
  · exact blockEq43 p
  · exact blockEq44 p
  · exact blockEq45 p
  · exact blockEq46 p
  · exact blockEq47 p
  · exact blockEq48 p
  · exact blockEq49 p
  · exact blockEq50 p
  · exact blockEq51 p
  · exact blockEq52 p
  · exact blockEq53 p
  · exact blockEq54 p
  · exact blockEq55 p
  · exact blockEq56 p
  · exact blockEq57 p
  · exact blockEq58 p
  · exact blockEq59 p
  · exact blockEq60 p
  · exact blockEq61 p
  · exact blockEq62 p
  · exact blockEq63 p
  · exact blockEq64 p
  · exact blockEq65 p
  · exact blockEq66 p
  · exact blockEq67 p
  · exact blockEq68 p
  · exact blockEq69 p
  · exact blockEq70 p
  · exact blockEq71 p
  · exact blockEq72 p
  · exact blockEq73 p
  · exact blockEq74 p
  · exact blockEq75 p
  · exact blockEq76 p
  · exact blockEq77 p
  · exact blockEq78 p
  · exact blockEq79 p
  · exact blockEq80 p
  · exact blockEq81 p
  · exact blockEq82 p
  · exact blockEq83 p
  · exact blockEq84 p
  · exact blockEq85 p
  · exact blockEq86 p
  · exact blockEq87 p
  · exact blockEq88 p
end SymmetricTetra
end

-- Component WeightZero
section
namespace SymmetricTetra
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total0 : (∑ b, blockEntry b 0) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total1 : (∑ b, blockEntry b 1) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total2 : (∑ b, blockEntry b 2) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total3 : (∑ b, blockEntry b 3) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total4 : (∑ b, blockEntry b 4) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total5 : (∑ b, blockEntry b 5) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total6 : (∑ b, blockEntry b 6) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total7 : (∑ b, blockEntry b 7) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total8 : (∑ b, blockEntry b 8) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total9 : (∑ b, blockEntry b 9) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total10 : (∑ b, blockEntry b 10) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total11 : (∑ b, blockEntry b 11) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def total12 : (∑ b, blockEntry b 12) = 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def weightZero (p : Fin 13) : (∑ q : FaceId, wt (probe p) (listedFace q)) = 0 := by
  rw [sumGroups]
  simp only [equalBlocks]
  fin_cases p
  · exact total0
  · exact total1
  · exact total2
  · exact total3
  · exact total4
  · exact total5
  · exact total6
  · exact total7
  · exact total8
  · exact total9
  · exact total10
  · exact total11
  · exact total12
end SymmetricTetra
end

-- Component ShellCounted
section
namespace SymmetricTetra

theorem unshellable : ¬ OMA.S_mo_19944.IsShellable facets :=
  noShell_of_counts (badGaugeOf positionsChecked adjChecked sortedChecked weightZero)

end SymmetricTetra
end

-- Component FinishTetra
section
theorem OMA.solution : type_of% @OMA.S_mo_19944.main := by
  have hr : ∀ i j : SymmetricTetra.Index, SymmetricTetra.representative i →
      i ≠ j → SymmetricTetra.SeparatedAt i j :=
    fun i j hi hij => SymmetricTetra.separated_of_rows i j
      (SymmetricTetra.checked_representatives i j hi) hij
  exact SymmetricTetra.assemble hr
    (SymmetricTetra.hull_inter_of_sep (SymmetricTetra.separatedAllOfReps hr))
    SymmetricTetra.unshellable
end
