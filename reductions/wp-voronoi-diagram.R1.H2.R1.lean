import OMAReductions.R_wp_voronoi_diagram_R1
import Mathlib

/-!
Voronoi's Conjecture on Parallelohedra — R1.H2.R1 Sub-Reduction:
Unconditional Parallelotope Lattice-Tiling Geometry and Parallelotope vs Non-Parallelotope Split

This sub-reduction of `wp-voronoi-diagram.R1.H2` (the lattice Voronoi conjecture across all
dimensions `2 ≤ d`) establishes unconditional geometric results for arbitrary `d`-dimensional
parallelotopes and splits the lattice Voronoi conjecture into three clean regimes:

1. Unconditional parallelotope certification (`unitHypercube_realized_and_tiles_by_lattice`,
   `parallelotope_realized_and_tiles_by_lattice`):
   proves that the unit hypercube `[-1, 1]^d` equals the convex hull of its `2^d` sign corners
   via multilinear product weights, has nonempty interior around `0`, and tiles `ℝ^d` by the
   lattice `(2ℤ)^d` with pairwise disjoint open translates; affine equivariance then certifies
   every `d`-dimensional parallelotope `A₀ '' [-1, 1]^d` as a full-dimensional convex polytope
   tiling `ℝ^d` by a lattice basis `b₀`.
2. Exported Dirichlet-Voronoi cell foundations (`voronoi_zero_mem`, `voronoi_neg_mem`,
   `voronoi_convex`) and origin-centering normalization (`0 ∈ interior (convexHull ℝ F)`).
3. Three-regime decomposition across all dimensions `2 ≤ d`:
   - `H1`: all `d`-dimensional parallelotopes across EVERY dimension `2 ≤ d` (including `6 ≤ d`).
   - `H2`: origin-centered non-parallelotope lattice-tiling polytopes in proved dimensions
     `2 ≤ d ∧ d ≤ 5` (Voronoi 1908, Delone 1929, Garber-Magazinov 2019).
   - `H3`: origin-centered non-parallelotope lattice-tiling polytopes in open dimensions `6 ≤ d`.
-/

namespace OMA.R_wp_voronoi_diagram_R1_H2_R1

open Set OMA.S_wp_voronoi_diagram

private lemma affine_apply_decomp {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    T x = T.linear x + T 0 := by
  simpa only [vadd_eq_add, add_zero] using T.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x

private lemma affine_interior_image {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    T '' interior P = interior (T '' P) := by
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    T.linear.toContinuousLinearEquiv
  let h : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    L.toHomeomorph.trans (Homeomorph.addRight (T 0))
  have hcoe : (⇑h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = ⇑T := by
    funext x
    change T.linear x + T 0 = T x
    exact (affine_apply_decomp T x).symm
  simpa only [hcoe] using h.image_interior P

private lemma translate_interior_image {d : ℕ}
    (t : EuclideanSpace ℝ (Fin d))
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    (fun x => t + x) '' interior P = interior ((fun x => t + x) '' P) := by
  simpa only [Homeomorph.coe_addLeft] using (Homeomorph.addLeft t).image_interior P

private lemma mem_span_range_map {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Submodule.span ℤ (range b)) :
    L v ∈ Submodule.span ℤ (range (b.map L)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, by simp⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro n x _ hx
    rw [map_zsmul]
    exact Submodule.smul_mem _ n hx

private lemma span_range_map_eq_image {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (Submodule.span ℤ (range (b.map L)) : Set (EuclideanSpace ℝ (Fin d))) =
      L '' (Submodule.span ℤ (range b) : Set (EuclideanSpace ℝ (Fin d))) := by
  ext v
  simp only [SetLike.mem_coe, mem_image]
  constructor
  · intro hv
    have hb_back : (b.map L).map L.symm = b := by
      ext i
      simp
    have hback : L.symm v ∈ Submodule.span ℤ (range b) := by
      rw [← hb_back]
      exact mem_span_range_map (b.map L) L.symm hv
    exact ⟨L.symm v, hback, L.apply_symm_apply v⟩
  · rintro ⟨u, hu, rfl⟩
    exact mem_span_range_map b L hu

private lemma affineEquiv_tiling {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {P T : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : (⋃ t ∈ T, (fun x => t + x) '' P) = univ)
    (hdisj : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => t' + x) '' P))) :
    (⋃ s ∈ L.linear '' T, (fun y => s + y) '' (L '' P)) = univ ∧
      ∀ s ∈ L.linear '' T, ∀ s' ∈ L.linear '' T, s ≠ s' →
        Disjoint (interior ((fun y => s + y) '' (L '' P)))
          (interior ((fun y => s' + y) '' (L '' P))) := by
  have hcomm : ∀ t : EuclideanSpace ℝ (Fin d),
      (fun y => L.linear t + y) '' (L '' P) = L '' ((fun x => t + x) '' P) := by
    intro t
    ext z
    simp only [mem_image]
    have hvadd : ∀ x : EuclideanSpace ℝ (Fin d), L (t + x) = L.linear t + L x := by
      intro x
      simpa [vadd_eq_add] using L.map_vadd x t
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨t + x, ⟨x, hx, rfl⟩, hvadd x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, (hvadd x).symm⟩
  refine ⟨?_, ?_⟩
  · ext z
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hz : L.symm z ∈ ⋃ t ∈ T, (fun x => t + x) '' P := by
      rw [hcov]
      trivial
    rcases mem_iUnion₂.mp hz with ⟨t, ht, x, hx, htx⟩
    dsimp only at htx
    refine ⟨L.linear t, ⟨t, ht, rfl⟩, L x, ⟨x, hx, rfl⟩, ?_⟩
    have hvadd : L (t + x) = L.linear t + L x := by
      simpa [vadd_eq_add] using L.map_vadd x t
    rw [← hvadd, htx, L.apply_symm_apply]
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    have ht12 : t₁ ≠ t₂ := fun heq => hne (congr_arg L.linear heq)
    rw [hcomm t₁, hcomm t₂, ← affine_interior_image L, ← affine_interior_image L]
    exact disjoint_image_of_injective L.injective (hdisj t₁ ht₁ t₂ ht₂ ht12)

private lemma convex_unitHypercube (d : ℕ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} := by
  intro x hx y hy a c ha hc hac i
  have hxi := abs_le.mp (hx i)
  have hyi := abs_le.mp (hy i)
  have happly : (a • x + c • y).ofLp i = a * x.ofLp i + c * y.ofLp i := by simp
  change |(a • x + c • y).ofLp i| ≤ 1
  rw [happly]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma unitHypercube_eq_convexHull (d : ℕ) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin d)),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} := by
  let corner : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun s => WithLp.toLp 2 (fun i => if s i then (1 : ℝ) else -1)
  let F : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image corner
  refine ⟨F, Subset.antisymm ?_ ?_⟩
  · refine convexHull_min ?_ (convex_unitHypercube d)
    intro y hy
    rw [Finset.mem_coe] at hy
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
    intro i
    dsimp [corner]
    split_ifs <;> norm_num
  · intro x hx
    let f : Fin d → Bool → ℝ :=
      fun i b => if b then (1 + x i) / 2 else (1 - x i) / 2
    let w : (Fin d → Bool) → ℝ := fun s => ∏ i : Fin d, f i (s i)
    have hw_nonneg : ∀ s ∈ (Finset.univ : Finset (Fin d → Bool)), 0 ≤ w s := by
      intro s _
      refine Finset.prod_nonneg (fun i _ => ?_)
      have hxi := abs_le.mp (hx i)
      dsimp [f]
      split_ifs <;> linarith
    have hw_sum : ∑ s : Fin d → Bool, w s = 1 := by
      dsimp [w]
      rw [← Fintype.prod_sum]
      have h1 : ∀ i : Fin d, (∑ b : Bool, f i b) = 1 := by
        intro i
        rw [Fintype.sum_bool]
        dsimp [f]
        ring
      simp_rw [h1]
      exact Finset.prod_const_one
    have hw_mem : ∀ s ∈ (Finset.univ : Finset (Fin d → Bool)),
        corner s ∈ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
      intro s _
      have hsF : corner s ∈ F := Finset.mem_image_of_mem corner (Finset.mem_univ s)
      exact subset_convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) (Finset.mem_coe.mpr hsF)
    have hsum_mem : (∑ s : Fin d → Bool, w s • corner s) ∈
        convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) :=
      (convex_convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))).sum_mem hw_nonneg hw_sum hw_mem
    have hcomb : (∑ s : Fin d → Bool, w s • corner s) = x := by
      ext j
      have hlhs : (∑ s : Fin d → Bool, w s • corner s).ofLp j =
          ∑ s : Fin d → Bool, w s * (if s j then (1 : ℝ) else -1) := by
        simp [corner]
      rw [hlhs]
      let g : Fin d → Bool → ℝ :=
        fun i b => if i = j then f i b * (if b then (1 : ℝ) else -1) else f i b
      have hterm : ∀ s : Fin d → Bool,
          w s * (if s j then (1 : ℝ) else -1) = ∏ i : Fin d, g i (s i) := by
        intro s
        dsimp [w]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (s i)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i => g i (s i)) (Finset.mem_univ j)]
        have hgj : g j (s j) = f j (s j) * (if s j then (1 : ℝ) else -1) := by
          simp [g]
        have hgi : ∏ i ∈ Finset.univ.erase j, g i (s i) =
            ∏ i ∈ Finset.univ.erase j, f i (s i) := by
          refine Finset.prod_congr rfl (fun i hi => ?_)
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          simp [g, hij]
        rw [hgj, hgi]
        ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum]
      have hg_sum : ∀ i : Fin d, (∑ b : Bool, g i b) = if i = j then x.ofLp j else 1 := by
        intro i
        rw [Fintype.sum_bool]
        by_cases hij : i = j
        · subst hij
          simp only [g, ↓reduceIte]
          dsimp [f]
          change ((1 + x.ofLp i) / 2) * 1 + ((1 - x.ofLp i) / 2) * (-1) = x.ofLp i
          ring
        · simp only [g, hij, ↓reduceIte]
          dsimp [f]
          ring
      simp_rw [hg_sum]
      simp
    rwa [← hcomb]

private lemma zero_mem_interior_unitHypercube (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro x hx i
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hle : ‖x.ofLp i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at hle
  change |x.ofLp i| ≤ 1
  linarith

private lemma mem_interior_unitHypercube_abs_lt {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |y i| ≤ 1})
    (i : Fin d) :
    |x i| < 1 := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  let e : EuclideanSpace ℝ (Fin d) := PiLp.single 2 i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]
    rw [PiLp.norm_single, norm_one]
  have hpos : x + (ε / 2) • e ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm,
      mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hneg : x - (ε / 2) • e ∈ Metric.ball x ε := by
    have hsub : x - (ε / 2) • e - x = -((ε / 2) • e) := by abel
    rw [Metric.mem_ball, dist_eq_norm, hsub, norm_neg, norm_smul, he_norm,
      mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have h1 := abs_le.mp (hball hpos i)
  have h2 := abs_le.mp (hball hneg i)
  have hp_i : (x + (ε / 2) • e).ofLp i = x.ofLp i + ε / 2 := by
    simp [e]
  have hn_i : (x - (ε / 2) • e).ofLp i = x.ofLp i - ε / 2 := by
    simp [e]
  change -1 ≤ (x + (ε / 2) • e).ofLp i ∧ (x + (ε / 2) • e).ofLp i ≤ 1 at h1
  change -1 ≤ (x - (ε / 2) • e).ofLp i ∧ (x - (ε / 2) • e).ofLp i ≤ 1 at h2
  rw [hp_i] at h1
  rw [hn_i] at h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The `d`-dimensional unit hypercube `[-1, 1]^d` is realized as the convex hull of a finite set
`F` with nonempty interior and tiles `ℝ^d` by the lattice `(2ℤ)^d`. -/
lemma unitHypercube_realized_and_tiles_by_lattice (d : ℕ) :
    ∃ (F : Finset (EuclideanSpace ℝ (Fin d)))
      (b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} ∧
      (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))).Nonempty ∧
      (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
          (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
      ∀ t ∈ Submodule.span ℤ (range b₀),
        ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
          Disjoint
            (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
            (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨F, hF⟩ := unitHypercube_eq_convexHull d
  let scaleTwo : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := {
    toFun := fun x => (2 : ℝ) • x
    invFun := fun x => (1 / 2 : ℝ) • x
    map_add' := fun x y => smul_add (2 : ℝ) x y
    map_smul' := fun r x => smul_comm (2 : ℝ) r x
    left_inv := fun x => by
      dsimp
      rw [smul_smul]
      norm_num
    right_inv := fun x => by
      dsimp
      rw [smul_smul]
      norm_num
  }
  let b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map scaleTwo
  have hb_apply : ∀ i j : Fin d, (b₀ i).ofLp j = if j = i then (2 : ℝ) else 0 := by
    intro i j
    change (scaleTwo ((EuclideanSpace.basisFun (Fin d) ℝ) i)).ofLp j = _
    rw [EuclideanSpace.basisFun_apply]
    change ((2 : ℝ) • EuclideanSpace.single i (1 : ℝ)).ofLp j = _
    simp [EuclideanSpace.single]
  have hlat_coords : ∀ v ∈ Submodule.span ℤ (range b₀),
      ∃ m : Fin d → ℤ, ∀ i : Fin d, v.ofLp i = 2 * (m i : ℝ) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      refine ⟨fun i => if i = j then 1 else 0, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        simp [hb_apply]
      · simp [hb_apply j i, hij]
    · exact ⟨fun _ => 0, fun i => by simp⟩
    · rintro x y _ _ ⟨mx, hmx⟩ ⟨my, hmy⟩
      refine ⟨fun i => mx i + my i, fun i => ?_⟩
      have hadd : (x + y).ofLp i = x.ofLp i + y.ofLp i := by simp
      rw [hadd, hmx i, hmy i, Int.cast_add]
      ring
    · rintro n x _ ⟨mx, hmx⟩
      refine ⟨fun i => n * mx i, fun i => ?_⟩
      have hsmul : (n • x).ofLp i = (n : ℝ) * x.ofLp i := by simp
      rw [hsmul, hmx i, Int.cast_mul]
      ring
  refine ⟨F, b₀, hF, ?_, ?_, ?_⟩
  · rw [hF]
    exact ⟨0, zero_mem_interior_unitHypercube d⟩
  · rw [hF]
    ext x
    simp only [mem_iUnion, mem_image, SetLike.mem_coe, mem_univ, iff_true]
    let m : Fin d → ℤ := fun i => ⌊(x i + 1) / 2⌋
    let v : EuclideanSpace ℝ (Fin d) := ∑ j : Fin d, m j • b₀ j
    have hv_mem : v ∈ Submodule.span ℤ (range b₀) :=
      Submodule.sum_mem _ (fun j _ =>
        Submodule.smul_mem _ (m j) (Submodule.subset_span ⟨j, rfl⟩))
    have hv_apply : ∀ i : Fin d, v.ofLp i = 2 * (m i : ℝ) := by
      intro i
      have hsum : v.ofLp i = ∑ j : Fin d, (m j : ℝ) * (b₀ j).ofLp i := by simp [v]
      rw [hsum]
      simp_rw [hb_apply _ i]
      simp [mul_comm]
    refine ⟨v, hv_mem, x - v, ?_, add_sub_cancel v x⟩
    intro i
    have hsub : (x - v).ofLp i = x.ofLp i - 2 * (m i : ℝ) := by
      simp [hv_apply i]
    have hfl_le : (m i : ℝ) ≤ (x.ofLp i + 1) / 2 := Int.floor_le ((x i + 1) / 2)
    have hlt_fl : (x.ofLp i + 1) / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one ((x i + 1) / 2)
    change |(x - v).ofLp i| ≤ 1
    rw [hsub]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro v hv w hw hvw
    rw [hF, ← translate_interior_image v, ← translate_interior_image w, disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    obtain ⟨mv, hmv⟩ := hlat_coords v hv
    obtain ⟨mw, hmw⟩ := hlat_coords w hw
    have hex_ne : ∃ i : Fin d, v.ofLp i ≠ w.ofLp i := by
      by_contra hall
      apply hvw
      ext i
      exact not_not.mp (fun hni => hall ⟨i, hni⟩)
    obtain ⟨i, hne_i⟩ := hex_ne
    have hm_ne : mv i ≠ mw i := by
      intro hmeq
      apply hne_i
      rw [hmv i, hmw i, hmeq]
    have h1_le : (1 : ℤ) ≤ |mv i - mw i| := Int.one_le_abs (sub_ne_zero.mpr hm_ne)
    have h1_real : (1 : ℝ) ≤ |(mv i : ℝ) - (mw i : ℝ)| := by
      have hcast : ((|mv i - mw i| : ℤ) : ℝ) = |(mv i : ℝ) - (mw i : ℝ)| := by
        rw [Int.cast_abs, Int.cast_sub]
      rw [← hcast]
      exact_mod_cast h1_le
    have hvw_ge : 2 ≤ |v.ofLp i - w.ofLp i| := by
      have hdiff : v.ofLp i - w.ofLp i = 2 * ((mv i : ℝ) - (mw i : ℝ)) := by
        rw [hmv i, hmw i]
        ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hx1_lt := abs_lt.mp (mem_interior_unitHypercube_abs_lt hx₁ i)
    have hx2_lt := abs_lt.mp (mem_interior_unitHypercube_abs_lt hx₂ i)
    have heq_i : w.ofLp i + x₂.ofLp i = v.ofLp i + x₁.ofLp i := by
      simpa using congrArg (fun u : EuclideanSpace ℝ (Fin d) => u.ofLp i) heq
    have hvw_lt : |v.ofLp i - w.ofLp i| < 2 := by
      have hrel : v.ofLp i - w.ofLp i = x₂.ofLp i - x₁.ofLp i := by linarith
      rw [hrel]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Every `d`-dimensional parallelotope `A₀ '' [-1, 1]^d` is unconditionally realized as the convex
hull of a finite set `F` with nonempty interior and tiles `ℝ^d` by a lattice basis `b₀`. -/
lemma parallelotope_realized_and_tiles_by_lattice {d : ℕ}
    (A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ (F : Finset (EuclideanSpace ℝ (Fin d)))
      (b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} ∧
      (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))).Nonempty ∧
      (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
          (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
      ∀ t ∈ Submodule.span ℤ (range b₀),
        ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
          Disjoint
            (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
            (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨F₀, b₁, hF₀, hint₀, hcov₀, hdisj₀⟩ := unitHypercube_realized_and_tiles_by_lattice d
  let F : Finset (EuclideanSpace ℝ (Fin d)) := F₀.image (⇑A₀)
  let b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := b₁.map A₀.linear
  have hconv : convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
      A₀ '' convexHull ℝ (F₀ : Set (EuclideanSpace ℝ (Fin d))) := by
    dsimp [F]
    rw [Finset.coe_image]
    exact ((A₀.toAffineMap).image_convexHull (F₀ : Set (EuclideanSpace ℝ (Fin d)))).symm
  have hF_cube : convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
      A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} := by
    rw [hconv, hF₀]
  have htile := affineEquiv_tiling A₀ hcov₀ hdisj₀
  have hspan : (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))) =
      A₀.linear '' (Submodule.span ℤ (range b₁) : Set (EuclideanSpace ℝ (Fin d))) :=
    span_range_map_eq_image b₁ A₀.linear
  refine ⟨F, b₀, hF_cube, ?_, ?_, ?_⟩
  · rw [hconv, ← affine_interior_image A₀]
    exact hint₀.image _
  · rw [hconv, hspan]
    exact htile.1
  · intro t ht t' ht' htt'
    rw [hconv]
    have ht_mem : t ∈ A₀.linear '' (Submodule.span ℤ (range b₁) : Set _) := by
      rwa [← hspan]
    have ht'_mem : t' ∈ A₀.linear '' (Submodule.span ℤ (range b₁) : Set _) := by
      rwa [← hspan]
    exact htile.2 t ht_mem t' ht'_mem htt'

/-- Every Dirichlet-Voronoi cell contains the origin `0`. -/
lemma voronoi_zero_mem {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖} := by
  intro l _
  rw [norm_zero]
  exact norm_nonneg _

/-- Every Dirichlet-Voronoi cell is centrally symmetric (`x ∈ V → -x ∈ V`). -/
lemma voronoi_neg_mem {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ {y | ∀ l ∈ Submodule.span ℤ (range b), ‖y‖ ≤ ‖y - l‖}) :
    -x ∈ {y | ∀ l ∈ Submodule.span ℤ (range b), ‖y‖ ≤ ‖y - l‖} := by
  intro l hl
  have hnl : -l ∈ Submodule.span ℤ (range b) := neg_mem hl
  have hstep := hx (-l) hnl
  have hnorm_eq : ‖x - (-l)‖ = ‖-x - l‖ := by
    rw [sub_neg_eq_add, ← norm_neg (x + l)]
    exact congrArg norm (by abel)
  rw [norm_neg, ← hnorm_eq]
  exact hstep

/-- Every Dirichlet-Voronoi cell is convex. -/
lemma voronoi_convex {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) |
      ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖} := by
  have hiff : ∀ u l : EuclideanSpace ℝ (Fin d),
      ‖u‖ ≤ ‖u - l‖ ↔ 2 * inner ℝ u l ≤ ‖l‖ ^ 2 := by
    intro u l
    rw [← sq_le_sq₀ (norm_nonneg u) (norm_nonneg (u - l)), norm_sub_sq_real]
    constructor <;> intro h <;> linarith
  intro x hx y hy u v hu hv huv l hl
  rw [hiff]
  have hxl : 2 * inner ℝ x l ≤ ‖l‖ ^ 2 := (hiff x l).mp (hx l hl)
  have hyl : 2 * inner ℝ y l ≤ ‖l‖ ^ 2 := (hiff y l).mp (hy l hl)
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  nlinarith

/-- Voronoi's conjecture for all `d`-dimensional parallelotopes across every dimension `2 ≤ d`
(including all `6 ≤ d`). -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
    (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      A '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖}

/-- Lattice Voronoi theorem for origin-centered non-parallelotope lattice-tiling polytopes in
proved low dimensions (`2 ≤ d ∧ d ≤ 5`: Voronoi 1908, Delone 1929, Garber-Magazinov 2019). -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → d ≤ 5 → ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) →
    (∃ b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
        (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
            (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
        ∀ t ∈ Submodule.span ℤ (range b₀),
          ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
            Disjoint
              (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
              (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))) →
    ¬ (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
          A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      A '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖}

/-- Lattice Voronoi conjecture for origin-centered non-parallelotope lattice-tiling polytopes in
open high dimensions (`6 ≤ d`). -/
def H3 : Prop :=
  ∀ (d : ℕ), 6 ≤ d → ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) →
    (∃ b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
        (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
            (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
        ∀ t ∈ Submodule.span ℤ (range b₀),
          ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
            Disjoint
              (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
              (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))) →
    ¬ (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
          A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      A '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖}

theorem main : H1 → H2 → H3 → OMA.R_wp_voronoi_diagram_R1.H2 := by
  intro h1 h2 h3 d hd2 F hint htile
  by_cases hpara : ∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}
  · exact h1 d hd2 F hpara
  · obtain ⟨p₀, hp₀⟩ := hint
    obtain ⟨b₀, hcov, hdisj⟩ := htile
    let T₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-p₀)
    let F' : Finset (EuclideanSpace ℝ (Fin d)) := F.image (⇑T₀)
    have hconv' : convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))) =
        T₀ '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
      dsimp [F']
      rw [Finset.coe_image]
      exact ((T₀.toAffineMap).image_convexHull (F : Set (EuclideanSpace ℝ (Fin d)))).symm
    have hzero' : (0 : EuclideanSpace ℝ (Fin d)) ∈
        interior (convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [hconv', ← affine_interior_image T₀]
      refine ⟨p₀, hp₀, ?_⟩
      change -p₀ + p₀ = 0
      exact neg_add_cancel p₀
    have hlin_id : (⇑T₀.linear : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id := by
      funext v
      calc T₀.linear v = (T₀.linear v + T₀ 0) - T₀ 0 := by abel
        _ = T₀ v - T₀ 0 := by rw [← affine_apply_decomp T₀ v]
        _ = (-p₀ + v) - (-p₀ + (0 : EuclideanSpace ℝ (Fin d))) := rfl
        _ = v := by abel
    have htile_img := affineEquiv_tiling T₀ hcov hdisj
    rw [hlin_id, image_id] at htile_img
    have htile' : ∃ b₁ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
        (⋃ t ∈ (Submodule.span ℤ (range b₁) : Set (EuclideanSpace ℝ (Fin d))),
            (fun x => t + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
        ∀ t ∈ Submodule.span ℤ (range b₁),
          ∀ t' ∈ Submodule.span ℤ (range b₁), t ≠ t' →
            Disjoint
              (interior ((fun x => t + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))))
              (interior ((fun x => t' + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))))) := by
      refine ⟨b₀, ?_, ?_⟩
      · rw [hconv']
        exact htile_img.1
      · intro t ht t' ht' htt'
        rw [hconv']
        exact htile_img.2 t ht t' ht' htt'
    have hpara' : ¬ (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))) =
          A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) := by
      rintro ⟨A₀, hA₀⟩
      apply hpara
      refine ⟨A₀.trans T₀.symm, ?_⟩
      have hback : T₀.symm '' (T₀ '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) =
          convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
        ext x
        simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
          have hzx : z = x := by simpa using congrArg T₀ h
          rwa [← hzx]
        · intro hx
          exact ⟨T₀ x, ⟨x, hx, rfl⟩, T₀.symm_apply_apply x⟩
      rw [← hback, ← hconv', hA₀]
      simp only [AffineEquiv.coe_trans, image_comp]
    have hex' : ∃ (A' : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A' '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))) =
          {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖} := by
      by_cases hd5 : d ≤ 5
      · exact h2 d hd2 hd5 F' hzero' htile' hpara'
      · exact h3 d (by omega) F' hzero' htile' hpara'
    obtain ⟨A', b, hA'⟩ := hex'
    refine ⟨T₀.trans A', b, ?_⟩
    rw [hconv'] at hA'
    simpa only [AffineEquiv.coe_trans, image_comp] using hA'

end OMA.R_wp_voronoi_diagram_R1_H2_R1
