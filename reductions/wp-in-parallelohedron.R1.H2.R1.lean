import OMAReductions.R_wp_in_parallelohedron_R1
import Mathlib

/-!
Voronoi's Conjecture on High-Dimensional Parallelohedra (`6 ≤ d`):
Unconditional Affine Product Geometry, Parallelotope Embedding, and Decomposable vs Irreducible Split

This sub-reduction of `wp-in-parallelohedron.R1.H2` establishes unconditional convex-tiling and
Dirichlet-Voronoi product theorems in arbitrary high dimension `6 ≤ d`, and splits the open
high-dimensional Voronoi conjecture along the canonical decomposable vs irreducible boundary
(cf. Ordine 2005):

1. **Unconditional parallelotope and hypercube certification (`unitHypercube_isParallelohedron`,
   `parallelotope_isParallelohedron`, `unitHypercube_eq_voronoiCell_two_stdBasis`)**:
   proves that `[-1, 1]^m` is a parallelohedron equal to the Voronoi cell of the scaled standard
   basis `2 • stdBasis` in every dimension `m`, and that every `d`-dimensional parallelotope
   `A₀ '' [-1, 1]^d` is a parallelohedron.
2. **Unconditional parallelotope embedding into affine Voronoi products
   (`parallelotope_is_voronoi_product`)**:
   proves that every high-dimensional parallelotope (`6 ≤ d`) belongs to the affine Cartesian
   product family of lower-dimensional Voronoi cells via the `(1, d - 1)` coordinate split.
3. **Unconditional Cartesian product closure for parallelohedra
   (`convexHull_prod_eq`, `voronoi_product_isParallelohedron`)**:
   proves `convexHull ℝ (s₁ ×ˢ s₂) = convexHull ℝ s₁ ×ˢ convexHull ℝ s₂` and establishes that
   every affine Cartesian product of two lower-dimensional parallelohedra `P₁ ⊆ ℝ^k` and
   `P₂ ⊆ ℝ^(d - k)` (`1 ≤ k < d`) is unconditionally a `d`-dimensional parallelohedron.
4. **Canonical high-dimensional two-way split (`6 ≤ d`)**:
   - `H1`: all affine Cartesian products of two lower-dimensional Voronoi cells (`1 ≤ k < d`),
     covering all `d`-dimensional parallelotopes as well as all prisms and products over
     `1D`--`5D` Voronoi parallelohedra (hexagonal prisms, rhombic-dodecahedral prisms, 24-cell
     prisms, and products of low-dimensional parallelohedra).
   - `H2`: remaining high-dimensional parallelohedra (`6 ≤ d`) not expressible as an affine
     Cartesian product of two lower-dimensional Voronoi cells (irreducible high-dimensional
     parallelohedra).
-/

namespace OMA.R_wp_in_parallelohedron_R1_H2_R1

open OMA.S_wp_in_parallelohedron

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

private lemma mem_lattice_map {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ lattice b) :
    L v ∈ lattice (b.map L) := by
  unfold lattice at hv ⊢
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

private lemma isParallelohedron_affine_image {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsParallelohedron P) :
    IsParallelohedron (T '' P) := by
  obtain ⟨⟨S, hPS⟩, hint_ne, b, hcov, hdisj⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨S.image (⇑T), ?_⟩
    rw [Finset.coe_image, hPS]
    exact (T.toAffineMap).image_convexHull (S : Set _)
  · rw [← affine_interior_image T P]
    exact hint_ne.image _
  · let b' : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := b.map T.linear
    refine ⟨b', ?_, ?_⟩
    · intro y
      obtain ⟨v, hv, hxv⟩ := hcov (T.symm y)
      refine ⟨T.linear v, mem_lattice_map b T.linear hv, ?_⟩
      have heq : y - T.linear v = T (T.symm y - v) := by
        calc y - T.linear v
            = T (T.symm y) - T.linear v := by rw [T.apply_symm_apply]
          _ = (T.linear (T.symm y) + T 0) - T.linear v := by
              rw [affine_apply_decomp T (T.symm y)]
          _ = T.linear (T.symm y - v) + T 0 := by
              rw [map_sub]
              abel
          _ = T (T.symm y - v) := (affine_apply_decomp T (T.symm y - v)).symm
      rw [heq]
      exact ⟨T.symm y - v, hxv, rfl⟩
    · intro v' hv' w' hw' hvw'
      have hb_back : b'.map T.linear.symm = b := by
        ext i
        simp [b']
      have hv : T.linear.symm v' ∈ lattice b := by
        rw [← hb_back]
        exact mem_lattice_map b' T.linear.symm hv'
      have hw : T.linear.symm w' ∈ lattice b := by
        rw [← hb_back]
        exact mem_lattice_map b' T.linear.symm hw'
      have hvw : T.linear.symm v' ≠ T.linear.symm w' :=
        fun h => hvw' (T.linear.symm.injective h)
      have hd := hdisj _ hv _ hw hvw
      rw [← affine_interior_image T P]
      have hshift : ∀ (u' : EuclideanSpace ℝ (Fin d)),
          ((fun z => u' + z) '' (T '' interior P)) =
            T '' ((fun x => T.linear.symm u' + x) '' interior P) := by
        intro u'
        ext z
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨T.linear.symm u' + x, ⟨x, hx, rfl⟩, ?_⟩
          rw [affine_apply_decomp T, affine_apply_decomp T x, map_add, T.linear.apply_symm_apply]
          abel
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨T x, ⟨x, hx, rfl⟩, ?_⟩
          rw [affine_apply_decomp T x, affine_apply_decomp T (T.linear.symm u' + x), map_add,
            T.linear.apply_symm_apply]
          abel
      rw [hshift v', hshift w']
      rw [Set.disjoint_left] at hd ⊢
      rintro _ ⟨a, ha, rfl⟩ ⟨c, hc, hTc⟩
      have hac : a = c := T.injective hTc.symm
      subst hac
      exact hd ha hc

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
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} = convexHull ℝ (S : Set _) := by
  let corner : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun s => WithLp.toLp 2 (fun i => if s i then (1 : ℝ) else -1)
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image corner
  refine ⟨S, Set.Subset.antisymm ?_ ?_⟩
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
        corner s ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
      intro s _
      have hsS : corner s ∈ S := Finset.mem_image_of_mem corner (Finset.mem_univ s)
      exact subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) (Finset.mem_coe.mpr hsS)
    have hsum_mem : (∑ s : Fin d → Bool, w s • corner s) ∈
        convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) :=
      (convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))).sum_mem hw_nonneg hw_sum hw_mem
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
  · refine convexHull_min ?_ (convex_unitHypercube d)
    intro y hy
    rw [Finset.mem_coe] at hy
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
    intro i
    dsimp [corner]
    split_ifs <;> norm_num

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

/-- The `d`-dimensional unit hypercube `[-1, 1]^d` is unconditionally a parallelohedron. -/
private theorem unitHypercube_isParallelohedron (d : ℕ) :
    IsParallelohedron {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} := by
  refine ⟨unitHypercube_eq_convexHull d, ⟨0, zero_mem_interior_unitHypercube d⟩, ?_⟩
  let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) 2 (by norm_num))
  have hb_apply : ∀ i j : Fin d, (b i).ofLp j = if j = i then (2 : ℝ) else 0 := by
    intro i j
    change (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) 2 (by norm_num)
      ((EuclideanSpace.basisFun (Fin d) ℝ) i)).ofLp j = _
    rw [EuclideanSpace.basisFun_apply]
    simp [EuclideanSpace.single]
  have hlat_coords : ∀ v ∈ lattice b, ∃ m : Fin d → ℤ, ∀ i : Fin d, v.ofLp i = 2 * (m i : ℝ) := by
    intro v hv
    unfold lattice at hv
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
  refine ⟨b, ?_, ?_⟩
  · intro x
    let m : Fin d → ℤ := fun i => ⌊(x i + 1) / 2⌋
    let v : EuclideanSpace ℝ (Fin d) := ∑ j : Fin d, m j • b j
    have hv_mem : v ∈ lattice b := by
      unfold lattice
      exact Submodule.sum_mem _ (fun j _ =>
        Submodule.smul_mem _ (m j) (Submodule.subset_span ⟨j, rfl⟩))
    have hv_apply : ∀ i : Fin d, v.ofLp i = 2 * (m i : ℝ) := by
      intro i
      have hsum : v.ofLp i = ∑ j : Fin d, (m j : ℝ) * (b j).ofLp i := by simp [v]
      rw [hsum]
      simp_rw [hb_apply _ i]
      simp [mul_comm]
    refine ⟨v, hv_mem, fun i => ?_⟩
    have hsub : (x - v).ofLp i = x.ofLp i - 2 * (m i : ℝ) := by
      simp [hv_apply i]
    have hfl_le : (m i : ℝ) ≤ (x.ofLp i + 1) / 2 := Int.floor_le ((x i + 1) / 2)
    have hlt_fl : (x.ofLp i + 1) / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one ((x i + 1) / 2)
    change |(x - v).ofLp i| ≤ 1
    rw [hsub]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro v hv w hw hvw
    rw [Set.disjoint_left]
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

/-- Every `d`-dimensional parallelotope `A₀ '' [-1, 1]^d` is unconditionally a parallelohedron. -/
private theorem parallelotope_isParallelohedron {d : ℕ}
    (A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsParallelohedron (A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) :=
  isParallelohedron_affine_image A₀ (unitHypercube_isParallelohedron d)

/-- In every dimension `m`, the unit hypercube `[-1, 1]^m` equals the Dirichlet-Voronoi cell of
the scaled standard orthogonal basis `2 • stdBasis`. -/
private theorem unitHypercube_eq_voronoiCell_two_stdBasis (m : ℕ) :
    {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |x i| ≤ 1} =
      voronoiCell ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.map
        (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin m)) 2 (by norm_num))) := by
  let b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.map
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin m)) 2 (by norm_num))
  change {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |x i| ≤ 1} = voronoiCell b
  have hb_apply : ∀ i j : Fin m, (b i).ofLp j = if j = i then (2 : ℝ) else 0 := by
    intro i j
    change (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin m)) 2 (by norm_num)
      ((EuclideanSpace.basisFun (Fin m) ℝ) i)).ofLp j = _
    rw [EuclideanSpace.basisFun_apply]
    simp [EuclideanSpace.single]
  have hlat_coords : ∀ v ∈ lattice b, ∃ c : Fin m → ℤ, ∀ i : Fin m, v.ofLp i = 2 * (c i : ℝ) := by
    intro v hv
    unfold lattice at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      refine ⟨fun i => if i = j then 1 else 0, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        simp [hb_apply]
      · simp [hb_apply j i, hij]
    · exact ⟨fun _ => 0, fun i => by simp⟩
    · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
      refine ⟨fun i => cx i + cy i, fun i => ?_⟩
      have hadd : (x + y).ofLp i = x.ofLp i + y.ofLp i := by simp
      rw [hadd, hcx i, hcy i, Int.cast_add]
      ring
    · rintro n x _ ⟨cx, hcx⟩
      refine ⟨fun i => n * cx i, fun i => ?_⟩
      have hsmul : (n • x).ofLp i = (n : ℝ) * x.ofLp i := by simp
      rw [hsmul, hcx i, Int.cast_mul]
      ring
  have hnorm_sq : ∀ y : EuclideanSpace ℝ (Fin m),
      ‖y‖ ^ 2 = ∑ i : Fin m, (y.ofLp i) ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]
  ext x
  constructor
  · intro hx v hv
    rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - v)), hnorm_sq x, hnorm_sq (x - v)]
    obtain ⟨c, hc⟩ := hlat_coords v hv
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hsub : (x - v).ofLp i = x.ofLp i - 2 * (c i : ℝ) := by
      simp [hc i]
    rw [hsub]
    have hxi := abs_le.mp (hx i)
    change -1 ≤ x.ofLp i ∧ x.ofLp i ≤ 1 at hxi
    by_cases hci : c i = 0
    · rw [hci]
      simp
    · have hcases : 1 ≤ c i ∨ c i ≤ -1 := by omega
      rcases hcases with hpos | hneg
      · have hpos_r : (1 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hpos
        nlinarith
      · have hneg_r : (c i : ℝ) ≤ -1 := by exact_mod_cast hneg
        nlinarith
  · intro hx i
    have hb_mem : b i ∈ lattice b := Submodule.subset_span ⟨i, rfl⟩
    have hnb_mem : -b i ∈ lattice b := (Submodule.span ℤ (Set.range b)).neg_mem hb_mem
    have hle1 : ‖x‖ ^ 2 ≤ ‖x - b i‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - b i))).mpr (hx (b i) hb_mem)
    have hle2 : ‖x‖ ^ 2 ≤ ‖x - (-b i)‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - (-b i)))).mpr (hx (-b i) hnb_mem)
    rw [hnorm_sq x, hnorm_sq (x - b i)] at hle1
    rw [hnorm_sq x, hnorm_sq (x - (-b i))] at hle2
    rw [← Finset.add_sum_erase Finset.univ (fun j => (x.ofLp j) ^ 2) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => ((x - b i).ofLp j) ^ 2) (Finset.mem_univ i)]
      at hle1
    rw [← Finset.add_sum_erase Finset.univ (fun j => (x.ofLp j) ^ 2) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => ((x - (-b i)).ofLp j) ^ 2) (Finset.mem_univ i)]
      at hle2
    have herase1 : ∑ j ∈ Finset.univ.erase i, ((x - b i).ofLp j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (x.ofLp j) ^ 2 := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hbj : (b i).ofLp j = 0 := by simp [hb_apply i j, hji]
      have hsub : (x - b i).ofLp j = x.ofLp j := by simp [hbj]
      rw [hsub]
    have herase2 : ∑ j ∈ Finset.univ.erase i, ((x - (-b i)).ofLp j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (x.ofLp j) ^ 2 := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hbj : (b i).ofLp j = 0 := by simp [hb_apply i j, hji]
      have hsub : (x - (-b i)).ofLp j = x.ofLp j := by simp [hbj]
      rw [hsub]
    have hdiag1 : (x - b i).ofLp i = x.ofLp i - 2 := by
      have hbi : (b i).ofLp i = 2 := by simp [hb_apply i i]
      simp [hbi]
    have hdiag2 : (x - (-b i)).ofLp i = x.ofLp i + 2 := by
      have hbi : (b i).ofLp i = 2 := by simp [hb_apply i i]
      have hsub : (x - (-b i)).ofLp i = x.ofLp i + (b i).ofLp i := by simp
      rw [hsub, hbi]
    rw [herase1, hdiag1] at hle1
    rw [herase2, hdiag2] at hle2
    change |x.ofLp i| ≤ 1
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Every high-dimensional parallelotope (`6 ≤ d`) belongs unconditionally to the affine
Voronoi-product family via the `(1, d - 1)` coordinate split. -/
private theorem parallelotope_is_voronoi_product {d : ℕ} (hd : 6 ≤ d)
    (A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ (k : ℕ) (hk : 1 ≤ k ∧ k < d)
      (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b₁ : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
      (b₂ : Module.Basis (Fin (d - k)) ℝ (EuclideanSpace ℝ (Fin (d - k)))),
      A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} =
        T '' {x : EuclideanSpace ℝ (Fin d) |
          WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈ voronoiCell b₁ ∧
          WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈ voronoiCell b₂} := by
  refine ⟨1, ⟨le_refl 1, by omega⟩, A₀,
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.map
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) 2 (by norm_num)),
    (EuclideanSpace.basisFun (Fin (d - 1)) ℝ).toBasis.map
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin (d - 1))) 2 (by norm_num)), ?_⟩
  rw [← unitHypercube_eq_voronoiCell_two_stdBasis 1,
    ← unitHypercube_eq_voronoiCell_two_stdBasis (d - 1)]
  congr 1
  ext x
  constructor
  · intro hx
    exact ⟨fun i => hx ⟨i.1, by omega⟩, fun j => hx ⟨1 + j.1, by omega⟩⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨(0 : Fin 1).1, by omega⟩ := by
        ext
        exact hi0
      rw [hi_eq]
      exact h1 0
    · let j : Fin (d - 1) := ⟨i.1 - 1, by omega⟩
      have hi_eq : i = ⟨1 + j.1, by omega⟩ := by
        ext
        dsimp [j]
        omega
      rw [hi_eq]
      exact h2 j

private lemma convexHull_prod_eq {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (s₁ : Set E₁) (s₂ : Set E₂) :
    convexHull ℝ (s₁ ×ˢ s₂) = convexHull ℝ s₁ ×ˢ convexHull ℝ s₂ := by
  refine Set.Subset.antisymm ?_ ?_
  · exact convexHull_min
      (Set.prod_mono (subset_convexHull ℝ s₁) (subset_convexHull ℝ s₂))
      ((convex_convexHull ℝ s₁).prod (convex_convexHull ℝ s₂))
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hH : Convex ℝ (convexHull ℝ (s₁ ×ˢ s₂)) := convex_convexHull ℝ (s₁ ×ˢ s₂)
    have hstep1 : ∀ x₀ ∈ s₁, (x₀, y) ∈ convexHull ℝ (s₁ ×ˢ s₂) := by
      intro x₀ hx₀
      have hsub : convexHull ℝ s₂ ⊆ {z : E₂ | (x₀, z) ∈ convexHull ℝ (s₁ ×ˢ s₂)} := by
        refine convexHull_min ?_ ?_
        · intro z hz
          exact subset_convexHull ℝ (s₁ ×ˢ s₂) ⟨hx₀, hz⟩
        · intro z₁ hz₁ z₂ hz₂ a c ha hc hac
          have hmem := hH hz₁ hz₂ ha hc hac
          have hpair : a • (x₀, z₁) + c • (x₀, z₂) = (x₀, a • z₁ + c • z₂) := by
            refine Prod.ext ?_ rfl
            change a • x₀ + c • x₀ = x₀
            rw [← add_smul, hac, one_smul]
          rwa [hpair] at hmem
      exact hsub hy
    have hsub2 : convexHull ℝ s₁ ⊆ {w : E₁ | (w, y) ∈ convexHull ℝ (s₁ ×ˢ s₂)} := by
      refine convexHull_min hstep1 ?_
      intro w₁ hw₁ w₂ hw₂ a c ha hc hac
      have hmem := hH hw₁ hw₂ ha hc hac
      have hpair : a • (w₁, y) + c • (w₂, y) = (a • w₁ + c • w₂, y) := by
        refine Prod.ext rfl ?_
        change a • y + c • y = y
        rw [← add_smul, hac, one_smul]
      rwa [hpair] at hmem
    exact hsub2 hx

/-- Every affine Cartesian product of two lower-dimensional parallelohedra `P₁ ⊆ ℝ^k` and
`P₂ ⊆ ℝ^(d - k)` (`1 ≤ k < d`) is unconditionally a `d`-dimensional parallelohedron. -/
private theorem voronoi_product_isParallelohedron {d k : ℕ} (hk : 1 ≤ k ∧ k < d)
    {P₁ : Set (EuclideanSpace ℝ (Fin k))} (hP₁ : IsParallelohedron P₁)
    {P₂ : Set (EuclideanSpace ℝ (Fin (d - k)))} (hP₂ : IsParallelohedron P₂)
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsParallelohedron (T '' {x : EuclideanSpace ℝ (Fin d) |
      WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈ P₁ ∧
      WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈ P₂}) := by
  apply isParallelohedron_affine_image T
  let E_split :
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k))) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin d) := {
    toFun := fun p => WithLp.toLp 2 (fun idx : Fin d =>
      if h : idx.1 < k then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - k, by omega⟩)
    invFun := fun x =>
      (WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩),
       WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩))
    map_add' := fun p q => by
      ext idx
      dsimp
      split_ifs <;> rfl
    map_smul' := fun r p => by
      ext idx
      dsimp
      split_ifs <;> rfl
    left_inv := fun p => by
      refine Prod.ext ?_ ?_
      · ext i
        dsimp
        rw [dif_pos i.2]
      · ext j
        dsimp
        have hnot : ¬ (k + j.1 < k) := by omega
        rw [dif_neg hnot]
        have hidx : (⟨k + j.1 - k, by omega⟩ : Fin (d - k)) = j := by
          ext
          dsimp
          omega
        change p.2.ofLp ⟨k + j.1 - k, by omega⟩ = p.2.ofLp j
        rw [hidx]
    right_inv := fun x => by
      ext idx
      dsimp
      split_ifs with h
      · rfl
      · have hidx : (⟨k + (idx.1 - k), by omega⟩ : Fin d) = idx := by
          ext
          dsimp
          omega
        change x.ofLp ⟨k + (idx.1 - k), by omega⟩ = x.ofLp idx
        rw [hidx]
  }
  have hset_eq :
      {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈ P₁ ∧
        WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈ P₂} =
      E_split '' (P₁ ×ˢ P₂) := by
    ext x
    constructor
    · intro hx
      exact ⟨E_split.symm x, hx, E_split.apply_symm_apply x⟩
    · rintro ⟨p, hp, rfl⟩
      change E_split.symm (E_split p) ∈ P₁ ×ˢ P₂
      rwa [E_split.symm_apply_apply]
  rw [hset_eq]
  obtain ⟨⟨S₁, hPS₁⟩, hint₁, b₁, hcov₁, hdisj₁⟩ := hP₁
  obtain ⟨⟨S₂, hPS₂⟩, hint₂, b₂, hcov₂, hdisj₂⟩ := hP₂
  have hint_eq :
      interior (E_split '' (P₁ ×ˢ P₂)) = E_split '' (interior P₁ ×ˢ interior P₂) := by
    have hhomeo := E_split.toContinuousLinearEquiv.toHomeomorph.image_interior (P₁ ×ˢ P₂)
    have hcoe : (⇑E_split.toContinuousLinearEquiv.toHomeomorph :
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k))) →
          EuclideanSpace ℝ (Fin d)) = ⇑E_split := rfl
    rw [hcoe, interior_prod_eq] at hhomeo
    exact hhomeo.symm
  refine ⟨⟨(S₁ ×ˢ S₂).image (⇑E_split), ?_⟩, ?_, ?_⟩
  · rw [Finset.coe_image, Finset.coe_product]
    change E_split '' (P₁ ×ˢ P₂) =
      convexHull ℝ (⇑E_split.toLinearMap '' ((S₁ : Set _) ×ˢ (S₂ : Set _)))
    rw [← E_split.toLinearMap.image_convexHull, convexHull_prod_eq, ← hPS₁, ← hPS₂]
    rfl
  · rw [hint_eq]
    exact (hint₁.prod hint₂).image _
  · let e_idx : Fin k ⊕ Fin (d - k) ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
    let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      ((b₁.prod b₂).reindex e_idx).map E_split
    have hlat_fwd : ∀ v ∈ lattice b,
        (E_split.symm v).1 ∈ lattice b₁ ∧ (E_split.symm v).2 ∈ lattice b₂ := by
      intro v hv
      unfold lattice at hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨idx, rfl⟩
        have hsymm : E_split.symm (b idx) = (b₁.prod b₂) (e_idx.symm idx) := by
          simp [b]
        rw [hsymm]
        rcases e_idx.symm idx with i | j
        · rw [b₁.prod_apply_inl_fst, b₁.prod_apply_inl_snd]
          exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.zero_mem _⟩
        · rw [b₁.prod_apply_inr_fst, b₁.prod_apply_inr_snd]
          exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨j, rfl⟩⟩
      · rw [map_zero]
        exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      · intro x y _ _ hx hy
        rw [map_add]
        exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
      · intro n x _ hx
        rw [map_zsmul]
        exact ⟨Submodule.smul_mem _ n hx.1, Submodule.smul_mem _ n hx.2⟩
    have hinl : ∀ u ∈ lattice b₁, E_split (u, 0) ∈ lattice b := by
      intro u hu
      unfold lattice at hu ⊢
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩
        have hbi : b (e_idx (Sum.inl i)) = E_split (b₁ i, 0) := by
          have hpair : (b₁.prod b₂) (Sum.inl i) = (b₁ i, 0) :=
            Prod.ext (b₁.prod_apply_inl_fst b₂ i) (b₁.prod_apply_inl_snd b₂ i)
          simp [b, hpair]
        rw [← hbi]
        exact Submodule.subset_span ⟨e_idx (Sum.inl i), rfl⟩
      · have h0 : ((0 : EuclideanSpace ℝ (Fin k)), (0 : EuclideanSpace ℝ (Fin (d - k)))) = 0 :=
          rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        have hadd : (x + y, (0 : EuclideanSpace ℝ (Fin (d - k)))) = (x, 0) + (y, 0) := by
          ext <;> simp
        rw [hadd, map_add]
        exact Submodule.add_mem _ hx hy
      · intro n x _ hx
        have hsmul : (n • x, (0 : EuclideanSpace ℝ (Fin (d - k)))) = n • (x, 0) := by
          ext <;> simp
        rw [hsmul, map_zsmul]
        exact Submodule.smul_mem _ n hx
    have hinr : ∀ w ∈ lattice b₂, E_split (0, w) ∈ lattice b := by
      intro w hw
      unfold lattice at hw ⊢
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, rfl⟩
        have hbj : b (e_idx (Sum.inr j)) = E_split (0, b₂ j) := by
          have hpair : (b₁.prod b₂) (Sum.inr j) = (0, b₂ j) :=
            Prod.ext (b₁.prod_apply_inr_fst b₂ j) (b₁.prod_apply_inr_snd b₂ j)
          simp [b, hpair]
        rw [← hbj]
        exact Submodule.subset_span ⟨e_idx (Sum.inr j), rfl⟩
      · have h0 : ((0 : EuclideanSpace ℝ (Fin k)), (0 : EuclideanSpace ℝ (Fin (d - k)))) = 0 :=
          rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        have hadd : ((0 : EuclideanSpace ℝ (Fin k)), x + y) = (0, x) + (0, y) := by
          ext <;> simp
        rw [hadd, map_add]
        exact Submodule.add_mem _ hx hy
      · intro n x _ hx
        have hsmul : ((0 : EuclideanSpace ℝ (Fin k)), n • x) = n • (0, x) := by
          ext <;> simp
        rw [hsmul, map_zsmul]
        exact Submodule.smul_mem _ n hx
    refine ⟨b, ?_, ?_⟩
    · intro x
      obtain ⟨v₁, hv₁, hx₁⟩ := hcov₁ (E_split.symm x).1
      obtain ⟨v₂, hv₂, hx₂⟩ := hcov₂ (E_split.symm x).2
      refine ⟨E_split (v₁, v₂), ?_, ?_⟩
      · have hpair : (v₁, v₂) = (v₁, (0 : EuclideanSpace ℝ (Fin (d - k)))) + (0, v₂) := by
          ext <;> simp
        rw [hpair, map_add]
        exact (Submodule.span ℤ (Set.range b)).add_mem (hinl v₁ hv₁) (hinr v₂ hv₂)
      · refine ⟨((E_split.symm x).1 - v₁, (E_split.symm x).2 - v₂), ⟨hx₁, hx₂⟩, ?_⟩
        have hsub : ((E_split.symm x).1 - v₁, (E_split.symm x).2 - v₂) =
            E_split.symm x - (v₁, v₂) := rfl
        rw [hsub, map_sub, E_split.apply_symm_apply]
    · intro v hv w hw hvw
      rw [hint_eq, Set.disjoint_left]
      rintro z ⟨_, ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, rfl⟩, heq⟩
      have hv_lat := hlat_fwd v hv
      have hw_lat := hlat_fwd w hw
      have hsymm_eq : E_split.symm w + (q₁, q₂) = E_split.symm v + (p₁, p₂) := by
        have h1 := congrArg E_split.symm heq
        simpa only [map_add, E_split.symm_apply_apply] using h1
      have heq₁ : (E_split.symm w).1 + q₁ = (E_split.symm v).1 + p₁ :=
        congrArg Prod.fst hsymm_eq
      have heq₂ : (E_split.symm w).2 + q₂ = (E_split.symm v).2 + p₂ :=
        congrArg Prod.snd hsymm_eq
      by_cases hne₁ : (E_split.symm v).1 ≠ (E_split.symm w).1
      · exact Set.disjoint_left.mp (hdisj₁ _ hv_lat.1 _ hw_lat.1 hne₁)
          ⟨p₁, hp₁, rfl⟩ ⟨q₁, hq₁, heq₁⟩
      · have heq_fst : (E_split.symm v).1 = (E_split.symm w).1 := not_ne_iff.mp hne₁
        have hne₂ : (E_split.symm v).2 ≠ (E_split.symm w).2 := by
          intro heq_snd
          apply hvw
          exact E_split.symm.injective (Prod.ext heq_fst heq_snd)
        exact Set.disjoint_left.mp (hdisj₂ _ hv_lat.2 _ hw_lat.2 hne₂)
          ⟨p₂, hp₂, rfl⟩ ⟨q₂, hq₂, heq₂⟩

/-- Voronoi's conjecture for all high-dimensional (`6 ≤ d`) affine Cartesian products of two
lower-dimensional Dirichlet-Voronoi cells (`1 ≤ k < d`), encompassing all `d`-dimensional
parallelotopes (certified unconditionally by `parallelotope_is_voronoi_product`) and all prisms and
products over `1D`--`5D` Voronoi parallelohedra. -/
def H1 : Prop :=
  ∀ (d : ℕ), 6 ≤ d →
    ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      (∃ (k : ℕ) (hk : 1 ≤ k ∧ k < d)
        (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b₁ : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
        (b₂ : Module.Basis (Fin (d - k)) ℝ (EuclideanSpace ℝ (Fin (d - k)))),
        P = T '' {x : EuclideanSpace ℝ (Fin d) |
          WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈ voronoiCell b₁ ∧
          WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈ voronoiCell b₂}) →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

/-- Voronoi's conjecture for irreducible / non-Voronoi-product high-dimensional parallelohedra
(`6 ≤ d`), normalized so `0 ∈ interior P` and supplied with Voronoi-cell convexity and central
symmetry. -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 ≤ d →
    (∀ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d)) ∈ voronoiCell b ∧
      Convex ℝ (voronoiCell b) ∧
      ∀ x ∈ voronoiCell b, -x ∈ voronoiCell b) →
    ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      IsParallelohedron P →
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
      ¬ (∃ (k : ℕ) (hk : 1 ≤ k ∧ k < d)
        (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b₁ : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
        (b₂ : Module.Basis (Fin (d - k)) ℝ (EuclideanSpace ℝ (Fin (d - k)))),
        P = T '' {x : EuclideanSpace ℝ (Fin d) |
          WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈ voronoiCell b₁ ∧
          WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈ voronoiCell b₂}) →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R1.H2 := by
  intro h1 h2 d hd6 hvor_props P hP hzero
  by_cases hprod :
      ∃ (k : ℕ) (hk : 1 ≤ k ∧ k < d)
        (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b₁ : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
        (b₂ : Module.Basis (Fin (d - k)) ℝ (EuclideanSpace ℝ (Fin (d - k)))),
        P = T '' {x : EuclideanSpace ℝ (Fin d) |
          WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈ voronoiCell b₁ ∧
          WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈ voronoiCell b₂}
  · exact h1 d hd6 P hprod
  · exact h2 d hd6 hvor_props P hP hzero hprod

/-- Combining `H1` with `parallelotope_is_voronoi_product` immediately yields Voronoi's conjecture
for every high-dimensional parallelotope (`6 ≤ d`). -/
private theorem parallelotope_voronoi_high_dim_of_H1 (h1 : H1) {d : ℕ} (hd : 6 ≤ d)
    (A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      A '' (A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) = voronoiCell b :=
  h1 d hd _ (parallelotope_is_voronoi_product hd A₀)

end OMA.R_wp_in_parallelohedron_R1_H2_R1
