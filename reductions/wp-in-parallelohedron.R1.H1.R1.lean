import OMAReductions.R_wp_in_parallelohedron_R1
import Mathlib

/-!
Voronoi's Conjecture on Parallelohedra in Dimensions `2 ≤ d ≤ 5`:
Unconditional Parallelotope Tiling Geometry and Parallelotope vs Non-Parallelotope Split

This sub-reduction of `wp-in-parallelohedron.R1.H1` proves unconditionally that all
`d`-dimensional parallelotopes are parallelohedra and splits the proved low-dimensional
Voronoi theorem (`2 ≤ d ≤ 5`) into three clean regimes:

1. **Unconditional parallelotope certification (`unitHypercube_isParallelohedron`,
   `parallelotope_isParallelohedron`)**:
   proves that the unit hypercube `[-1, 1]^d` equals the convex hull of its `2^d` sign corners
   via multilinear product weights, has nonempty interior around `0`, and tiles `ℝ^d` by the
   lattice `(2ℤ)^d` with disjoint open translates; affine equivariance then certifies every
   parallelotope `A₀ '' [-1, 1]^d` as a parallelohedron in arbitrary dimension `d`.
2. **Three-way regime split (`2 ≤ d ≤ 5`)**:
   - `H1`: all `d`-dimensional parallelotopes (`2 ≤ d ≤ 5`).
   - `H2`: non-parallelotope 2D and 3D parallelohedra (`2 ≤ d ≤ 3`, Fedorov 1885 / Voronoi 1908).
   - `H3`: non-parallelotope 4D and 5D parallelohedra (`4 ≤ d ≤ 5`, Delone 1929 /
     Garber-Magazinov 2019).
-/

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1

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
lemma unitHypercube_isParallelohedron (d : ℕ) :
    IsParallelohedron {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1} := by
  refine ⟨unitHypercube_eq_convexHull d, ⟨0, zero_mem_interior_unitHypercube d⟩, ?_⟩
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
  let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map scaleTwo
  have hb_apply : ∀ i j : Fin d, (b i).ofLp j = if j = i then (2 : ℝ) else 0 := by
    intro i j
    change (scaleTwo ((EuclideanSpace.basisFun (Fin d) ℝ) i)).ofLp j = _
    rw [EuclideanSpace.basisFun_apply]
    change ((2 : ℝ) • EuclideanSpace.single i (1 : ℝ)).ofLp j = _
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
lemma parallelotope_isParallelohedron {d : ℕ}
    (A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsParallelohedron (A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) :=
  isParallelohedron_affine_image A₀ (unitHypercube_isParallelohedron d)

/-- Voronoi's theorem for all `d`-dimensional parallelotopes (`2 ≤ d ≤ 5`). -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → d ≤ 5 →
    ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        P = A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

/-- Voronoi's theorem for non-parallelotope 2D and 3D parallelohedra (`2 ≤ d ≤ 3`,
Fedorov 1885 and Voronoi 1908), normalized so `0 ∈ interior P` and supplied with Voronoi-cell
convexity and symmetry. -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → d ≤ 3 →
    (∀ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d)) ∈ voronoiCell b ∧
      Convex ℝ (voronoiCell b) ∧
      ∀ x ∈ voronoiCell b, -x ∈ voronoiCell b) →
    ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      IsParallelohedron P →
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
      ¬ (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        P = A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

/-- Voronoi's theorem for non-parallelotope 4D and 5D parallelohedra (`4 ≤ d ≤ 5`,
Delone 1929 and Garber-Magazinov 2019), normalized so `0 ∈ interior P` and supplied with
Voronoi-cell convexity and symmetry. -/
def H3 : Prop :=
  ∀ (d : ℕ), 4 ≤ d → d ≤ 5 →
    (∀ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d)) ∈ voronoiCell b ∧
      Convex ℝ (voronoiCell b) ∧
      ∀ x ∈ voronoiCell b, -x ∈ voronoiCell b) →
    ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      IsParallelohedron P →
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
      ¬ (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        P = A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}) →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

theorem main : H1 → H2 → H3 → OMA.R_wp_in_parallelohedron_R1.H1 := by
  intro h1 h2 h3 d hd2 hd5 hvor_props P hP hzero
  by_cases hpara : ∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      P = A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1}
  · exact h1 d hd2 hd5 P hpara
  · by_cases hd3 : d ≤ 3
    · exact h2 d hd2 hd3 hvor_props P hP hzero hpara
    · exact h3 d (by omega) hd5 hvor_props P hP hzero hpara

end OMA.R_wp_in_parallelohedron_R1_H1_R1
